import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0xd619431843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xced96242)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1a433847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbfd782ee)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12689c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a23344684d)) (.fork (leaf 0xd219422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x20230440841)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x124818)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc758723e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1141dd)) (.fork (leaf 0x1e61dc39833) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe45c124e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1121cb)) (.fork (leaf 0xe61ac31843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb2d5e2ba)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c63867)) (.fork (leaf 0x18624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x108a0f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12781e)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e434859) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbbd702de)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233464851)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba15429845) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe6dc638a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x112a23)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d432835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd0d9a244)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1bc33847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f636c6985b)) (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdfdb824c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xda19422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b859)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16625c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1722dc5a8b3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe5dc4250)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a23346288d)) (.fork (leaf 0xea1b434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2c45782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x19224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394568a5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de344678c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea394628a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda1ac32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b45282d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121892)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x129822)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e3346584b)) (.fork (leaf 0x1c61ac32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728e3)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69853)) (.fork (leaf 0xde1b43582b) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1941a825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x122814)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ce1a433827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220438861) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239471865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda19426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c678af)) (.fork (leaf 0x13625449883) (leaf 0x142854))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc7d8830e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x128820)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822844f891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee35c63897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3946686d)) (.fork (leaf 0x16224447889) (leaf 0x141852))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x13224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc4581300)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0x107147) (leaf 0x1f636c5d89b)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe25bd24e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1b43282d) (leaf 0x134838))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a25449815) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c738c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c63897)) (.fork (leaf 0xde1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c244)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x79072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5788f)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f63cc71873)) (.fork (leaf 0x110197) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe05b9370)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b432825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43a869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb9d6c236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x114a27)) (.fork (leaf 0x16626c49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd9dac248)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe65c5388)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c63867)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc658523e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10f1dd)) (.fork (leaf 0x1e61dc39863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2dc578a7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf37c)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea39452865)) (.fork (leaf 0x1021fc3785f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d88a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63746d85b)) (.fork (leaf 0xe21bc3582f) (leaf 0x110619430))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ba36c668cb)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe95cb252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xd619431823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcf597242)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c658c7)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc05792f0)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdedb624c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x110a1f)) (.fork (leaf 0x16629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11b806)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x124898)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce31c53867)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc758730c)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622bc568ab)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4d893) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c1380)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4c821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb355f2bc)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123816)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x18628c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x17e2ec4f89b)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12789e)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbc5712e0)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba16c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcb58f240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21d439865) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668c5)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f89b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe75c7250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb155b2b4)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd159b244)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63cc718d3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe05b924c)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ca1b432845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b859) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb956b236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a625c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd95ab248)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c728c9)) (.fork (leaf 0x15626c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10815f) (leaf 0xe65c5250)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3345686d)) (.fork (leaf 0x16224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd55a3246)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11f88e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc29833) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3945a8a5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe35bf24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x143856))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2c45682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1a233c668cb)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1298a2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d432855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc738e3)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x122894)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220430841) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc157b2f4)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x107145) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023f46e8bd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb8569236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646b899)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c6786f)) (.fork (leaf 0x13625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd85a9248)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0xe21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec578ab)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x104159) (leaf 0xd45a1246)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x15224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc4d82302)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d4568a5)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbd5732e4)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1942682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1541a815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121812)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de39c678c7)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc838e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xe619c31823) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb255d2b8)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c69897)) (.fork (leaf 0xd618c2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc5388f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd259d338)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc53827) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x14624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc357f23c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be35c4f897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe0dba24c)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xba56d236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12581a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4d897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe6dc6250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b435865) (leaf 0x133836))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc558a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc6d8623e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1121dd)) (.fork (leaf 0x1e61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c578a7)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3446784f)) (.fork (leaf 0xd219c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x4f01e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b324a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21e434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xce595242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x138840))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be36c678cb)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39cc0ea8e74872f2a6c12043498fce27ec1a44395850e03821bbca7901b50dd64ed8af113c10dce1d58ab3074d0dc66d18db6839f382c0e78e0c86c73a541b1436b84fe036a1b4c40709cd0d9e55a84ec86cb0ffc27441d783ae3a7a1b1c1d71d390ce619c8a4686af25a44b38a5885bb199432482dc86a713bc54c84e685830b043e48a48865f27ec1974349862e225a1a3c6e10c4d0ce61bf8aa707010cde35f86c314b10cd672184651c890cce74485151d150cc64288acd109d0cbe3f38896865729144178afb1059075e74c81d71d350ca637e86fb03750c5e441831686331db45788772862f22040dd431590ae216452c43138d022b8c33f431193ea27e452c430f8fc2211a183c435154e10da17bc84915f6211a173c99313360b9c52442438486290a179cad9148a18bc0dd87ff0f8620ba11fc23f14850bb63cb876c85d7221c0dd42e983ae14d208ec11d0c762922042c08514810b9e1fb849685cb0bcc17681b085c706fc16487db109d0b8652484310872023423081bc85bf15dc36086888307225c0c1889c85bb0714374862d0c4d0b6e520812504290b6632486ae8557199415542d7942a27ac4cc8a2885ab29344ef8b0313b50b4e51e807904aa02c2168c91b123a06ea164c85b10aa06fa163c36106ba225c162c9fb14990b0e522857710b620ca157c36706d206c2155c649123a189a153c6b915be1aca152c0e301ca06f2151ca41042a2a2410842a1878628f214fc29b053b0d7c1ad81b085370be4113429986ca0d8c0d842979d763b2a101c2031a310a561018d168527080c68a42918406344a147c2031a2107a60f48c30851b07a4617428983d230b2142c1e918550a0e0f48c2883eb07d4611428183ea3082139c1f5183d09c60fa8c1c84df07d460d41f983f2301212dc1f91805093e0fc8c00849b07e45ff424983f22ff2103c2071755091e1038ba88473081c5d34233840e2e920fbc1f7171907fe0ff8b7c846307fc5bd420184022dba0f9c20116d907b65af81ed03e62d42115c1ed169908a6178849a844f0eec1d442258d722b3435b4223947a00fc05642178c861ada104c6bd0c661a1a101cd0d0002343a0fec17d0d1107e65fc81c517f507d660b8c19026704cc52041f1980e2a0c60441eb986619ac61a41e9984a0734613400b975e002c102820717c207a45ce8bab1776002c5f18bc1179507a65e98b9314f62e52005c209042e081c5d68205173e080c5c881ff170607f40f581f103ea07e40f4800b1d923b1c589400b80162c820f4c1e9165d07e60fc8b3883eb07d45a341f183e22d5a0f5c1eb16cd07f60fe8b74842f2ebc5df420997822f3a0f6c1ed1676070459e41ed83da2cfa103cba1038e2e8a102c1f704062e3a0fbc205040e07dc0f981ed16c22d8c5ad8b4f16a22d2c59f81391679081e1008b70840b07fc5bf4203840608040fe8b72840707fc5c0420196d2000c5b541ff96ee070c5bc41fd83d607dc5b241eb83e207ac5aa41f183ea07c45a241f583f207d459b41f983f207f47638ec5162107f60058b1e83f307a459641f783d607cc5a941eb83e207ac5a141f183ea07c459a41f583ea07dc7628ec3161d07de0058b1c83eb07a459541f383d607b45a041eb83e207ac59941f183e207cc7618ec1161907ce0058b1a83e307a459441ed83d62cc40f681f11d7e3af458441f180162c5a0f6c1e9164907ae0f581ed1d823afc58541ed80162c620f5cb2703d328e4591400b946a2c52004c009158a002a0f3c0091586002a0ebc0091582002a0eac009157e002a0e7c009156e002a003c0091542002a002c00514d2001a0e6c00514ce001a0e3c00514ca001a001c00514c6001a000c00114c2000a0e2c00114be000a0e1c00114ba000a0e0c00114b6000a0dfca3b146e29520deca39146a294a0ddca37147629420d8ca351472293a0cfca2700150676506800a8323282c0054189920a002a0c3c7f9000d06163fa800683071fbc003417b8fd6001a0bcc7b7000505de3da800282e71ecc00141718f5a000a0b4c653000d054e30f8002829f175400341498b5a000a0a3c5a70005050e2d080068283166c003413f8b2e001a09ec56b000504ee2b38002827315840014137800e157c0024135800e156c002411f800e15640024111800e155c002410b800e155400241078006154c00041058006154400041038006153400041018006152c00040ff8006152400040fd8a66002207dc52b001103e61f9800881e70ba400240d385ca0012068c2e300090336170800481770b7c00240a185ba001204ec2db0009026e16c800481330b5c00240978536000204ac2970001024e14880088123050c002408f82820012046c13f0009022e09e8004811304ec0024087826e001203ec135000901ae082800080d3040c000406781fe0002031c09d0009018604d800480bf0264002405d812e001202dc09300090166048800480af023c0024055811a0012028c08b0009012e0308004808b017c002403b80b2001201ac057000900ae02a8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2f5414bcbb1178501ee5a5807a848f2d2403d4207852e081c1238eb0840f081c75c4297852e13441238eae89a3081c75b4399873239c42688e6687330e6473d44e189c239bc2688e6489c30e6473c44bb897639b42688e6289770e6473b4295852a0f947044295839e3852149c29307ca381a149c1cf1c250a4614883e51c050a460e78e0e85130a2414884cd1a6d0a4626b8d448513134c6a94285850a0a242668d348513135c6a1428589a63542139c273050a1334699428589ae3502139c4d31a9d09c61388273099a34c2139c4d71a7d09c62698d4c8407080c13884f919f909c626d8d0a849b0a5412684f919f5093626d8d0884670a4c11984f919f108ce26d8d0684630a4411884f919ed08c626d8d04845708ac1448201181e09ca115c1eb187507ce0f9828504e2093460641f383d630e203dc233097601ec11881f3045613822b6c03f147915ae73484c51cd5106620c8a408857070c041842a821307140ad812b021115a6000880b0fc61ef2247c6bd091d13a6521879709d114e60e1808300c9110e5208a010885106e0db827902c6092a08bca4908c6045a0acca41024a106a096c1c502b204b40844353949a27b448a89d885570714155404586a6292a01ac045006a0382122ca4304822a3412243c18782079c256853889db13b4526437786ee037a183c30714910b7648e82dc86330c64521409f838e027a2b3c4ed1499139e2738a4c89df13bc526437b86f6291a2b2c0010f79158e0f385388ac302c451e455f8ede290a2aec76b14850aa600082a88ab7000c2d14559906e29122abc835148910c62188a488aab0714084437986f2291a1bec37d148d0dfe1bf8a4687070e0c52343818702291a2a9c1cd0cc515460e18064815702ac51e40b5816a28f2056c0ad147902be0578a3c816702cc51e431b8636291226ac1c1005910e621c8a48886b10d452444338866292221bc437149105160e6814483ab075426a44998932292a249c4931495125e24b8a4a892b1254525420f841e2902108c211148108361068a408427084c520432386462912190c32114890c7618e8a448937126c525454f928a29222a6c82f1489152e0f38a288a93276c526454793be2932004c009145515164eb8a4c8a871dc4521454193c2293229fc9dd149914f64ec8a4c8a77091452145378ee6290a29ac76d148511b63b48a4288cf00242a0424f88ce11b452b42398d862634342403f807e15e45224201849e08045f78be717ca28f4075420184722f045e28baf040114ce0d08279049514c66e783f11ba114be521876b15ce1dba181c303061206c2296cc650d8a319a295c403036114960048540854f0704401858b0add085e35e821682d30a9c0b486c1037d148624c8a4a89c313845ae433386663a3a28fc3331d1908e611c8bdc80f701ec5c444bb89762e5a21ec21d043629140de82b9087a0c8a28dc831148914660ef8a8503c514166bf83451b0112ae0e1835f095513f6522831b01760c7227cccf303f233c227bccc51952328227acd7f10ba3602279c0ad147913ae50089fb059e116a274c5e90ed113963bd876a863f29141918a6d063d0a8615082228923292c20584c306a71264555849084fb292415e85130861081651e80b514da02c20fcc79b148609f452041f786a629320fac11d080907c61c68a4683d307042b7400b83e213940f481f503fe30540fc800b175e07dc5db8bc11791002e5e0820517962f7c0058bf689cb07ac61f41f198a2313c27281f1188113960ff8c1105020a3412dc1eb187907fe12d84e504722f7c0ff8205179913965fa823917b62f4c5f98be714fa2f9211cc1ff17822f22100c1ed176507fe0f681f7177107b611c84e509d207fc10084e103d913a603d8b8a89cb12ec5cc44e196b2163c5ad44db99fe001c68044d79a72001469d44d39a8e134c6a382fd1a91134e52288051a910f966ff83e51c0113462688a491cbe265c73044d19cbe0fd4730433386663a2c23f8e8886670ccc52442479d56079c75642079d66002475a420583ee2ef410384bb040a2e720fbc24709a201ec0fb44d189762e6a03dcb85147a01ec5c344cd9a561fa4696420b84162902265ca4907ee0b8225dcb93010a2e52255c07100c9128e0df81c70379123e32186b4891b000417a82b3055111e672184791c89122e0998085041505a635781690d6512261ac834f0379085610a8a408453292c2608228890f11fc524448589d6293223fc9ef0a0a293221eca450432086c10f81bd069610f452b4477834606940d84471854a00e4057446b894212b452b444f8fce2282224c21b022a078a223c2a5037a00e405b44458a16087c0ef4443825e082a21fc269016110f652284a1069a0c8a215c1a500c9109e10d81a3021a078a210ca4909521004218441f88c2118c0de4411882610440d8441d9282292220dc21b042510661058211010e105e10e81bc882b01e4056440f9c8625bc722440583ba29cc0f043f58956292a08bc117060d0bae44482ea87e7201c0dd43338666291a1f8c8b3115a06fa1f7c51306f50fb618b89d6805f00bc51e43eb98d632021f4ccb5044232da1f0c8f111a50f7652186670ee50f5e3f389a505ed0f26525840709860e7a120c24114850ec623f8a56875f19b43178626874f292c2488ab909290e7e2488a4a8733)) (q (ReplayFast.packedGroup 6 0x1a0a1a3cd7f068e360235aca3d078600cc05646b18b1a269442342fb85ea0bec0d846af948e01e42898378848b290c12a82448d5b291c1df83388d4f392c726840f1c6a38e2352ca4304f214ea351c07b0ad609bc29683ea8d4312c40aa834189262aec24a433f863a0cfc1a08a568d3f203434ec8eb11a51a4e51e80af14e602ca348ca4b0962053424b4415947a00f41e684148a6b290c29a85430bca0ca2347c5051ae635546af468b83ae16641b1867a8cf31ffc40181ba8b3f01e451e400b8ad6167c3458c53032619e4005468b8456002a0c9c1931881191e5258e17081a38622b5cc07023a3022123c56b149501ee03d856d048d18ee523863b0c8e29121e9c3d3147919ee75482068cf308040ff46778982114233ac987130a06fa339cbe701d62f92338c3bf0765178e2f185e70375028e05480a306f50616027866c82f706140bd88a08cdb00c426a4043805e010c26a449d89861272332c7e712c90fd64ca83f48cc7264c31c831287eb0fd45244661856a0b3c15445598fc606ea2abc5570ab118ce29184f080cb020c03242098d7a18cc1048ac70d11197e24f8a5684a30f6412841878d7a06fa0a7c897030e22840a781be8cbb14342b141ed978207b232dc03f015919666af8d728caf390c4c38e448cab158401d80ac832731940c98c668b8317040dd465388aa2aa422c46519c5238e2327c50109e11936040809e8c97212c57a884c8c8f346c1608d1c87a737cc1e98df48c4f117c31346459142053c44b425184ba094452b4557958e155a320cdb30c7f371c6ed463d94960c1428b463b9a360afc68e423f948609fc0ae823e830f1f6c450818710a118de16481bf0fb62142318c3bf0751050634081410d0d18ae56b86828c5307c40de462788ba295a312c6650cd206ea311cc931951188652584c30c3d146e2c683d6828715dc28d81430d05145e28b8a4a8c3f292c0ae839e8a2f0574264839e84db290c128826d0a75121e28b84868c3b21a44328a588c371dec1ee42bf857e291a30cc7c50ad1185e52284b1007a0c6a30ac1bb0c1607a2309c77b0cce1dd22eec4ff0bb9184626284c1108d183e2368ae50abd182e3398671037518260a881b086af292452c83571316153a303c27704951816337866d0375180e2ba81e88c030ff41fd81b08bfb00c420a45fb863a2a9419045f78f861592295c4a70a5511fe23f84ff0a7d06de0db81088beb09540d0824a8be706c423b81088be310341fb8407149217be4f6853c89b313642ee45df8a06177623f853c8a57124c547849a880310042954415947a098c20a45db85620aa2242ca4d0a0606d4242418f856a0aa20c6c18d031e06f228ac07906f511fe23f851514911766019815f09a90f4e1e98a468baf0c2c18681b08bab01e452345d3922a245c0dd45d1922a1f842b243cf8ba20f3c52345d191b229122e7ca430cce1dec2a142d7894e292c1fb822883cf235c0f3878505ad173651e80b514ea02ba2cac0750ac1164e7138e368523386c6fb82908b23374c6f245879b5637122c1cdab1b7d15f66c28d9a8af708c46b745799ab635ba26dcd5b1ae9134e26d84d28ae732ec668456f9976335a27cc2e5194913966478ca489af323c6554283850632020f5c1eb18b913466228c5c899b07ac62b44a3988a315a238c3af0b2a37521d7c3990b2637021ccc3990b2236b21ccc28f0b0e3672147c27109f2361a138c23109ae35c2118c399046209c41478d22873313346ae423186b208c42c18ce886b30d3c2be8cd2869f0b9c2bd8cbc85cf0b942bc8ca685cb0b942b98c9085cb0a0c2b78c82850709bc1418c6c84df07ac1378c5883d709240f58c4682c30574521816109c9070e00e801b08e228f2016c00f001a070402782e5005906e61738a4a80cb070c03781b900c90d1e1ac886110d60d3c25142978ce2244c0e286490c620d1a0f9c1c5122e1bec1d741ed83da2f5c0f984d117d909260f68249052e2f62199c3990665166e1cc859a8b2f165c2cd45cb9c8239422e4ce3f1ca1171e7208e4e8b8b38fc72745c39c4238ca2dfce211c6116f66f782948b7337346f045b79b9637822dacdcd1bbd16ce6e58dde8b63368c6dc45af9af636422d6cd7d1b2116ae6be8d928b530a246b3420399ba080a2d3ccdf040516966588cc68b4732cc66445a19912326a005c00b18f1167e0058c7683db167c0f68bb48b3f2ec45e342079d46081a146cea1040d0a067518ea684b73a8475341ff83fe3182115c1ff18bd002e0ff800b18c508061158c4883ff167c12d828d050208040ff8c128b3f08ac626459d8456312a103cea5040d075e74b81d686673a1c199459b9d0a0cca28fce830a3d1666740851e873339741cc45979cb60e62270ce5909c112ee72b84e087cb395425d42959bfa0a52149cdfb0525073e6fc81cf07ca38120e7c1cf1c2116566de85939b5216466cc85879b0613e66b684d7899a3562144cd2905110a16693828484e7349413944d39a4209c2266c28f09a6135c68f84cd1a5d135e26b8d3c89a7134c6a5420399de080a126cced049908ce675823289b7339c118428f8b060a3c26d8ce509f233d226dc4db1a05160e667857d997215ee6518579991a15ce63f856f98d20a0e62a826f83d6310a124cbeb03e507ae26881eb050609bc6058be9049107ae0f58c3689a3) (q (ReplayFast.packedGroup 6 0x1e362398475037910362068a4a8f17292c258815509251e1e6bf886b1b011e161f48cbe8bf711d42fd44b3901a162c42343f589660fd452247838d121e0656386868efb1de43bf8a588eeb161436086b2890b288437284848bf711cc2fd477380e602da108ca4104f20844043820a814f029c054831a8ee3023421c464d80e61932399c0810e651c6e098871a8433087c10c8a568edf020402b476d9482086c094820e8e7728f4071873a8ed7293444285448db7338c1348ce083ff1b6c0ff876918b507fe0ff8c728ed331946338a9318a5119672184651c89094e12981550a65024e0ed809303b91b660d1840b0db11cd603c826303b61c4e54a81d88703026404e83808dcf03cc068838085970f3c38980cd06f50aa616582a886d31b943738a41149a148c1ae8368830b055c0c245c3919a03dc1d4405180b61cd4028809e872f371c71d8ddb0e921c7a12cca4304b2090e52183970485090635e86350d0d078e5218255048107860f08a7703c508b665a822d196d16fe28885628b47168c6568ca0883b29244f6841c833b10740ce854e825b044c096433f948a11ac19f43d387a6170a14ac2950b8509ce14a85be846708cc139422b845631ca36dc1ff18e9170e36d85c28ecf1b6c7174289839e374c6f44285850a18ec1448d688ecb0a146b246dd850a358a0e7c1cf0db90a4e6f6829283fb15b40fe46618a522902134c269147917460b885d08b7b04142de460784aa0574303430186020d6c3304515948e144c28a46138a46184a3b1ca4d0dca0d4a36aca410a521b52350c6a11495186648886188c37186c5214761910217422ecc2ff0bb114ae52582f90a551d7e51e83bf05a5052e026814a8c8f2184244886b0c8d084e44382128cd315d4334460f8c1e290a16bc2d7149513462ce84d08b2b165451e475b810203723abc9fb0a811d56204840b03611d4e372853c8ea3061c35b474f807e198a3a6c4a709251d266f582928e8f28f401980b28e8b15b4059473f87be0eca06fc0dd14de037a39ec3d30b7d052e0a5866c8d4f1a9c523405781ba29c4070405180a2015c0ef473b947a01cc10247399bae1cde36e8de7039d1cd602e806303bd016e02d805f03bd1cce0108019148209e420c41878d82061a326c021003e006420b864c8d4f373c1c98dd08cf729247118e291c7a172c2cb81d70cf60d8c2cc86a709751cc627a8a448b2335fc5588d808523164414843f390120fca397c0eb14791aee23181290ca50bf635d8a3c81ef0bf44028a4481e3189c07880f7083d1cb606981bc8e5732a465f41e58a2601e40f24249947a2f04124464d854a193220bc21b082d1ca61ae850309e1114622880a108b117f651e83bf0bfa28f2276ca4d0a46069c276472790f221f40dd472182ca003417f80330e411c9652284a705720bfc391c0330635132e52485130576132a127c0e701d2093c152465f894a197a390c4d5036119a633482a688f309a412a82ed85da290a1d8ce431c8a11e41d845d58baa28f221ec43d094e291238fc6db1c59152e3be898f0a951c7603c8a468e37130c22847198986116238bc5ed0bd606ea1beca4705760df238ac085112d1c4e1e7837e8e1f290c2f6870e858323ac44b42bf857e0b04522437d948e0e0c53a837c8e1f040c07f870f148510f621e8a448e2301241bb45fb8cea000c0de443d8bf600e421e470f8ef618142ae470d821a086c202470980721a4a383c7e50ac91c1647583d68bef1bbc37f4213922a17da107ca41042629e41074703821e1c0613181da8c2f29141e686168bef201c2fb46ff947a00e41e680b28df30f342b346f78cd6125a37aca430dca1dec29746f384d2076a189c03f06251bc61438a40889f23ac22746ef81ca28f2376c0db00aa0362319cd6b1b12362c27a8d570af1184e526852910f614fa2b3ca45057a129c18d408b83b6022c0ef455581ce03a452b4123821a048c2aa44858f2e184a1b2ca4d09fe0d92209ca49094e09f20d9ca4d0366104c242841083672934281856709de06cc14c448585321212124c2490ce5140628086328c070a7431845598bca19bc2c4860285b3269416c855905ed1bae281837a8dd30ddc1cd869285db17a41764647839a06fa2dec5d30bed0f9616086790ac90f4e1e985bc8523191c1e98290848f091c1f241cf87a6073a2cec56b0b39134e31d84d2846315ac31d807b046235d2139c63b04e50d3e2b5807b069e335a142c63b050916a631d85a8845715ac11542018ad608020f5c07b0ad607aa0ffc56b03fd0e6603d863b0ad60e646df42718ad618ec03d82708af701ec2b5863b0af513e62b5807b09f10b9e2b5807b05cd0ebe03d863b0ad60eba147c07b0ad618ec1478d9a899b01ec2b584cc86b315ac03d83588dbf01ec2b5834f19a10a0e2b5807b050509be2b5807b04dd09262b5807b049107b62b5807b03d90b962b5807b05ca32aa2d0c00b0b41165e12385968667091c199459b848e166a270c24709c112ee12384ba8b87191c2e145bf8c8e16fa149c3d305250a561e98df105291b763238e1c8db7191c70f42c18582291a233c527097e0f8c1458466816b28f4072803701691b6609785548daf29240de841f057610ca36ac13104251b4e0b1816503611b2e1f48cc28d8f269c1cf46bb816629ac2b046b9819a06f235bc68915b2) (ReplayFast.packedGroup 6 0x1bca424ca570432097c0ef408d811a0762054c0a90115211633583a690870fd424d483182be20c22abc55714890d5e72984ba80a301cc028419d8ef206741ab4495829a125241ec269015920e6098820a8dc31dec370855c8e57324c39587d4906f134429687f2815709a4055483585a21c1a419c7e9112d1dbe071876e824f049c2318652905f086c417483182b606c2417c119080920a6372877b105120b629f8b070a7920ae071875a905315745698542904b32fc12645fb8dba17ea262c4c51495208e51e8bc10e4d20866c685b0903f13d46ab47c99ad613d43e3450f87860ea21dcc3b90c4d0cce14e8332840f143c3e441d783ae081a1f0ca2107c1204e35382908e53069c394451b91ee146a358c7e711ee1ac2401cca104651fe6126828487c317a41f047b79bae0a4a12cca4302aa0962320c7651aed18de6c6864089f73764149428d84d613ea0a8c2c90c6e1614325410f82a2043a12dc25b05191c860f684a28bf735dc2eecd8d0f7117466dd858286670eec1d442479c5638e472684bb0666096c123828c8b9700f41e180ac86c7140c03c81de848f0d8c1238e471c920cd4711859289db355427644d79916324c26b87f889db136c27a87f08883110421a43518a0613b2130c2610c4d0d2e10c83510695169e097820e8907390c2fd8e4487fb1d9c2ee8e3b066a392c2e5848282ef05dc44085d0825b0ff40d5812c801f00440078720850b169c142420384060a122d4c5a70b510a0610185a883af075c140425b83ae096a2d8c7b70b611eee3db8db48f731edc6d9422b84561eea0ffc1ff0f75093666d824c8f3f31c43dc47958f3e292a058c26901611c8e3918a44890b17a424246078f2a292a265c021003a132a1f2c105020e0f922dec1030b7913660d0860687f7103426c41fd823a07f2180c3fb0601156640185588ae7204c520406180c60182277c4ef1481134e2b984d28eef1ddc18a447d88f611f415248198aaa0372388c0e50e2114e603685388cf719ec722481780e210aa36fc6df09a512062408e42902b32fc2b74813994213ba1a5c34b082d0d3e6dd8dc284670d3c119481187d6135a2b9c4f907d215ca320c7b70c821d223decd8b0f7910e65248439150210ca407c31510951e1e3c384d290130a1c06c48058ece38ea3fecd7f10ca36023c3c51f0ae516666bf8d810f0e1662319c7bd0b2218ca3fdcd730fe11fe652083e9197d03d607a80f08fef336412647f59c861e3472247f398de1ee23f8cd890f790d2e1a582188fdf128c1f547ed952a0832240c4811c891fae1f58c948a3f0fac27243638a3e0d8a3efc579039e15f23eecd611ae51f6e6e187d99b121ef46d747d599aa08ca345c3eb192a32a2241c4bb0d150d661ac84d28903120424181bc8ceb390c33a8e448fa71af431a86848bb301342ec45898b1207a23e8c55500ad00b6019802c8f9f00cc26a47cd8116111a299c2550a651f2e2828d548f930f142b147c78af215f23e2ca4507860c6a1b2ca4d06ba0d9236cc081037918760d08a408b0335fc30e8d80886b10d45244169842e06fc2c08168899b314c26643b787b20edc1d544cd899a1b623dfc58b03d11b6629683ea821f043c36c47ad8a52148c2a041458252051213ac02f04e91b6e2bd857c8cf725d44bd8a588b3321840df43618b320d8a03dc3610f5a2ebc03d45dd8bba19ea351c7ad175e1a8a2bec3610af908c63d68baf0db608c21a7cbaf0f5a0d3a2d8c3610b610dc61b0837083d72ebc0f5439986c22ebc3d686db073109c65d787ad04e115ee5d787ad0af513e65d787ad09f10b9e5d787ad05cd0ebe1b087ad175e1b6c1d744cd975e13321accbaf0f5a0d6236fcbaf0f5a1b7a141cbaf0f5a0a0a137cbaf04dd07b65d781ec87d71eb41f542e58f5a2ebc17245a18f5a1682005c7ad0016322464e41d78bba075a1b1c5dd06c51ef61b08d9e8f771eb464347b98f5a32123dbc3611b4109d602084d481db09d4076875a851f1eb41b08baf04e215f43d7828e8d1717742cd868a8f6b0fa464f46758f1a071c33a47b380f2291a2b7c56f04651ec606883788ea729344f687528e5b044c3c7406181e602440de404b80c2012c39647af8b2235aa2eece910cc23a4a1b0cd95148e0d846cb44f7995e13da27fc4ff149a121c2ee8b070a7d1eb663d81a918f91b2e5208ca1195a1b2a0d4c1a914811eae1e183a8886b10e454284348f53105c28c45358f2e14d23d3c71f1c751e96405880d03751c8e1e687228f430f343d0460982ae18223d1c57309a50c8e15e83228f4300e4192479f88021b4c249479d8b060a423c2c3df07551c9e5d78bd30ce609ba2b2c1bb0e4e1592371c1130211085620b821484932ebc12444ef992a32a43c243ff8dba35da1b2c4ff07fe0d9454e84ee80131e644d180088dc31b8437181ba8c8f04640ee44958962125231dc079148d0abe0ad815f055d15ae32f849a891329240de82bb05c111c66bf84891b010e0e1198cbf19a9073e6bf86471b0101761bd805d070501ee36d81cf0ad618ec03d84711bd108ce36d823289a71b6c269424d8db609322d3c6db0b4d080e36d820284e31b6c138457b8db615ea147c6db051d1e6e02684d489f713ec2b145cd947a00dc2e64795860a13241d34793949a28843c8c87b0a8910de524811908c610da3c7c51303b5)))) (q (q (ReplayFast.packedGroup 6 0x12d20f1c1170871052e186814a83ab0be43d5419f932608fa0cec4bd098e295a0c4c37d0549026e04d81d482cf292415a8420827b0aec09cc1f106f1048629183f90d7504062b8857f03d1037636a8896801323ac09e880d10f600244698a21148604e4522810301fe162c31281e9147a18ec12a82a0801322f4004841d121e29242c583d6801326940b38a43027a04e4522880d083a292c17c810101fe0f3c3f388eb13f621ec0e081030b1612cc30a800914820f5c429831d068a15b40c483f506420afc06e819f0cfa067206eca3d06320bb40fc83df101e03743888121148d059e525858b101a04e409e83cf148a078c522816703d228f412a82450445078e30e81e31479107607f81030c49048652082b7056223cc25582150362048415243d78272291409e880d14960be41e787e711d6129c4d2831c84171fb4105431d948a211c42981e9068a0c720f1c1e304aa19bc0f482a1048b01e4523423f883a292209ec5ed147a0ff4520413b8ba2376209cc13911a219a209cc13910f623ac2718a4b101a234c09d813d147a26944758a430fce214c423885b10aa08fc206863d091e231c0df423f860a290c4fd887b0c1608fc28b824507ad182e24788c7037d138e45f866887af138c2a242a78b160f5a09cc5ed0c160a9c510887b0bda1a7c40687e711d6207409c89a510a5182e08180ff0c15239614e80cc887329240de841f0871228e3028680913b292c261840709310f26525840b073d0abe15783c890ff0a1c029818a8a53148c294447b949212a408b42fd947a0a9417e81bc85d3291417c86f8843f087c23d82e89097144c4724835949210dc552843290530fa4520480f810a2272115c22b18ca07fc1008c411522319a0b7c46302dd1aae355880e8a5314a45264501834e1402346c4070d190a0e141887e8e0f20c442546ff8506228a082c10510691a4647588e885331a4452541b5836a0a62371c9110e0d151e3bd86fe89cf20a452144338866292224ac49514950a361e8828c86a30d445264367949a0d9c27344b5949a151c580853c86eb0dd4526426b84d612d22ffc1f90bfd14e620186e28613069429c418586120612314c6291b9d1d5e3ab8a4c87db040c0838a4d13f60fb2481c03f01591c0e24389ed0f661c0a276ca4b073e2a2c24d43c189da291212bc257078124061498dd91b4e160a078c0f1148d23fe487875691fb05ec0df46e18dc2290a47dc1cd0a61222e4458a46844b061c11245298a52184c582854491e711dc520482d905a2932477c9fb1141222e28181a7019b291c03c837b06fe022c06680508a6b14d45214869947a1954434445b9492144c52482b51115098622d8a8908ad05be51e8461054a05bc1358260901f1e24354880e80c7018c02c820c91d323e41d64439857610e2346c5230e5118a66e886a70c510c762b6831c8d0f291c15e85148187030c05b45cd949201d420f843481eb18bc0f9868d0d0d03c6158837a81df03c407a80ef083d05be2e68595083d05b60b7816d01591b9e071859487031b9c1c0845691cb01dc0ee42ad855a0aa2470ca470a060d741bd48df83521b942248a408c1b03ac30648dd8d6a06c246dc6670481085610a8a4091b3174c52648cd9496124420481b091931b944f68548918f23ac4fd87e710f61912191ca45094e0c8a155c62f0555230e24385030a8d230652583f5092522ee29687f28fdf314c620852d0fdd22e625c84bf0aa922de0d78503011522d645488b114b11c1e3e18706915f2904455801f00a121b643681bc9157290420b81bd080a01f410748a7949206f415c82e0914b290c37285ce815f28f401c80e5015d228e43f87d4913b23ac197471580f228f2070c71501c10c3e475830e9137376439b46ff84d2167c0ed435594820a1c36a434d947a0adc0de82a50dfd0d2e10d821d06960d341aa81bc9133163c423441d8c721072175c2d103760bac2b448918c8a0b2217ec07505f9223e03782fc911b00fc279469189861a42445ca490236108225ac3d1096908d613481a9046a1572444c41f028b06f420b814490ff09242ce8c5b0fe615ca344ce4b09761a2243ec667041121de1df873e90eb043c2eb48738fee332c2998a408dbf328436f467b8cf6390a404c0831011212e0d885d70f3504b652583f7025a175c31047b58bc2183a3c9c40110951e0652583f7098612623becd550f911a262cd836104b5154619b86670aa21df43c045518cce0cdc34443c7878e28f214cc00d053201c42a845ff810a17fc06c46f9948a0eec2b346a5949a27ec3c942458352091232ec6f9148912d625a865c89af0d743b543fd948609540d086a48733322c5208ca107d20e621f5c80b0e2d0b9e71a83fc846709242ce8c5b0fe6128c1f584d719160b9c11987b50add21c6369853290df15dc35b486d883e0b3422d44338232118c219486b8ab206ea434c82f00a1081e2528267040d1c0608d870090cf121c4174865822610123b8c7710861150629e854103521b521e0c5110781218e2e983290a79172e51e82630b9521861b885b290bf14742aa418d829a06340c541438286291242cc249106d1bce13486f290af1b0434246898efa1a22426c2cd0379014620b805103791b8e0d186e2909706c423b86e28e3304c438c40d181a202642294195832e065452b46f38e26) (ReplayFast.packedGroup 6 0x188434e85a30d960eaa0f5c92303d51b9e6c787b88dc7363c3dd45b19b1e16c22becd8d0f7515ee2bd87bc84e309c42be45ab8eca16aa36ec7651af11b2636e85aa8d571b746bc424d99820932351ccc10fa908ae1158c968d4308ac64c400b8456002a0ffc1ff192d1a760ff8c988c4307fc00544e58d461392268c6a31929092612484d08b3b09242ce41ed83da13422b7c3f5098a126a2b2c7990d550f5e2b281ba85070a0c2b742ef85de0f5a122c245149904f609e8a46868b1e941a245f58506200a2b9c8b7149513a62748a4a8ac723fc526454b90f21b22284c73314850fae1f58a4c85b70b6c52045018dce28f210fc509043d0fe64f8854a84ef232452641d587f21402082c1030209067e0cf85731482292c0ae82770be9067e124859d03fe332c0ea8573033e293452584b10ac50756620883703a9183666582490b3a07fc48488bb03a915ce124859d03fe314c62d88bb1216067c5268a47149615cc20a8a468ae71fbc48f82850c1a1fec52042e597a619cc172456d900e21e437144ef90021a720eac90b03a912563bd856c833f292c0cf82f9049216740ff8ccb09de067c124859d03fe332c24a890b1932080c3fb86ca89df1f5c4858c9904061fdc3654495906e125462044d58b461e520eac203124a1fda0cfca4b05f2067c206878b188208040ff84ef09aa292c0ea816502c60a7452344ef8c421f5c4858c990d960a1443944d5833e13542068a4b02ba130c02244d589de292c629822b02aa13542428bd303da16743eb890b19321b2c142887289df314c1158c4104021f5c48584d5090a2f4c0f687ef123e0a141268572833f067c26ac3fd1481067e0cf848517a607b42ce81ff14962904650890d0a6605540ae87d70fde326436584ef0ff1067e525819f07fa29021d5c7f70405067e4898d5709aa1a842378827148e0eac0cf47958f82080a26aca491496291c343835f06b621c452043ab83aa0be41e183ab094e0954113835b00f21e54369803301861352492cc990d950eae17c83aa9227244c0ff82490b3924665208ca107d21692489c919121a16a434f89131931248e0f6859c9243291c14e8686922729044898a4a923f326464a84f6922713644898c4104a524666658281121609242ce88370fae310452582f909291a7e5208ca107d21a7a489c2010fad24460718075016d24366508a4100160fa42d2490b801632642d1490997a619cc0f5490787ee16b240bc7e711dd1df63be8a448eeb0d7c40b474d850e1d32200cab9120e10020dac0130369192632481f2842f0f0c17c83aa829f04fc0a740e1934a1dd410b81be81b7036c47c80e081530a9405280a8920f291415e87229013014c40449058bb22912020c1bd054a01041bb464f834e193a47dc1f904ee183a479c39306f123a6010801904aa105c03981a10a31125652584c309290416083831702090b7e0c386670ef608240df857705be1a0c08e83f508611a0601f803d0d011fee3fd8a4c917b28f415280750e8d14de2a18ad50a6d22de254814d0a41079608c841703c904ee6d385870275223e4478a3c827f04fc423415190020542319c6330fe113a626184e88f1f01e43c748b5910a2932113c013001a0a7411344f18a06101c27845798fe21ef43d785788d0f291c1e68686913b00bc0d84899947a01b42e548558cae14c21f7c9fb119101c6523807107dd12ae25586848ac7292c0a6889c877b205c2eb42658a2209941de856290a7098c224444580f21112428c0f7060a1ac240ec10301fe264c2ba88a28a7709a43bd853a8d43292c17c86a08e5f2f9c3978be48a4b09e426083e70a4e14921b3ca4d034e0d9c2038a4a8ff7101c1b344e38e3e138a01bc0e5006e02da3f6c34b0a311dce071877289fb291401e84b107860be427e47d798a614b439f47c18d961fda3a6c74d113203623d5c4b9097e295a266c4cd09c91376206866109ba0dd23c8c8fb0c5112ce3f389a5096517462e88dce85831f9c16045ad859a118413045ab8b5616b43d78d7689470924251474d80a60f7c06c473f98b61fca306c7f7035e332a1f5c90f0d490f16289882e85ff291417f8722817717ac2f683eb0689012e02582a501760de211cca3d0c1a15820bec11d02fa08e21dcc3c507710f8640083e0841b07e410647338342095429d46cd83ce0c521eeca430f2e0f72364c8eb0fc2225a2b2c7d70f82159234fccad19851a266b584f50ff519fe6328c670d921b3452c467d99160fa41ac45bf890e1ecc1bd43cb879616fa31ec661112d18ee3998a40827f04fc428462594961304182839e81e30a740784367949a148c1b3461d9b9e0e246e844c7867a131a305ca4d0df61a922f8ca4d144221ec2f8456f89f20fa42b742db84360b6a2e8c8b51ba10f9648d87e307c915fe712871e8ae31d34525446f8ef6198a173c29505cd093e127846908de15522b6c6391145145e094845889d30fdc29044e39c76171c34444c7856e0c82255cae50cfd123e5218a210352199c274447d897211741304439949a11643308790861f202c1874421877e196a20ec4010a550f5e14e83bb0e7d0c0e5258303073d015602a805f04190f3e23e855484bb09742b1434583761f842b2431d8a62000c31441e983d2293213ac5d30ea5091616886a4847f01e445b4223861a09d20f4c5d313da)) (q (ReplayFast.packedGroup 6 0x594665815702be310410087d70d3a29345218a210b3e1b2c3fb83ab18a619ac1768bd30a5a02945e08a3d0ce61bfc2d58a411216358436e86010aba17ac73e80290382029c6b58d73032213d472987f10afa247c1a2873114920cd47128e3502e2369c6d78dc90b720a4c462877d10360cc20c8c15f18a605945218a4d144219ac2cf82ed02ae2904052890b18822f4c2968bc1199628f433986ff1ac20704014802704021f5c34e86cb0fee1b741d585ab0c02029c6b58d73110e151429e8191004a18cc37183151aae29145268887148628841768a3d0ce6150c3c48799178232845208bd31cfa14b4665876313d21ecc6458a471b4e394c2c085f707d21ba4138865d1b5e038c7118dc90fea16e4149891f1c69048633086ba8153129c15e8324814f29344438a43144214f408382ed17a614b45e08ccb147a19cc37f8d610aba17ac2a181f91942290473e876f0b2236ec48f87e1068a38d415f80a70982221c510821314921e7c09040a79aae136c3f886e31b8e16e40538a450982288409084a706860c7a053ca491c461d8c4978c8b1b4e394c72283e904e236bc14940a582ca290c5268a210cd6167c1768027004a00a40e081a906521b9405280a70482290c5108a45122a290444384c1147a1ba4054833d059a0f7c19d40a994820a9407480e70eda147429387ad090e1ecc04580a904ce0cfa120c8070e61029e0b28ccb14862934372815f18a6055c6208a210cd6167c1768bd30e4214b410087d70fd6322c41b8a4107d2328428f87a31ac235ac6b98633038205945218a4d014a0ca440580a70e62355a053c165148629340e080a50652202c39881651996290c52686e502be314c0ab8c41144219ac2cf82ed17a61c8429682010fae1fac645883714820fa4650851f0f4635846b58d730d3a1b2c3fb86dd0dc6070405283291016394c1d585ab0c02221c73e8027004a00a451e8bc10dd2039439780e31b6237242dc80a70fc6269430c8a470e460fd412089fb10f1029e3fa8a451c6a291c6d383cd0ace029a0dfc9930482061c43781be814f388c14940a5838229340b28a43065219ac0148025004e055c620815f18a6167c66582010fae1a7451086cb0fee0eac37282ed17a61c8429687eb191620dc2d58a4107d2328428f87a31ac21b7430082e71aae136c2bc86e3149229142538887035239f451e8bc10dd2197439780e501c636946d88dc90b7202940728a410736031c05e872508322a2410a40a589c6246c2b4880f057e036418d831f014e0a2c05283d50fd9138e52484811c4a38d47298292862b292437c8a4685cf05945268a431442167c33582ed1482009c0128a3d0dd2038c17383df09c60c541df8a46862b05945218a4d144219ac2cf82ed148206a40e083290dca292451e8025004e221c18a86e889c728f452486e50352241c02083c5148d0c5652383c5054a0aec35781f113f6113a173c315118a29240b28a43149a28840af866b0b3e0bb451e86ef1cfa055c0e08e5317822f4c6658a410dca0fa46458ca10a5a35ac620867318a613d436d872104021f5c3f588370a3e1e8c6b082310af636c434e86cb0fee1b743718dc9075616ac30085b90652221c0d48a21148e369c38a8513077e0f142c382a51b7604f43148583102e0b9a149c58702763774149827309c50c560e08a4d02ca290c19488071492221c37281a91442167c520866b004e009418c87990f120c542cf8a4d0cd6059418c81f91492290c51086e505da29040e08329110e06a401383df0dda036452387150a26191c494880f120d0c5618a8a2111f20e6c4698a470742175428980b3147a191c16582a4862b17fc2a588eb0fc213bc4fa833111ae0c52483c4c1120d24a60208a3c85cf37746eb82e6907b24a451e42e785120a4c173459f804a28f4523859f077e20f2494c59f077e20f2492ca4906ee0394071841f086a098404c82a5086e04a4243861308b1122621b8488923f290c5268a21048a17ac2ae46eb80f21baa489c77b0de509d613a8a4c921b008400f801904d21dec0288a3c8d57357c355490b947a19cc5e08bd3199614b462084d3194124265218a21114907560ea835d148d07560ea8a408ff71fec523487d8ef621f247fc3f50f011cbe397828e9193057424e461b9ac2136a263ca430dca186a048c4c714890236048808c8bdf17bc526486783620a7415447318f861d8236cca410db20852287c2f90a1d11c623887308c03208443385b084fb29240d88601022609f245dc52d0e42147a323c21b0c8d22de2ee86e710cf1ebc6b9479f87be1c4221cc417042a021406e43958106014c152839482d31e5c333816882430fdc483841f037a04a409086bb08721eb40d486e510cd10f621e834b14891da652483f70869092612487f30f3e1da4251487991d6053a210c079084121ce3d1852d0a3d20de40883830d46209e1f487b890071cdc18e8dd68ff70efc28a46b986fe195435c47f98fe6064c0f647ef91aa234a3eac51f0326139233bc5130e690b3e20482cf0ced1f062608260892b264c24a4351921e1034523835114811ef634e86ca89e3148c0d384f08f77128c28f44958aea12520a8c8eb02a11ee664f851e8f2b130c0c6478b948232841f48ca9104907b60f687f30f3e1da4390476592461f5a399c52d0fd513562d084d48757) (q (ReplayFast.packedGroup 6 0x6641b44059837a0164128859485cf119c2618801148e098438c87e90cc2147423f82c907a215520f3c6c70e9907562bf83390dca28841b28045149229042bf833914960fdc6dd83351c6a07546d38d6b09ea2f0430685af06e2332c3398bd303d6200447581e71246389465087bd0fee394c29584411aaa15ec1738d5f0b6e1a246d78dc30b9a09cc30c87a70f6e373c6e888b10725127602384da8727159448441d5808a29240ea4369893a0ecc1ec865e8327064c39f43658e0a1aa42e741eb83da064c0f54339948e01145248a4b06ca2902164ca471142191406d836906720b221bec1f9095d0ce6523807507260ce2164c58f109e0b240e681bd071a0df22e0c8f70b820d2230cc5c9075d184e1b0825a8c030cd42fb45f39c5217ca2cccd6b0b5e207c364457f948e166225dca451aaa15fa1d7c5971c96096c25d836080f70ebc6ec807a8513375c14445938b2639222e3c7670b8d17ee3b38e3c8bef1c7c2e345f38e3e38f22e6cdc91bb916de6e385b68b4b371c6ee45a18b4216922d1c6210b45002e00585a28b2f39f42cb459b9cfa166a1b0ce7d06c116e65108a4c83cb006c0f240138026180a274c4e9149514de3758a46892b03fc24a42af855e292a257c5371485082e1058a4086830d045254265895e0992054c0a90919134612484d08b3301145248a4b0986290452585390eea175c1d3815f0c05143e1fa830687530ea422c442184aa1082267c35f00c90ef617d886685cf2f4c62081ed17820b9a031c0630c990da60728127808e036a06fc4cf024d016652380e300ea037c02c86ac808b011452541eb83d61fca149c8e30fdd05fe29886cf0525058643d8a210a5101165238a41008a052c0b087750ea90586022814d148e130c24c83bf02fd0116523877b0b3205841b4835f06b6011452283bd08161d3c38343bd8b32291c0b0836906be0114522835b00f2130c1df839f061a1dec52085f303a6196c33143a98cc220cc130404589861764466804486d3291c1b48599077e2904287840b0be20ef41d4450f948e130c1b4859902c2143c522839f06160c341df80790ef629043ba85f303a6167e32d86628a1f143c2f8804482c30efc520815f02b60a740b083bd07510586526887b02c116665238a4106ba13c20bfc079030205fc2794591810a20622bfcd5f0d1236ba286c7170dc112f652686e503d101fe03f8214894b04443c842ff948a0af417f409b8142026a1e8c49f097a126212ec4a50a1a0f4412e457d801624622bdcd55148a35ac27a85fa87f328641fc428d895e0a32274c4a709d112de32f843a85eb2f4c1ac42b385ea0aca246cd6b0c821232159c03d096e0acc3e245739ac235cc3194569903e1b6a2b3c1110f8d152e011802108e1044608581110b31138e00c801b08e105865258a4d13da1b9451081610a7a0d4c48b871687df293448783ee89b70ddc233824e891b177440f828a8883292c26183f70ae50fe646b83f88833130c0a6818a87ab155406d43c1949a243c18b83ee8687204402a433d8af236ba19dcc5b0ff10c9e4c68682863f1b9452640a599420294520431b8fd61e2a18acda70bb9005600b801505f60cca176c7f10dc5049e093886c85cf01542688ca885270a4c29840a98c8202a2166cdcf0722374204ac48d012a1102145cd5f051502963f580a485331fac40842938da21742145c6dd116d09c62bf8e3a8483175c1d3421394961d5414c413b9482105c36a403b8ffe1cc2015c02b00760dda090ca41050e20e2083ca49083e1da207aca4119420fa43c340a98bba1a3c37340a787d21caa052cca900ab0fa41c1404182761cda014c90b1481009e0b28a430cd6167c5268a21014a157402087171996055c0af8c4104021f5c34e86cb0fee0eac62982ed17a614b45e08a3d0ce61bfc2d58a411216358436e86010a86009c01280290382247c02a80f51c4a14b45268a21147a2f0427a8a490152394c6dd88c5119e232c73e8a471b4e0efc2ee8dc70b7236bc05384a7057a0c9442e81210dde1a4a053ce3503f20cd41fb82930efa1dbc48384c107be1e7c08381bd0bfe0cec35d87e90c79015633581c102ca167c052802714862934510815f05da055c5208a3d0a8607e448f8e351b76157446580410e2e332c62082010fae1a7436587f70756314c5e9852d178219cc37f85ab1216358436e8601004a00a46ab84db0af21b8c6e385b900aa388c32e8a4680ab394c6ab8a45147a19cc2f58bc1194229045e98a4d144239f40538a4904ea07cc02a887b0a5101565238da7191604cc3d98daf07d21ba402a85f7051e1fd414940f5932603d20c8c6130d75048651e83bf07ee129c15e83250b9a02cc071810702420af425383f7147a107c17085cd04c2143428388b9016504863f48330820f0fdc3cf8327083e1f02054c3f717a619cc37f8d6107821fc42538d731ad613041ef8924814f1974523404182ca332c0ab815f188208043eb869d149a290c510859f0d961fdc1d58c530cd60bb45e9852d014a2f0451e86730dfe16ac520890b1ac21b743008543004e009401480a7081a246c48a8179149238947298107101602a448383df03f21dbc2ff80410242152a054c4f5066a38d473e8d6b1ae61fc437188eb066221745238da7077e36bc6e485b9052602a43be41078cba291a053c80b020e) (ReplayFast.packedGroup 6 0x5861df80790b3d0256345823d149605940b1829d046e29343728a4105f20a6c1c985f1099e1b4c1de8095149a0efc3728a4100f205842b080bd0421025652484a7012a126a351ca45149610042b8468b87fa2902342c29d10ed19ae52584a10972126a2b7c03f0d6d063e52585d70ade230417b81650da61fa414e818e8423084415246538ef618e43a989270d01165612783138ca61f04094884c80eb01d42ca80b304d20c4a319c98b0d861a1209bc3390cd60cac6e18137023e1d2429883d30c6519ae19c832b1b861d241e986190e72373c6e888b3037e355c0f34663807e1d42007c04f001d194662088ba80ab3284520866300a913e65e9867309f10d5e2b28357081e38d4328462b8aee1b04315866a8d071c842da450f9492199c298831d0aee1b0408c868308c6143a344c25503420b4c0f282a483c7039407181e28cf71eac130466b8aee215a331c76518a6310429687210d1518f62d2863c808b291427a8da70fb601120cbc197037918f63db863c8cbb1b4c121463d84e6064e3d385f7032518ee44e87068c431d243ec86208c0f0dc46e1863f0e7a1ce43db83af8be60eba0c9c5650ace064a1d7c607066a0eba309c5f30c0d075e40285c90a4a184c0eb46219b861882319c7390c31188639c82950c31187e2b283608c0f171c3034619900a1724292825b0c270d84306c56506ae0d3c32846078a4a15943094397872e15922fdc7490b9f1e9c2b2400b8456002a2e6c6a1001516de19d86a08b6b0a6402a87b90d4516ce6dd85b08ad715ac19545b189620cac6e189008b5b191447e44b391d612ca2cdcd6b09c213dc2ccc81f0cb1165e6b587dd0afd164e1b8828b0a5a029219ec61b067916466e183399ad60ce20f3cd6b03cd15fe176881f099115e6258881f098915ce3ec881f067915ae6d387d88ad336ec27d424d8532093212ecc8b04b908c62fa86df1ac208c20a2c01b003e0512009c01f117900360068012831316740c481d486771d94491833a86af39341ab45679c96166a2b2ce4b06ad14ae6b086dc8a4b394c2cb44ff904216da27dc5b10b6d0dc61b885b689ef20842d944e18b6216ca26dc8210b69134626884f6899b1fac27b44c98af21b8a262c5791b6112c63f88db0893b09a412a855c890b240c51e425d890a09721dec2b70779079601181e487230e4452644998faa1332172c2e517a619cc26842b38566291200ac011002912560818494890b07ac399447f850a166222ec7f709aa1662220c9e513ea278a21ccbd304a1025604a8a4887cf36ec03d43db807621aa02bca410102015c02f82a287ab292c258860906810f465268881122a0dd217dc3330eea0bea13cc01904f107ae0f581d4836f293451081b682a313140a840599b7601621daca4d076a15121e0c10f0eea175a14bc29707810636729818c8777056c1e442418a7209021dacb050a7d0ece2688ca8875f103c524434f866a388a195c34f0b9901663db805909f50bce522899306560bcc3e188a2800f0ec4003867a872b0d6c13e4393853a0eec1d94365948e0af41b243918dfa220c2a2435387b20d4a117c439148101fe520807f0379051601186c50289027e03b822f071e027a1c4ca49094e041a137cc8b18820924649826f191614b441b438589c612921a1ca4119420fa41a1881486d7191c36c436980b606f21b2c3bb00e10d4e1da83b2864f0cdc1938a588687314c1a14279948209e40d0801f004218ec54486d8849b2094413824c8687310429687ba867315cc6d7432d843a212a0c6ce2b0bf6063420785c7075d0b9e71585fa8593373c6e8838907221eaa12eca410a5a0d0a128cd6b0ad20a3a123c5f70b92103c71a418d9c6a063202cc0590f2107f60c381fc83cf1ce444d86a70fbe160a038ca4706be01c20eac59d0fad06de526888706a5067635086ca8333226c7148e391c9a166c0eb836109c2391c2c988130fe9064e1b0825a831b1724123418983260922051c8b3090501961c2838b14ad01662b38582808b369c44d858310e61df201ac57f067212145258045149200d452283f70a5500d619c8059006a29042bf828700a621ec1ef880f01b100d602c8a4b099215fc0228a4906720fdc43d8a4714820a1c098806502ba0974292887f03121c440cc803511f20f6c042862707510196525833900b229040ce804514921dec2bf86e507ee1324029866714420a1c3b785ad0262063438784af0a5e17ac0518065106106760228607149106263b785ad00a6037c20f81bd0cc2147413081970fd20f52051c001037618b434c878280cb13240228a4907ee16b41438809072a020c1f383db0d76118c02b851d04c2039c196856a80b315fc0228a4906721b9452583f710f6288452388eb10020efc520828703aa057402c87e713f613fc4078065074a0e840f34065948e097440088ef059203a40738065098a067443c8391039a0622032ca4700ca057430f84990bae06dc20d8429014501662bf8a41050e016412883a11055094602c8a41149601145248a4703aa097419c857f050e23ac43d83f7074a0e84464849f04a2127420f425188ce04c42618719075214742c840599482292c0228a49148e075419c86e50afe288414388eb10f60efc1fb8131148e09740ae846705ce118c22e846108be093c02c84c302ba011c1b5818b0746))))) (q (q (q (ReplayFast.packedGroup 6 0x5e416b862d0f061a5c34a864a80b729241fa818f091206b402d416d857e14520abc91d12361c5c1fe8a408093234446580ef076a29242a2840d0a7e012404a8255148e0efc03c842103560c1424388cf117e13043128843004e153414e82bf06f504de2968c4104021f5c62984a30b6901260378c41148617a45e9852d0ce6314c6658bc10dfe08043eb86a10d961fdc014852b1aaa186c26485cd05021b240778a470ad2291427a8079077e234446583b5149217ac2a28a4d0bda0b4419a8d550c3638d42f483df0cce3894206853f090e233c45f88c51b7615ac13985c50a4a096c1b085650f4e369c19e8dc30f6e373c6e886a7115a22cc09e8187026e216c41d883f10821e4444b86b3009217fa09bc557057e10cc0de879f148103ee2808137105503be523835d09e22902057ca49015e20d411f40c3872a01e40e1824a80df01bc51e82591481026e131811511be177c39a406f80de02142868a3d01de29341318a47077e0d7414686710a0601e40da837f006210440d980fb01360df2018c1570062030c33640ef82c2291c077835b06be05b42868609149212a41fb849282db29040db81e281df290451e8a47077e098c15683e303c60e5451e8263077e01e401b826504a609ac037856101de05b2156ca3d148e1434338416d947a098c52484e108b605b40de40ef8dca015451089ed07f21d8c3a983b501de245c44a89f913ea224c38b88010a5e1ddc198426b90f629340b041e583521db20b6c5fd08ee0792077c82d096a14fc20686610b2901be0b08a4100de06dc0f18a4680df29040778467147a291c037816c83c728f4286826300f20efc01b877504ca043c2fe837d053a1d540d882ad09da0bf420b88b9022a142c0ec41b7949a28f45108095036d05be08d867682db29241fb8a3d077e12a4286816d06b60ad41a9816f086905b6524850d095218241a0406f94920fdc1df806e81df0584526887b13f60b0204dc8b909d901be52484a908ce11ec135806f111e03bc07380e903c60a94183850702da22e452b809b04c114361d28a3d1482139e1848874849712142a640518496293200cc019003e008402844e1949212a42658a4683d72f4c33981ea88bb14640ec8487035214fa1b1c1a114810c5e4f28a4c84ff21ec526424b90f6158a11fc4a7114d06be12a824b04fd017e51e8095035e0954523835d0a060efc1b18079047e1d7c18b805f0d7107862ee86e70f5e1662043c6cb08b901f6043807d03c11006043807d03b100d601a8a3c811f09a412a855e8113022404743f183da314c296868287df291c15a87fa87ab06ec2f18588811f023c0ec41ab83561cb2126cc8b124607fc3b286cb18a63104296872104990ef649181ff0b46292471283350c7a218423f86ca842335ac1084043861a057c0214327864e322a108cd550b5e08421cac07301c615821bec3bf0ac10976339872717a6097437f8327806a314a18bca47077e14da0cdc07904ce14440ef41978336065a01ac095006a290a188c3f106f10ba62bb846e85c3310410087d70a5a314c66584a3014908de19a856482c329040b08a4a82a3373c6e88629116607340a8823685af143452142b381521ebc2ee42779b9e374429888a9116218ac2bb8999064d067e27b868f09c10676629865082ff17b43344161948e101c2918728826f09a41be406b812a2294273831680ab015403582d71489025e5218a4d0dca288438783bd048901ae04a8a45072a293417088851492133c52383cd14960154178878480ab015404b82b31496291417c806b07a9025e5228a4b00aa129c52382ff012e0b8417c835f053a100435180670825025e04a8a43006a0e541708a4d110a133c6f183ef1c6a18e46298c41040214b439f877b0cce01546b58dbb149629140cf8d571996291c6d382e9007e194c34086b70c66287450b89270d821afc0bf8277062206743fe87f70b5e0ffc43085dd0c7e1d241e986190e72370c3ec86590946029202ac055148e292c52282f905c2185c04b835f07a901ae44c8a4480ab02545218a4514960e541708a4d110a292426782f9078618e43bd866713da1b94523835b06be01e402a83dd0bc2179410b85d302c201aa02acda71aae02545218a45033e332c01a8c5318820804296873f033a1fdc3648ca114820e541708a4d110a29242678de30ef6199c1f78e351b762f4c33980550e420a2c2c981371782134a035c0cb01ae033c3a380b303621d54340844300d62302267ca43149a1b94510870f04ea0ef62f586f4872b0b841ae8a4685c30b8452043678c3e096a18bc1f90edd0b865258a4705c20d9c52280951486288414d42e19496291c17084f114990b86522868705c106de52186e5036e27b437a870f0bd6232c43142e1948e292c2788095148629244f686e5096a245c48a8a4514960be452386f50e2e18c216ac7dd05530cf43e587d8847b292452383950d0d053e3f388470b160b744fd814e82ab21ec0aa423b91f223ac10b423788c6145a108c659148a13d4430857b0c7e18820e1ca49094e0af40e182e082cb292c17c857082c329342a482d502ab22143184095948e2904525868d012a291a0a7c317029d025604a8a410a65025604a8a450d16292c0aa823d047614ec11b816114920fdc1df816502c60a7452084cf0bae1b4c15a82a90d11) (ReplayFast.packedGroup 6 0x1242f485e71486174c0f482550342177c12180cd004e058c14e4049802635540378c4104022f04124869d0b46012452687bd0b5227ec71a804f119601944678a47077e32845248a450e3a264c1f48dbb0cc2234445f88c517a6208c33983fd0eea0ecc2f68275104a174c64586c90bbe14f46d38499102a0a2c1b8806309860a1c098820b010a020403587550812102c013804d0e0e062c01f86c50a9a24e4255406b9492174c52289930e321c6c3f480a10b7a06ec302889f0f1a06f431781cd011a153c13482bf02860c42031cda7191619cc1df8a451492264c7118bc11b7635546208c530a5a19f430d833d1b860cac13980631c8a1fd449880e300e9019e3468a4680c714b43ba86731c460fa46aa8c4100c60c14033828f1996095420d805f10e1019e2e28e231b7624043d3856704b615941b04063825a064a02fc0110d09013e0378c4104022f04124869d00ca0fa46dd80131aaa291402486611196234410383fd0bd217b41fb8bd30ce6134402f8ccb0fee027c02783f70092019c523404f949a091471a8ca1066a119c1d983830d5602ec0318c530cce00a430d84c900e2241c35d84c107be06f41bb807300d61d6c076804f03f2150c13483950f520ee4275847680c71c64143813100c6107a038c52d00e102ee6208bc117a60804124869d0ce6134466587f70d560cd471a85a30b521b246dd80e3049e1c641898c531ad60544296802909ea19643e384f70b2e131431f8dc312020a540eb85c5051214941cc825b04ea0d8471285ce813f0ff41fb85e90092198437780bb013e193a05dc0131aaa01bc6208bc107fa17a45e9820104921a7433984d100be332c3fb879f1ad60ffc37784e30a5a208c2f680651b76091471a80a5066a19641768070813f0e741d0802b0d2501c66aa8c4104022f04124869d0b4617a45e9867309a216a466587f70d9235ac1ff8823014a196427d85ed117e01c407a8327005101c66aa8a450f9213146e185a512020a542e28a470a4a0efc03c837d04b61a4c1348361007e1594179827080bf004c6aa806f188208045e082490d3a168c1fe85e917a619cc26885a907ee17b40328dbb0092198445f852d012a017c26c874b0342322c1228c53049a04dc3648ca10d561db433e861b099213ec03886ef0ebe291a038c3351c6a017c04a88e91aaa291420f862906261f242628dc30c7a3894523842105e501962f583fc80bb068c4324013809201c45268a4107860be433088cb11a20ff42f585ed00b603bc523877500ba0af415882b71492105c2e985ef0bbe0304009847702a5017652380ef078601240388a4d14820ff402d85ed0bd6119c05d82f90cc2232c4688065018601c45268a41148e1dd41fe85ed0bd6119c05d83c305f2232c468802101c6140413c80810c9a004c1c3826704be027c3d5846b0dee08f407d85d30742177c02e40658712174c2f7853d0bbe16fc1bc835b048a04bc25084ad01820e2c07c8064825f29041e1805b08ce0be4097826704be2904335834100ca009c23b88aa825f29043ba83c300b61ad410283cb11ba11dc127812f115e027422a41538b4e06c207cc55504be0812060c05b148206f4455812908ee009c3e78747018202e410540ef80f2291a061ca470bd2290c0388a4104aa090c0b180270a1209ec0d0826d012a02ec1e182f904ae0b4c222839301f21eac235849a81770124038866111962344206853d090e030c3d98a47081a290452683c305f20ff43ba87550e8e009c01987cf01c602e4060820b026604a40f9834d00961c5c05d87c30641030e1fb8a4880e30124523840700cf19843948a4080932904523804906ba13c2024ca470092232c468853f0a8a0ed4243840d1492129c15e843102ca009c033892080b70394384404991a2232c07783b50a8a0124206853f090e016c000817902e6291c03888310eea2902038ca47077e233c45f85570986292452288cb118a1e0447f83a70a9a0e9401f87fb0d2610a437780e30dae0734448405b81de232c4688545076a2924024805b148617ac2f6840d0a7e233c45f81bb038a01c40af80c30092232c46880ef0a8a0ed4524805b148617ac2f681bb02a601bc3028a4504d212bc34c87828187291c5248487077e01e4280829d0caa12240b683f5018504b6522877d09ea16ca038c8cb11a203bc1da8a490092016c52185eb0bda06ec0e284c3074e0e942eb83091481016e0ae81af035a04b2024c8d1119603bc2a2853f1aaa233c462806f009235ac0c38c8b026e19645238a45009213d46b5806f188208043eb8c530b9a1a8446888cb01de0ed47128a490a8a29346aa86cb0b5216bc0c780491ad6291427a8d5500de234446580ef076a0efc2a2840d0a7e121c52688cf117e10840ab8e350366095452480790356291421083bf081a121c46788bf118a17a42c6875f0caa016c2a682bf02da01c41ad865d148106ce5e9824d07fe0bb40d98255149201e40d58c8b077e121c15f816d0866369c038835b053a1f646dd86d31b86088c31483bc836715341fa843709960a94169418f9486332c2f485eb0bda1fdc168802907fe38d4264877d066a15a42bc832b04e61714292825b06c215942d987a6826f14b46298c41026e33342f48bd3178219cc2fa4187949a291404a88a50e1e279c521878915ce1e643a086cd0662)) (q (ReplayFast.packedGroup 6 0x29320d3c20900a9066e154833883270b5419c415790fa0152086c49500a9042601a810d02121c34243815680cf291c15b8066831f31041f8417d82fa096a0c3ca4706b611da04ac0951479015602a8a3c82fb0d84032415582aa29320bcc3db149905ce2e08a4c807700ec5264171898e29320b6c6491499058e1978a4c82bb205c526415987c229320abc4dd1499054e43d8a4c82a30f945264009801229320a4c2ab1499050e3818a4c828314d4526413991be293209bc80f149904be1758a4c825716f4526412588862932090c3491499041e16e8a4c820b0c6452640fb93ea293207cc887149903be48d8a4c81db2c0452640d391062932066c9f91499030e37e8a4c8183243c52640bb93d2293205cca17149902be50e8a4c81432bc4526409f923a293204cc6fb1499023625080f908d502262ce87bd0d3e07540ff8071806a322a032ca4b00ca2902036c85918a6332c25185b480d731046298bc1046501a618981bd01e61ec2032c523080e1ca4523406380da10aa024c73b015d004e0d48a3d0026018c0d38a4d10f606a4510852902620a1c1058a3d00920394023866706ee08d41cd871d0ca9018e0d38a4d0342123a024c1a9006a069c1f58a3d005628840d0806f0c1e23ec0d281a30bae04c4261887b076a198454a8081009206a40d383eb147a00ac0d2887b144223ac3338235148e119c0428a3d005623ec09884c3006a01e41be80b900c628f403c808d0a22093a031c3a907f61d540448027031501260de8451081a1d542a080270bb21e6c24387b3148a00fc29786990de606e408e84aa805f29240158049006a13645218a210de223ac43d80630036008c0ac821b024a0b6c1178083101e1fa426187e108ce14a428e86fd0df60ca401786050f4a07043aa8261148e11a403c819b0aaa1d143df40639492018c01584d9148619bc406802f148e01e403280490012070452387750eaa01e409884c307020d6c418839e80cb0a943a287be80c7018c2618a47077e13645218667006a00ac02484d9148601bc5108a470eea01e443d8065081a01ac2ae849d07f611043bf883d090a076c066811d00d20d741ad876b11ba27e452284ef11aa05f42a840658092136452186f1148e1dd403c88eb10f6019437e86fb06521e94000803b0ec21f8452282bf0bb223840d8812b0db2019c33089fb08a101965238049006a13645218a21005612741ca81bd00ca222c26f872880d7291c3ba804909b2290c194803b148a17643aa406787a22284243813880cb288443d83b507d619841aa812103de1142031c71d01ca011c02484d91486199c1bb839b144200ac07284d9148610fc2ae8067065101260248a4d080e07dc2918a40809329341d282ae805700ac520402f877e291a015c02b0bd20ff2015c02b080e148c3948a468057004c1fe804900c629241038e250ce62f4c0378bc10eba332c1378c41040207b434e84d10fee0fa46458823149a328424c87a30a5617b419480010b460a142d5852d00ca138c377879f1ad6165c3ee8a471b4e0efc03c877506fa15a419c805b0d2636ec12f832b1aaa04b4017802b1b8609cc3c983d907c6314c1d883e70c25019603283bf148d01960318a4900ca291c23383f700260ff40248417040e17b45268329000206a41e280790a261dd40de82a50ac201740d885d70c9a0e1c1c7825f004e197c3d5849680cb018c52483fd0bda004c52683291196233c4628065137201ac08287e5057e01d2035c065090e01c40358079148d01d635781f1114101960318a4900ca144c523406591a2232c009814907fa17b4032807100d601e452340718ce62f4c03783fd1782004c3ae8ccb009209bc620820103da1a7426887f707d2322c4118ca109321e8c29580631492241c2cb846707ee38d40108481040e17b40a488cb11a202646dd8389020e29146aa8071093e217c05d406b87fa17b40098a4d0652018c52487e10042107c23383f70092081c0d488cf118a11f413086110b1e01ac28e821f0716291a035c8490aaa0f641bb4065949a0b443ab406387fa17b40098a4d06521bec02487590e8605240d488cf00de174c1eb8063148e0efc1e2806700ca0aec3fd86af00760e94069832280c7004c1fe85ed149a0ca40d488d1148e018c03583bf0eea0f440288c5300ce19841aa8417098604c4228803b120a1d52035c67300260ff40248c8b07d201bc296875d199631045268ca117a62f041188e231b76233c37d85ed0292174c1eb88d104de08040f6869d09a21fdc41184990f4614ac19485a3050a16ac3ac8743148e369c1df82b309f6019c03183d100a2198471a81e50c5218fc13980650042152c3fa87d90b8a370c3db87a70ace0d9a032c1bd054a071c331869280c70ff400985ed0652291c1df806700f21bec031848700260ff40248079077e233c37d85ed0292174c1eb87590e8606a420b81dd03ea01940de82a5038e07f4349406780b600ec5224065802626e40a485ed0ba60ca437d87590e86232c462806f039a0d140b88937028216b2031c0131372121c52383bf0292174c46588c500c607c43f088a080c70de415f8344809f0ca4526404982c20c7a009ca41002622fc0378065009e29240338049148e1c741df865504d2095452185ed0dde1a4c01f82f28093013c5248065119623445268a47077e) (q (ReplayFast.packedGroup 6 0x1942dc41f380ca14f204cc0650131074e032831e83a338d40f741cb8126189c25b406180c20de20e1c6c90d56049a0dccdbb033d06ce14a818081e3322c5208ca107d203c2030c061087506be25581af0d6d02ae33381cd0fa6236c152803f015506be08e8546834f1df4020419f8ad60e1431f4181900a1724306817c82e321841b88629051608b41c1416b9ad629146aa84f50cb202ca0b2c04102c317cc123835702f9055e173856480e301c4629414f9c4a29242f98601046e05f2036c52d00d9049e6dd80a48243046c13187130e01043600e8287054a049a014cc530051005600a8a46820f1d241e98224802b28f400a826300f2292c1df84f3030205ac1a083c1148102f60da80cb06e502ce176856a814b0c5427f40259c4a165c05284ff004902966b585970fba15aa04ac5c503e501560378de2804b1cf43a48224802b019404a8a43006a199c3bd80151482015427a8d6b1996314c62082010a5a1cfc1d585af0f7a1fdc6508a3d063e06ac0b883dd038616e4057878917a619046f186731b76069c0cf80a51c4a1cf401280b300aa13d46d385dc816718fc3a483af0e72370c6d383391782134a012c05509ea35ac04a8ccb006a314c62082010a5a1cfc52186670ef600541d585af0f7a1fdc18f81c30c8206ac05781710f1228f42dc83dd1482069c0528e250ce62f4c0128ca11c6a0cd41118bc109a5029602a84f51ad60254665803518a63104100852d0e7e290c333877b002a0eac2d787bd0fee0c7c0e18641035602bc0b88789147a16e41ee81a71b76067c3398bd319422f04063814e804b025452180350ef6005402a84f51ad6332c6298c41040214b439f83ab0b5e1ef43fb8ca10cd2055c51e8a491c4606bc0d98bc1007e128c052864102c20c7c0d5807907ba16e45e98673018e0efc0598531052e039471a8675044500560b080951486005451e83bf004a06bc03c803f0cb602cc0e581d1019202fc1514025806a02545218157002a199c569858d0bd223dc2f080550bca0b646f18a4b1996314c62082010a5a1cfc34e84a3099a1fdc3bd84f51ad6292471283f70a1e009451e807914920be414d822708260d6c08981d311b900966aa83ff1b76048439e8da70c6e089200aca4b147a00ac51e867317a6292c1df8015075a02f40128095006a3104629852d19962f0437f4025804a292404a8a431b9e37441b7836d115a22cc1fb81b8804b02f47128025012a00d45258dbb1bc6314c62082010a5a1cfc2e6869d0946133466587f708fe35ac320819f0e7a041c5e08a3d006a19cc5e980950a5a31046658c53018e3282083ce2500aa13d46b585970fba15ac3a48225020e015427a8a3d096208ec3be41079b861ce41d740c789a6290205ec025012a290c51e83bf006a36ec6f1867317a6314c62082010a5a1cfc2e6869d0946133466587f708fe055c6b581af0366043403c8297178200fc32d85311c6a1bfc0598641033e039433a80bd03a232d43d184f9194102f602a8a4b09ea28f46b585970fba15ac3a482950b8a05f42b288050e72370c258823b0ef9009604a8a43147a00d46dd867317a6314c62082010a5a1cfc2e6869d0946133466587f708fe055c6b5802503662f0429886ff14823284320819f09a6053a012ca3d012a290c02a80351496041c00a8dbb1bc6332c6298c41040214b439f869d094613343fb877b02ae292471283f70a1e048439e82250e9218fc10b8da70af5005651e809514860efc00a81af00f200fc32d80b3017a031c0e581d10545005604a8a4300aa00d452588f9020e0f8c6dd8de318a63104251877b02ae292471283f70a1e048439e82250e9218fc01a8a4b14920fdc51e83bf012a332c6298c41040214b439f869d094613343fb8da70af60af425382f900f2081c209843506ca05943358015079e074c012827c829f01546f184f51ad6165c3ee856b0e920a5451e80551b760efc6f180951486055c27a81af0366043403c8297007e14c471a80b301ca19d42e2817d0aca201439c8dc31b4e1f620a3c4a705f2126a012c025016d04866dd8035012a314c62082010a5a1cfc2e6869d099a332c3fb847f1b4e2182083c0951486055c02a89a5020e053c33c8147054e04820a7c14f149908967128a491c6a0cd40f741e38bee078a111cde300aa13d46b585970fba136c39e85c502fa15943d3856b0e9104e66d38dbb06e1045662084a2814f290465080a681e3188c11140ed948e026e1ad83ee807b068c078403780aa098c03c8a45079a00f401b8911088e105c08a809b0272076407688c284472054296851e843f113471a40f181e211da007c255001e106c1774209878609a405888dd084e0a92082c60f020a06a41348868840b310410087d70a5a314c2518299068503fe07f888d0c2907f610383f70cf50016002822483ef09a412a83dc83eb190c4b683510cc907ce1cb817c83db1cf40f641ef8b8a07ba0f6c5c503d907be2e7817c83db17ec0be41e984aa0a820f1c56502f9026e03c809b1499069e02a81a704ed076e3448a3c812f02540b08096838b058404a84ce8387025401a82e082fb05f4032852483730b7c02a41b78f4a0f5202dc05b147906d61be8a3c833f067c2cd41b385d201520b8c09502e1027e04f860a835f11bc02a40ef81de0fb20d6c095114a29320d5c0950dea) (ReplayFast.packedGroup 6 0xac082405784e6014e6dd8dc312020892021ca3d006a19cc009852d007231045e08bd318a619f40fc8043147a00d45e9801318a619cc01c8c410a5a2f041418e251b76369c5238053006a292c4838a3d03f21dbc3cf81bc80a735ac19c83bf0fba0cac6e18273044a1edc096805b0c51010e51e8065046600d4523851300f20efc021879f0ede06f409e844e808728f401a8a47077e292c01580650466199c2898079044612cc4d287e7089e04f4152856101b612742c7830f009d00e651e8233006a291c28980790446292c131811b09520fdc5208121002a025c0e281ad030a241c0b381f9016a11dc08b8057037900d651e87970bd2291c11183bf007228f4111866708f2291c1df851300f20aec01a40398d5e145401c802f148100e651e83a50446292c33384790bd206ac1df82070a2601e40ef872d01fa0a7401383a7147a292c25f84b90aaa158201ac5e9044606ac3cb86550ac200d40178a40806b022c1b4402f835206843074013947a00d40098a49005e17a41118039148a291c2898a4b046605642ea83c7148213642618053060a010c0fc8075002629245208a4b00c6241a03ac8450209010e51e8a4b007229140178035046605642ea8013149217a41118a470a26290426c853900a60c0403a864707ee04c4261804300ee0d7c165807e80ef20c4181407583521e5c3074053947a004c5248a4b07ee290401c8a45005e13646658035191601bc620820103fe1a7c3fb8d550492029c3558da7008632841f485a105021b246dd862302e2291c289880109ea38944768d6b02d6196413987d91b86014c0e68433086e0afc1fa82c30b1a1e4417187b704860892029ca3d149600e4522802f1b76369c27a8d55148213646658035191601bc62082330492029c6b586590fb2370c10081ff0d3e1fdc0218ca107d2168414086c90c4605c40098e25148e1aac0b582731492144c0ac83c70ab223b431487b7044a027c0ae806302e606f40a880768027292c01c8a45005e17a411980431482088c0098159007615641e3804f049e096c47d86610276130c09880d0808f0a24252807a805f00e45228047149200bc127856d0012013a017ca47147a29040988a4b0986011c52480130e3a0a1c02183bf0eea00bc18683a50616175c3aa883102460e0436c4047947a29041438043006a292c0238a4700f2144c0298083147a291c2898079010201d2041c90707ee105c0de80df023220bc28e852703b222240fd8267032e1f42040ca3d013e290401a8223023220bc48981a9034203bc38b852e80eb011c0298043037a018e51e8a470576019411988eb077e1f9c03a405380a62904143808101b1011e51e8039148a13d46dd8d6b194200d46458a4107d216846aa8bd3124607fc34f85a90b5e2f040f58623104a0ffc05288eb050e19cc11980431496291c6d380790a260efc0908c4110461394078865902d61f646e184d919961e8c02c87c7052a160c023815d027a105c3f388eb0072291440082330086290452580830352004c11f814f12aa0a2409f8790808f28f401a8a470a2601e452082870086292c11284c302620fdc009836b147a291c15d84610d5e027422b4043947a018c5208a4b0026010c5238047147a00e45228223149600ac52084d900c600ec2ac804f0f2e183a023c0e5008e1dd41bb83a3074200bc1f7879280c728f45238a4b1492290429c8043053a0fbc0d88062807300e452040dd8c0a06da041c2a3010a037201cca3d01e600e447582330262291c52585d9050e06a417c87750eaa020c3aa82f90986291c15b886702b60f22041c22f01061fa41ad85da81e728f452383cd00b5020e51e8131050e06a436c821503ca020c08481b0807328f401c802b149500e651e8223007209a412a852e8073292c0f98a4900260a1c0f98a49044609e451e8a47079a01e4079813b007213ca13cc23304b507ce52583f7094e130c17c849a81e708cc52584c3026209e41278a3d044614a406883cd148d034651e822308a2034420681f3090e1ecc1bc80f3013a114a13cc021003a292415c838884ef17b42f5812e84eb044c2018412805b28f4013802c803328f412a81a100321f3206cc3df01b109c62b9852b05660caa0d9cda703261f7419580410b6606ca137c2ed0271070e0e1873c84db00240974077948e01dc479426b80021dd40d8406580ca0b12132c0650c0d04260328108806f019401b406780ca019a0ebc06503ad0416032810480a30194028426180ca1172108c06504210556032815482f301940bc425f80ca0f4212dc06507690636032818c84b301941c8419980ca06620b9c06502e5095e03284bc804f0194013425380ca09d201dc065007505b6032816c82c701940b1415d80ca05720acc06502b1054e0328152849f01941f5409f80ca027a0a8c06502a100260328008829301940a4414380ca050a077c06501dd050603281408497019425a424580ca0dd2121c065118e293209bc065026d06b603281ac825f0194097423f80ca1a92095c065025506ae03281aa82ef01940bb8a4c847b019445a423780ca2362092c0650249013e032804e81f7019407d40f980ca03e2119c06504fd034e03280d2819b019406640c380ca030a113c065062d030603280c08177019405d40b980ca02e2057c065015d028603280a08447)))) (q (q (ReplayFast.packedGroup 6 0x1e43ba867307d2388c5248bc1051e16c42c1816108ce1d5414482290c3a0b34256808c808f36ec51e80391aae074c01a80130a5a01043398a4107d22f4c0358019149200240278da718a6292c0008a470eea0124014833d1b8615f4645822b0d3e328462082010fae188c41282850b561aac0f081391c462914021827104e6332c1e18d6b1782016c14780590b06011c0b0404990e228f2021ca3d0cb2186c6b5800f0051002651e81d314820fa40098c53191608ac34f8ca1006a310410087d70c46209429680410ce62f4c03580391aae1aac2be82850b5600246b586590bda030c04c87a517820d642cb81390032388c5228667020206e413983c30f7e29242598e3500b619d43c885c502fa15943d387b71b76370c0c984c51b4a1cbc03c81e91995002651e81d314820fa40098c53191608ac34f8ca1006a310410087d70c46209429680410ce62f4c03580391aae1aac522850517820d6430d82ed037228f40e98a4107d2004c6298c8b04561a7c6508035188208043eb8623104a14b4020867317a601ac01c8d570d5615f414285ab148a14142f680c301321e945e083590c3609bc33387bf007e0f0c2c5810114960bc408180191c4609cc004879f0d2638d43c880e701d2119c02180491b4a01e404880ff054a099c0f2851d067d01263ec8dbb1b85010e51e8e2314921edc3d385c902fa15943cf86748073006401c8a488083010400c8a49018602640bc4041948e28f40e98a41148a010410d80790cce088c23c81a900fa022c2438a3d0cce088c23c8099018606a400c8a49041e1984021803f04be0372021ca3d079a01e42794041947a2914333822308f202640618019149223c4021803f006606dc07c8040808728f452283cd00f2199c11184790159010651e83cd00f229040d4873b04d606d422380bf01921f840928066806b01bc52540298a5a322c665811501e9009e0cd80410b06171c148815702f9006652082230032009c0b6824f00a2030c49d826c804f28f401481a914960fdc1198019038a291c01a8527040e0efc01c8a4505f210f451e8a47077e144c02e8405085e10b428a829d004e124a01cc17f0076013a01aca3d149601245238035054a039c07482bb08c20efc357809d071607f201aca3d005206a452583f71c6a0124009852d046600640e28c8b18a600d45e9803918821c84650851f067617342db84cd049a0a141f4867300d616ac6dd8a470a2601e46d3804308c2108c212845f0f1e0774196825504ce105c2388ccb0f4614ac1598127178208c40cd81b91b86014c30e84670395014e51e867317a61edc14a81810512160c3cf8250808728f452380790a2600d401c83e90466004c00c81c519162f4c126852d0ce601ac65080490052010c0d48a4b07ee314c62087210a3e0cec2e685b7099a0a142d58dbb1b4e014c51e8a4700f200e411980190052010c04c80c314960474089842d00ae20741f9804f02ee04aa02bca3d148e291417f892080a71e3c0ee8093065a0954133822108e2332c3d1852b0566049c02983f7063a0b2431a88db0d7a116449681330aa5014e31f8bc1147a2f4c390851f0f4619cc11880530336370a029ca3d1c6a19cc5e987b7052a0604144858304a21e7c1894043948e09a40da4029947a292c1fb80490026314c01a8bd3067617342db852d0072310439084cd046600640e2824d050a0fa4339806b0b5632846458dbb148e144c03c8da70446096c2948057008606840e48ccb0052014c5e0852b00d208c415988610c7e066c6e1806301c606d2021ca3d003208cc111825b0a52292c1fb80490026314c01a8bd3067617342db852d0072310439084cd038a093414283e90ce601ac2d58ca1191636ec523851300f2369c03a8269121a2f04238867d0a560acc09380771496010a03bcccb0462066c2b58dc300d2018a03aca4b0086014a034ca3d0efe1de40668dcf1ba20c742e8838d13160efc0554063947a2f0471a86731b4e291c3db829503020a242c183bf04a219540344057947a08cc00c81c5148e144c03c891300a609541b1878e80a728f41118a4b005614ba024ca3d046600640e28667148e144c03c82231496046410d864703b200ac11a4019947a08cc3338a470a2601e411180190232086c0248065013e025c3238261035208d40778716809328f4523851300f2006408c89130072199c1118a4b07ee118c0a28835148a1e0c024801503a61c2c0c84049947a00e4523801314960fdc28980790032046448981cd106a29142878dbb1b4e314c01a8bd3067617342db852d18821c842668d550b520fa45e082e5104a1b244308e250ce63284141828b0c7e09cc64586470cfa068419e8ccb051e014a021ca3d148e1dd404d8870803328f40098c53006a2f4c19d85cd0b6e14b401c8c410e42133418d8285194238941f48673148e144c03c8da714962f0414185ab003228f41118a4b005606aa00cc67d0a560acc09c80430032010c51e809f00ca08cc0098667148e144c03c822311d60efc0048243089e038409e817b054a04bc13b82d3018611b200cc3bf009228f4339867d19160a0c19e83390336355448382310032332a024c32b00ae28f41df8673002614b45e08c530cfa322c1f486670a2601e41118a4b00c628f41fb851304aa076c02489070ef9018e6658251120e) (ReplayFast.packedGroup 6 0x35c06780cb05f611dc13481f70d2604942fc803f00d6060c3a840258082015400a8a3d1482000400384671c6a291c3ba80090092332c0348c410402216434e86cb0fee1354043800500f2369c1038513004a29040008a4700121dd402f402580da0fdc03882f9076e085c335821900c6017417d400780b201040008a3d000a291c47b8079077e028435887e710a2170c16380bd0bf207da002c001147a29045238775001201246658069188214b40028bc104b9001602a80011482014c0158041006a291c3ba80090092332c5e9892303fe01a436587f7010e369c0548641027201d4029804100aa000451e801500b229045238775001201246658bd3124607fc03480871b4e1b2c3fb80a90272190401a820700ce0efc05780b905f20edc10b82bd000a0f8c3578c53000e000451e8a4100b2291c1df8035057a1abc10b83e305f2055400283b70476081c0338e3507ee1f9c032816302ba19ac0a38645010a22b410c844b043e083407040078052014c51e8015148201040158dbb0eea01e43ee83390372370c3a4829503021ce46e886a7116607c445688a9039e079c1048d57037e38940128007005901d66aa816b0cb21d2414a805f1942015402b8041005631046298721148a291c6dd8da7033a01143d1814f031a1df4021879c80e3014c020802b1aaa196452284f50c8236ec10880431c4a1194016404380b228f46e78dd103e201e41df8993001a02ac298403594820154000801500a601040158a470eea00240248ccb17a6248c0ff80691882216436587f709aa021c6dd8da71492388c01a8e35008604e439e8ca1014e188c00f800f0016314c01487dd067206e46e1874900df06043d3873910aa078a007c04100a600ac3208dbb148a355400784f50cb2373c6e886a7014600b2035c041005604d4085853110c21cf431f87490f4e078c33a84e300b60842021ca410082014c00080550eea00240248ccb0af602a4005818e806b2904000805500a600ac0208015148e29244d2806503ea388c3ba80090092332c5e9892303fe01a462088590d961fdc0438dbb1b4e029c05481390e7a007c298803504ca314c0148338803f28f402c802b00a632847118a490a5a31043398bd3148e04440068d571782208c32c8043003d01a65208a47021e00c2033c66700b100c651e8a4104c601e43ba803080c728f41e180cb0e8d017e26188310482290202cca3d14820ff202bc3e914810156645801580820052029cd6b0081014611e829d030e050c122404b81da28f2023c0c30f6901060208a46808703d403880c68083292c00083df060a0dca01cca3d02de2902018c001147a00241df85d7036200c41b94035891a00be01580011b76388c132800b097500ae6f18001948228f400083fc803f1f1c6d387d90b66059200cc34f004d005e3ee87c7004d004e51e8a47079a01e45258513094e012c192401184ea2922007ca4509ea290c0008de3199608444148382801b28f442d8577023e042c03c86670b0a1b040df855b04d203ac0da400b947a130c17c85d907760cca002ca3d0bb20012004ca3d0022005c1858602800b28f400082f9001a1072000ca41148e000401c800f001100060158ca1001614b40078c41147a00645248001044608cc12d86610ce600e41f48c8b0026314c5e0800505e9003e0378a4a8017369c01c802b0026314c645822b0d3e32841f4800b0312188c41282850a5616ac0f08139001e2f4c11180010032292411985290009003e51e8da7178200e403c8c8b003e000400c8e231492004c62982231496093c1df8e35001e28f46d3852b03c22f04339807907d201543ba8c410a5a199c24e85010caa11c43fa8629005e0cac1388339046200d4665402f947a1dd43398da707d209cc2e2817d0aca1e9c3db802f006a332c11887d91b76370a017cda7067236ec6e1400f8e7a00bc51e801914920004111823304b603ec066852b03c219cc01c83e91916004c6298a4b065609c419c833d1aae3554400806f09de003c1498c4111ae332c33f8230805f1d243d3824702fa15947218e4508e60a94169852f04d206d2002ca3d0002088c0098797011e0efc2c688f100f2007c0da823901920a94333802f091616ec002402b947a00ac52540398032292411180390bda17ac12b4039844606aa00fc223003e06ac00f80191492088c2f685eb02a6094a00fc233148e28f400c8a490002088c12d866100f2010401c81f915ce127400f80c1026e177c200820a803f28f403c801914920004111825b14820104009803915ce127421387970ce62f4c3cc87890cc208b400f801b0fea14b47118c53149604a43b681a1034a14bc0378a3d1916002c115869f19420cec3118825050a332c05385ab01f636ec71a80790cc23104014877f0a562f042c082310166049c2bf82730b8a05f42b287a70b62094414782cf11ba3552020ca3d0056292a01cc01914920004111825b14821984017876c806b28f4182841b00be0122016c127016607b2004cc8b00260812000c047147a00e46ab81d3006a004c29680410ce629041f48bd300d60064004804f1b4e314c5258001148e1dd40248029067a32846458ccb18822f041478587148a15f4115869f04021f5c3118825050a16ac35581e10272388c021827104e600b46dd8ca103a6322c5208a3d0a0a)) (q (ReplayFast.packedGroup 6 0x28f402b805500a600ac02080151c46369c65085a10002314c115869f19961fdc23f8dbb10c21cf45248a4700f2146c5e9833b014e02a431f874902c21ce46e183390b9600a200eca41147a0054029804100ae01540158a4b148e1dd400185d7194216840008c5304561a7c0048ccb0fee11fc6dd8da70096144c01c882f036200840148115014e1f7413880a90e9204e414a8011148a1df4022814f066a004e0218026802328f45238079077e00cc15e80130e8d000e0208057002a0154029802b148228f465085a10002314c115869f0012332c3fb847f148e01e41df8a4b1b4e000c1038513007220bc201805d022600840148115043a029c3ee827108e219043a4826f052a007451e8a4100a600540208057005601546d380091996000452380390042029c629822b0d3e1fdc01487dd04e2190465085a108fe144c02e821d08e209bc3a48295022a044c52584031b76004451e8a4100ae005402a802b0082014c00089a500ca369c0048ccb148e00e401080a718a608ac34f87f700521f7413886411942168423f821d08e209bc3a482950a26292c6dd8079077e0cd40fa831d004e1df425382bd00b60182008c011003d007671a8467001e0be425382bd06961e84030400380ae0154520801500a601040158e23194216840008c5304561a7c0048ccb0fee11fc5258dbb1b4e075405380a902721cf40118003003a014c02a8057148200ac00a80411c4632842d0800118a608ac34f8ccb0fee11fc6d381d5014e02a409c873d1492292c6dd8065134a07d4298863f0e92058408787390052164200ece35021e00a43ee833904e2370c3a4801c804729040048a4b0046043c00540239482292c71a810f00ae014c015805500820054004800118a600a46d38dbb1492292c0028e231996075405383391b8608ac34f87f70fba09c43a487a71942168423f80a902721cf412381990b061df400381ee801f010402b802b00aa292c0028dbb1942003a00fc045029d00760158e2300de2922005c05500ae005402980410056016400089a51c4632842d08c5304561a7c66587f708fe369c0ea80a7015204e439e8a491b7600a43ee833904e2370c3a481610e72373c6e88791116622b40b4801e8003015c02a80150056010451e8a4114961364665800b014e32842d080890fee11fc5238079077e369c01082630072388c0118a450af604e439e8287005e146c00e8055147a29040008a4b09b2332c00580a70042052c1438a470eea05341df84c3021e1d5414e8521075a05d406a8034803b38d43b980b7026200740628794805f28f45e081ea804701545208a3d14961364665800b014e008420a8a468043310442c400b8056014c5208a3d1496136466580890fee36ec6d38a470152008417c802f1492002c3a4819f0c7e19646ab87750bb2084c021400b80a6010402a80570056290451e8059004200bc524800b1c6a388c65085a11496136466580890fee11fc6d380a902721cf40f78e431c8a11d432b83471b76060418e87391b861f6432c8d5700461fd40e3898505f2291c03c83bf0eea176407182130162199c0df4023947a008452383bf00b500860298a3d1482015402b8041005600540058e351942168452584d9199602243fb847f1b4e02a409c86411b76291c522816b09761d240838dc3052a060439c8dcf1ba21a9c459848303de388c01c8042803b00ac6dd801d0046008431487f5012900be525804b09d20d94418400f808a075a005c0011496291c007800b1489003e02a8057008228f4029802b14820a1c52387751942168452584d9199602243fb847f1b4e02a409c86411b7600bc5248e25040e012c29c800f0e7a20c431d85d9009a05ac25d87491b86053c39c81310986119c30e82cd0c5206540c5402f948228f401d8051009201943f38a47077e00bc00d810d047a034c348805e805f26940174051948201640608a470eea292c00781c1000a05b401fc03f037500be02c8a4b0076264c06080650fce291c028802f047a091424380bb044e018c03388f511ce0cda033c0410d360bda031c0050cce05b401f84d7037606a42ba81ae805f000451e8a47077e1a443188053147a290402a805700821f9c65085a11496136466580890fee11fc6d380a9148e03dc09f8791005d014651e8a411496052c0318a4100b228f4060806500a2291a031c4e7000228f43188a4680bf0164020803b02da0a9c0dd4049947a292c0248a4500be00045238a4b02be29140ad829e80bf12442ec80011496291414f8a468093010428d403f80b2019412c40098002290451e8a4b148e00243ba8870806b29040988418805b01540158a4509ea355436585b50fee070c012400f801e2902012c053008200ac3ee833904e21d240d38160801f292c0258792800f016451e83c300b6199c3fa867500e6038c3608693016215ba002ca41000201040158055148e369c3ba8069001236ec620804910b20804665869d0d9613543fb80071c6a009452480050016291427a80430422029a002c059008201540008a41147a00947118a470eea00240248ccb00d23104100852d10b21a740438da700ce1b2c3fb8007000a29040208053000201543ba8009009215ec054800b00d900165248e3509aa00146dd88f700f20efc0508c5300da128c14c800f05f2085c03180bd02aa) (q (ReplayFast.packedGroup 5 0x369c0048ccb0002005c01080a718a608ac34f87f700521f741388ca10b4211fc05481390e920a542968115040636ec5238a450efa010c00c802c8007014c00a8a410082015c0158055000a006c6d380091996000400b8021014e314c115869f0fee00a43ee82711942168423f80a902721d2414a81151496291c3ba80030346175c6dd8a49009611dc008801e800b292c0028a49000e0fdc52080031492012c23b8a470a26292c3ba81a30bae129c15e87710021001e029801500ae01540158041000a369c0048ccb0002005c01080a718a608ac34f87f700521f741388ca10b4211fc05481390e920a5408a8dbb008a053a002c04100ae014c00a80550056290451e8da70012332c00080170042029c629822b0d3e1fdc01487dd04e232842d0847f015204e43a482951b760ce46e181150006291c03c83bf1496001402c8017148e19d400680071489001600280c1001638d40c08e23001e1ce428984a7007a010c17f400580ae014c00a8055008200ac6d380091996000400b8021014e314c115869f0fee00a43ee82711942168423f80a902721d2414a8dbb148e00747118013002a290451e80530056015c02a80410006012c23b81a9149600040028ca10b42314c115869f0012332c3fb847f1b4e005c01080a7015204e429680291882291c0d186730d0e129c26b82ff00ca13d40118059002a290451e8797008e199c5238079078600ec2ac8141046e013c134824b0d6a1954243803d11c9008e5e08e35087206ca009ca450efa004a00eca3d0056010402b8053002a015452080030352292c00080050496121c6d380091996005c01080a718a608ac34f87f700521f741388ca10b4211fc05481390e920a5429681150406291c03c83bf005a07bc01e8e35038203bc0a4803e802f290400181a3149600c4523400b81820742001ca470016292c0018030801700ac0208057002a014c02a8da700020024620806d18a608ac34f8ccb0fee00a43ee82711942168423f80a902721d2414a852d022a00840058e35003a388c524820303de001c016400b9482005451e801d0012291c03c80170036214c00540178082015c00a805500a600ac004801d1492388c01280010182269403281f5081e32842d08c5304561a7c66587f708fe36ec6d3831d068e218439e80231aae0ffc2ee863f0e92009c620802900da005a012c05700a601540208a3d148200540158001134a01940fa8ca10b42314c115869f19961fdc23f8dbb148e01e46d38a451aaa15ec28d83ff02722f4c39e833b014e05ac25d80250e92370c014816104c6112440140279482016451e8a4b000a291c27e80368047) (ReplayFast.packedGroup 0 0x28f452383bf000a016c02b8053002a0154020802b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400009080000040a0001000000004000080084000000020000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400009080000040a0001000000004000080084000000020000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400009080000040a0001000000004000080084000000020000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 86, 91, 103, 122, 156, 173, 175, 182, 207, 212, 215, 234] 0x400009080000040a0001000000004000080084000000020000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
