import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x188f0a2ac)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xee17c2c857) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433863) (leaf 0x12689c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x20220438841) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21e42c857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b454831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19623c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c234467851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1541a815)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d452835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a625c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b7)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x103175) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xf61742d81b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee39c63867)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x10e1bd)) (.fork (leaf 0xe619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x16224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45288d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021e43b869) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842e859) (leaf 0x121892))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3946686d)) (.fork (leaf 0x13e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2dc53897)) (.fork (leaf 0xfa1742d855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3785f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de344678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x6d05a)) (.fork (leaf 0x1ca2b452825) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa25449815) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18c7112ae)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b847) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be35c6785f)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee19c2b837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a232463889)) (.fork (leaf 0xf21a432849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2844f89b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21742d855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bf)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1922a444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722d44a835)) (.fork (leaf 0xf616c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2c45682d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21842c857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e434839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10e1ed)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c428831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63b4758cb)) (.fork (leaf 0x2022043e841) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1578fe)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee1642b847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19a31461845)) (.fork (leaf 0xee1bc34867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762dc59833)) (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61d439833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e22c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722d44c839)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e234467851)) (.fork (leaf 0x10416f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d877) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5602c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bb)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc39857) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15226444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2581b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10317b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc31833) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe214427811) (leaf 0xba15426845)) (.fork (leaf 0x1622b45282d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43a859) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d236464889)) (.fork (leaf 0x102169) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1742d84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x10e1a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x15e29c4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b3)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1ae1642b817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18628c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0xf617c2e85b) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1de39c53867)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10d1cb)) (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31843) (leaf 0x123816))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11018f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc39833) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45582d) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d232463889)) (.fork (leaf 0x1d21e434865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21742d81d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b42682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda13425845) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13623445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d452895)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d875) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x16625449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f4568a5) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61dc3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15787e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x12622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35469855)) (.fork (leaf 0xf61d439863) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822c456891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17626c4581b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e234467891)) (.fork (leaf 0x10116f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d44a835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63dc79873)) (.fork (leaf 0x16626c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2f45688d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b9)) (leaf 0x1622bc56831)) (.fork (leaf 0xee17c2b817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19224444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf617c2d84b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ee39c53867)) (.fork (leaf 0x102a03) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x20230440841)) (.fork (leaf 0x1da2c4568a5) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43a869) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d234464889)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3945686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xba16c2a81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x72064)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19631461883)) (.fork (leaf 0x1ca19422825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18ff1862e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c63867)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4c821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61dc39863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1101b1)) (.fork (leaf 0xc21642b855) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b232463889)) (.fork (leaf 0xf21a432829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842f859) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1a233448851)) (.fork (leaf 0x10c16f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2e45b837)) (.fork (leaf 0xc21742d84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3746688d)) (.fork (leaf 0xe21b43282d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213425845) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca1d436865) (leaf 0x12581a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x63e)) (leaf 0x1822c457891)) (.fork (leaf 0x1ae15c23817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11e23445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10c17b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a22c448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2c45688d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(finish h)⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762d459833)) (.fork (leaf 0xf21642b849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d633c668cb)) (.fork (leaf 0xda1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a632c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18bf102ae)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c23817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f899) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105603262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434865) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c48851)) (.fork (leaf 0x10716f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5702e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1a432845) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a62cc49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bd)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc39837) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19226444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c66851)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf617c2d81b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc70881)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4688b1)) (.fork (leaf 0x16228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19426845)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e434859) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc4b837)) (.fork (leaf 0xba16c2681d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043f841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b5)) (leaf 0x1622bc56891)) (.fork (leaf 0xee17c2b847) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644b889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x10d1a7) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea2d459835)) (.fork (leaf 0xf61742d84b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19a32c6284d)) (.fork (leaf 0xd618c2582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844f891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xd619c31823) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x106a0b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842f821) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x16e2cc4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045e8a1)) (.fork (leaf 0xea19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x20238440861)) (.fork (leaf 0x1622bc4782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239452865)) (.fork (leaf 0xee1cc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623445883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c234467891)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43d86d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac3282d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16625c49883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426811) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b45282d) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1d439863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x20220438861) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21d432855) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa120fbc1f716cd128622d8b70893f26444c98b8088bf117c5b8449d921e2c1c511448796d62d0c45d447f877a2f741dc447d90862dd223cc2e30c79055e0ab877116e510e62f08b74869f0d3c1a4828286b70d6c21c446982ca0a5a233cb670f061ff222ac431085a0a2a229c1f116cd113e5938b74889b18842ee444193be278c14c443986a60a0a20ec7830eb9105e5b388071826200220ac11702320a2a209c6230bb910464868a651449100e4d689b105090ffe03f80ee87df0f0c1e4828a87cb402c80d42f785ee398a1f0c2f71cc10ece17b8e5e87630bdc72e43af85ee396a082c1051ae90eb60828d72875704146b843a9820a35ba1d3c1051ad90b9e1738d6687470b9c6b2439d85ce358a1cdc2e71ac10e5e1738d5e85d30ba46a4438585d2351a1c1c2e91a890dfe1748d4286fb0ba46a0437b8636339a1b6c31b19c90dae18d8ce286cf0c6c670434783ca331217dc2fb19690d1617d8cb285fb0bf4653432785fa3292177cc97064e0bbc6444343864e32120accb5b02b10d0623c8b7086330c644898b72867f2d8c050833d894a042219dcb67100e301c40243398efa201219bc33107690cd63a6874f17010cbe5b9890b14ca289a190c09505050bfe0868b6285f339d473b833285ef395c0008e5885e307b45b342ed958a2d9c02942eb871200e41c842e99a7a0af469f42e79ab635740b9c78916ce05ca0f3cd4b17723532082cd6905ae35aa07ecd1101fa344a005c00b1a46344468981e700160bcc18d8d23020a335c6738cf9001634946808d0a83cf33ac5d88cec820b344c6888ccd174e333a005c32f020a0c6c67482f319b60bfc66582fb1976079c17482eb05da0bc4173800b2032405c625400b80163162173c2e718cd0bc617b8c7085db0bc463f42eb85da323a174c2e9193d079e17c8cac820b0c6c17981e505f60bf467e8cff19d633b46738cd719b233346678cc7196a329c08282ef05d6321c6448c8318ee079c63a4105992e3244649810506410cbe6808d0e864f0c9c63982b118e90c9e1758c7686431cbc5b1431b99ba0b3466f42f383ca0bfc66441e586360c8417982ef05d6326464d8c93190e32246418c7703ca31d2190c2fd19510c6e17d8cb685ff0bfc17e82f919550bfe17d8cb885fb32840018ca285f732bc15d8cb085f30ba41798c9c85d30bb41748c8c85db0bc41768c7c85e30bdc1788c6e85ef0bdc17c9017202a312217cc00b18ad0bde1738c6485e70ba41778c8a85d30bb41748c7a85db0bc41768c6c85e30bc417990152026311a179c00b18a90bc61738c6285df0ba41758c7885d30bb41748c6a85db0bb4177901320223112177c00b18a50bb61738c6085d70ba463482eb05da403c8068c4085db002c62742eb85ce3172174c2e905d640448078c4285d7002c62842e998be0b9e5af8c5a80172d6c62640098012300400542e580122ffc00542e380122ff400542e180122fec00542dd80122fbc005400780122f4c0054005800a2e4400342d7800a2e3c00342cd800a2e340034003800a2e2c003400180022e2400142bd80022e1c00142bb80022e1400142b180022e0c001429996c22d745be428b96be2d6c5bd428596ba2d845bc428396b62d7c5bb427b9696002a13bcad5001509b649a800684bb24c4003425b91f6000a12bc8f700050956479800284a723b400542518f42001a127c79d000d09363cc800684971e4c00342478eb6000a122c757000509063868006847f1b9c001423d8dca000a11dc6e3000508e636f8002846f1b7400142338dae001a118c6d5000d08be351800284171a8400141eb8d3e000a0f3c69d0005079634d800283c7001c34b800483bb001c34a800483af001c348800483a7000c346800083a3000c3458000839f000c3448000839b000c34380008393000c3428000838f000c3418000838b0024340800a836b002433f800a8363002433e800a835f002433d800a835b002433c800a8353002433b800a834319cc004419b8cd600220ccc6690011063e3338008830b199400441838cc200220c0c65f001105fe32e800882fb18ec004417b8c7200220bcc637001105de31a800882eb16e4004415f8b6e00220aec5b50011052625a8008827712cc0044139895e002209bc4ab001104d61a2800482670d0c002413186820012097c33f000904b619e800482270cec00241018672001207fc337000903ae19a800481cb0bfc00040e185fa000206cc2fb0001035617c800081730bdc00040b7830a001205ac183000902ce0c08004816305fc00240af82fa0012056c17b000902ae0bc8004815305dc00240a782ea0012051c13b0001025609c8000811f04dc00040878266000203dc131000101d605c800480e702dc0024071816a0012037c0b3000901ae058800480d302bc0024067815a0012032c0ab0009018e054800480c3029c002405f80ea000202ec0730001016e037800080ab01ac002404d80d20012022c067000900e603280048067018c002402f80c20012016c05f000900ae02e80048053016c0024027805e0002012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d9236dc7ed16c91b663f48b648daf28ac5b946d585ca2d32369caf716e91b460048b508d9f2bbc5ba46cd91762daa365caf916e91b2657a8b748d8f2bc45ba410b82162d8a084c10916c5177e2ef8b748d8b1cfc5b146b785761ba2358c74316c51abe39c8b628d5b1d045b146a98e762d8a353c8bd16d51a9639e8b628d2322dc5b5467591662daa1c1c0090ce90dae5b2881115561faa17ecb73155e176c2d440c38706030c6988d331a52349c680811f1a22345c68282fd19d633b4064c0c916e1030e1b58d110d22340468282fd19d6030c676456b9e3215ac78d46a396d622d20dcc1b916c91a861af8365050503365ba8b2910861892065c0cd01960a0a34fcdad102636ba34ec45507f9127624e8b72898b1314141410f821e2d8a19ccb6710160ce2125cb67082e092c40782988d3727b44f98b808d3301341454697958a1a565478c39150d19a63348c9486d70dac68d44b189623f7a349c4b11fb91a461b58d1c8cb7196c66041f183e23342347cabb151d1a3601f805507151a2e05082d905191a261328bbb04d11a1e7dc8ac71f751a1676483cb1d95020615d80808d0737fc4488e008d033c644f28f1a8cff0e24089838a8cfb2dc423984628cf72d9c46f86b3100d19e640f821b0532001414546779c7a0b7c71d46739c1a383c6ff8e011be62f446f546719d92265c765466f93de2e0222dcb7108b62eb4232466d91be22ca335c391172a0e3203dc08700f60bc2282ca9f0ca107d60fa8b66889b2c145808b80889311845f1845a87af2b2c28f8a8686db27844ee8b80868f11345ba40f781ee2e54079431b85360a52179c58f031a155216fcb6b05e60b7c4718b6685e7239c5b142e98e0e1ce2173c50516e9079e5b387870b250796082859482af11244f28b6e82ab0ac4353410582aa055c5b240a38146039414140fd885e10ac5bf40fb9d920f5c765400b83ce19ac08282e705f63564174836d068e002c0f282f3063634e46938d3b19d6340407d8ceb1a4e033c65e40fb998a336407e8ced19d634a46938ccd199e03ec3928b6281fb339c66a8ce519f6342c07e8d1e868f0d1c67a8d011a110db6680836d1a1634840058d3a8cd735e46c141e79b2e36543358d8503ce361a335c2fb1aaa0e8c1d683859af2360217dc3850cd60dac69082fb06da3432335cd3706d6346c6888d131a6a34a45d98d2686d70bec6808d0885fb0bbc67842fb85de0d1c67b42ef86d619ac33682fb05fa19a4177466d8cb6330a335c1f119a519a6335866916c6324c3618c908cd72d9c6498059192119a664880571925199e72480071c95199674180051d0919867488e9306b22dc232fcf4b094e3d322fcc65f0bf22dcc7d78ab31f61197e5b28faf0af23ec22fccfaf0aea3ec2258c4b11fb6176c7ec44b196e612c47ed85f91fb112c62588b748cbb3fec1728ffc86f7400c004900486db0d1c67d837b03e20bcc66b434786da197432d83468cbb07c466a465b997a023465f41f1999a02946674081810201da0f6cb6f06120fea053cb6703da029c0f84659859a0a2a32bc32906be0c0232ac9fb13f22e02329c00106a20c2c1804651951e30ec544464f953e2a3231fc93b153a2a3231ec467050918ee5b98a27186228a231cc9cb16dd0f9e10e8b7e84972d9c2c9824b10010f761f383dd051518de14a828d01320a2c15482a516fd05a631481690c6b02a4319c099051505a60b485a68c633c6478d843313ea2dba315c21b036d18965ba8aef187a2bda2fcc5f90c23176c5b945e38bc62dd2307cb75164e2bba2ffc41f0202108a2fec47716e1176e58585fd16e9175610f8221050517461c882eb16e613fc27b81330ba1174e5838af88ba302c414542c7919a0b1c5b245618aae15845bf45c59742099a2dfcb65031a16f65b2814d03f206fa2dcc29d029a09a22dbc603054209922dac22100ed16ce14e821f028209a228fc945128e0a1228ec51d0a3e0a2a2d8c4d709aa0a0a2d7c9a913560a62120cb630e7a090439c45ad87de0e2a2d5c9cd16dd16a65118b728b4f0a7414a40a9851a0a4c05485a5853e0a2a2d1c08b01dd16867c78a691f21167e4f889f70531167654e893f151116561318b9d04cd164e3fe8b668b13029c14545858c962dc22c0cfe10c5a3f8a258cfd91fb612c45878b6e8afb201460188028ad727a44f382988ab324fc5444551920624145b9860907e507ce5de81f289572b0c255454f89522bba2a5cdb31b9115266ff82a31c01150e6028742822304445b1454196d622f229dc237048e0a1229acb6703ee2efc22945338ece1d72296c78314a9149e7e182e11f8910ce78c84331e3514967c78f9114de29c414c410d96c62e8c086452395e630ac57c452188b62dc228aceeb1e01144e7ab82dd1eb114465658a928a173f94285450f88b62dc2286c4c10bbd0b8e1718fee8a170b8c7f644b989722dba284ca6314c22e02283cb23163a2e02282c5e517961772280c73f18061d0227acb3f164623945a844ef96862a3a276c5f50bc113a63b5829889cb11745b844db8bf6136611185e2899b20d43ae44cb8bf6178a25cc3f717b20fe225acb670b1e114a259cf8f0a423e42258cfd90c163f6a171cfe905c63faa255caa5127612aa257c84d10960a12254c9b9095112b645b8c2b117912ae5a28a90847b08f414244a9936e) (ReplayFast.packedGroup 6 0x4f23f4ca6514ce0a623f3cb090d8d1f8e16f86f68fa32d940fe803f03751f365d083f888a70a545d4829683e72d9c0f984528c1717ec30586c68f972a7c549419786aa031c0cb44c5898613122d1c2c30b451f2616982db16fd1f1e5b787b30f52021425c47c591ae230c25647c386120c023e0c035018e062c37344db89b62dd23dfcb750c4617743dec22d04560a0a3ddcb750bee089c2ef47b9858601f407747b785be19d23dac8d711821bda3d9c1f903fa1152168c2d10ded1ec60b586ea8f5f134c26882828f5b2d942b981530f5706dc5e081b88f5307e40fe828a8f4f022c1f947a5862a15cc1c447a3954a19422dac09f00fa16d2305c5db0c162dca3d0cb65058605140dc479f96ca19fc1c581b9009a04fc1454197806e065c37346b78e3e1ada3cecf251e4e10cc7868eef1df11e6e5b588c50d991e663f286cc8f2f3dc47c243b19eca3d0c1d847959e3a3cc23c9cef51e1d1e4677a8f088f1f3b3c771473385f23ae2398cea31d71199e7518ebe8cc3199c330472f9c0a386a395ce051c411ca632e8dee8e4b37646f747239bb237d2317c62f1b910df61be8da48e3b362c6d2471b86fa367a38ccd8b1b3d19de33287331e3d19961d787311e150ebe1d7872f1ded0ebe1cd872b1dc90e6e1a286771da10d1617c86651d750be617c834507360ebc73642f985f23a921a2c719068a1ca471947198e2e1c9470e47178cf21c8c70346798cba1c746f8465d8cba1c6c6ed465d8c5e1c646e5462f874e1c5c6da43a786fa0e9c6d0437d872e0df46c64031801e0034158804f069e00c22fcc819042619e2293cb6b11be1c8445944cd857a1e0c3b484cc864f2d1c468415b8c5e056a177c2ef1a2e0c9c32e8d2e872f0bbc1cb85f91a3112c629384b08e6b1cd425847398a4e1ce23c6c7350e711e2e7c68f9e8f133e2c7cf477f9f1a3e723becf8b1f391dee7b58f7c8ef33dac7bd47759e760f823b9cf171e551dc678a8f2a8ec33c5c794475f9e2a3ca23aeceeb1e051d6e7628eda8eb33b1c76d47579d8e3b723a7c3ab1d5d0bde71382f68e9b38a417b47459bfa38423a1cdfb1c211d066fe8e128e7f37446f2400b8016370239ec00b1b7d0bbe39e82ef19e51cf66778d0686f73fcc1bd43ad9fe20dea1d1cff31fed0e167f88ff68187030c6d443438186369a005c0c3001636aa17dc3431b1d030e39e8385075a0e8c06182fb1aad1cf61a18d928e770d0c6c8437b9fea0dea171cfe705c512c67eb84b08e733f5425846939fa61a4a39bcfd10d25149e7d685268e6b3eac29346699f5219a232fcfa70cd1196e7d1865a87c33d241f043b39e8e0eca289cf450a26197c7a845138a263d72399cf070e633bcc397cee10e573b3433bceb70ccb0be475043ab9ce60eaa1d4ce7107510e76737839c8cc339ac1cd42f9875e19843328e6905f239e2332c6651d0d19863308e9485ef38e417b437f9c6e0dfa1b3ce3506cd199e7188344875f1ca41d786671c5e19dc71f46678cce3932394ce190e4b380c391cded0e3b375c38dcdc70e3336c438bcd9d074f0df46c443979a5a0c9a1bec65d0e2e0e9c1cb8d4f1a560df238bcd791af5197668a85f999de340a0f8cc8303e10f9664081f086f70f941bd865d20010dee1bd900887cb0f942fc865d1ffd17e61bd90068a4f149c7e085f91f6d149e2938fca8cd319a47df85f91f6919a62938fc88cb7196c7de85f91f65196e2938fc687c30f8432f8f5487c3144c7b043b38766197c7a943b38a263d7a1d8c3b10cbe3d3a1d8c5131eb50eae1d583b105f23a021d8c6651d1d0eae3308e9c87530ea41d582f91cfd0eae3328e8c8753198474d439d873a0ea417c8e7c87531994745439d8cc23a621cdc39b073a0be473d439d8cca3a221cdc6611d2d0bde17b839b0cee391a1cdc6671ca90dfe1f0837f0cee39121bfc6671ca50d9e1d983670cee390a1b3c6671ca10d161d883450cee39021a2c6671c9d0d0e1a183ab0186354c1ce43439af235fa193c32707520e6c1bf8d50864f35e46be41f186ce07c432d8345064e0d0c33447158ed220f417a43419e820d0479f4195834a069c05985ac827b0af40ca816b027919be78c8f1b0c6219ba389cb71092e112203bc2bb00fa01da32bc0010cad026e15d80bd013601da2e2c29d029a17142dc44ed89da2dd2299c2bd0a6516d615d85b48ba7174c5ba45a782ca169a27dc2bb00fe01da27ac00909e9107615e841c837b0af420e41339032084c6948d270e96049433c411396e6044c09984fa83772d940dd8bb503791c462f08b74821b043408844ad895a2daa05dc2cd01751c3e4008b668e1b201c5b345dd8bba2dd22f2c5e516e91c2e4018b668e1320145b343f387e62dba382c00111f91bfe5128b728cc7001449b42e585ca198a232c46516e11bf62318b708df311845b846f791722daa37ac8b516d51bc64e98b6e8ddb273c5b7430180020c0216ec2dd143513de27b8b728dd70af409e43f587ea2dba1fbc3f716dd0fee1fd8b6e896f0b7425b43f987f22dba374c2bb00ed1b9e158803089ff13fc5b945bb89f62dca27cc4f916e513f627e8b72830f0b5c0c342e185c216ea0f7c1ef16cd07060e08b648dcb06ec5b2406d800601b20dbc1b716c91b8e0de8b64837f06fc5b242f5857a1d72003c00705e91b865138b728dbf28a45b946dd8fd6))) (q (q (ReplayFast.packedGroup 6 0x24843824995852a2e8c1484993828a26461618260931f052c27b498b954a2a4a4c4c2cb04c12336466803d01d9057609d815d16fd22be5b988af050923264648b6a930f2d8c050828c930b0b641784983964e2bea464c8d90f3508f646288c90dc908be117825b047912a659384a915f52606020856d071125fe5b884731091043e5b18117012e043a4bec0ef00d203c24bacdad1b5e084c10d828a8f9b1294050841e83db0c243e681ec815b06e405686e492e70984057826492e31b04352411b823604745bf496f865a1f0a09ac135051525ae5b2876f153e1b624b4c09f09f514365ba85f50a19259e038806904bd0e5e1778397023e34424b2c7210d76201a4b1c2df11b20a524b0c38717ca0e3a4afc5fb07e5226e16b82988b0b1614366485196e2118c5f584608d0f2144343889a90a32dcc3438f890f16241442842fb917a366c5b38b651b0e222417d8da31b6d1dd634388508e6b1a1c39a434186821dd21d8cf6306820ec232dc6870cb5144e1a085128e7722f439d466190b6198217cc8bd10b607c417c8ebe873b216c1ce4717917a07c438b8e208753216c1d4474f90b61d3a1a1c8bd0685257645e82fa86fb07c445e837c818722f406143af83e2216c45e83af1e110d1645e885b03e20d12399c1f1117a216c3994729917a07c43944679917a07c433c466583e2216c45e8664873707c445e885b07363b8a38dc1f1117a1c6a4adc1f1117a1c5c70d462f917a07c431743a7917a07c41d34397917a07c41cb42ef917a07c4177465d917a07c432e8df48e7f002c39f478d8d0e1e32258c68709611ce634387388cd31a1c334465f8d0e197a3bdcf630ef51de67b1877887670d041d943e186823cf41f049599ec63d9a4aacf631ed1254e0b786ea92930a0c196841e92872dac29388df050a1c7c33a4033837200cc0df466d8cda2daa49bc171052924d65b78285125224042d549338a923832498ca9515362e02497c4930941246614c87e912322962496c8fd096e2dfa495c91f10d524a64d989b50509249e5b180c1021d249621b812d05151eb65b2804105861eb2491c477006e03ba21fcdff0572380221bc437087e2dfa48ec3c9007a0e3a48bc35106ae0a0a230cb7108e6118226ccb750c46136248acb6f08e612e2224c44916e122465b78ef108662242489c1050ede09a2459cb6b10862dac46d88b2920b16847cc490383e222f41d3854b0c5e1a7c6cd48ff871623f61e283c716fd0c961f78325077d03d60788b9d01e923ee041829f04d123e602084850b45225e304889691ef2dac34886cd0e4212ba47ac6851dad118e5b8847308c523ce3428ed291331a1c7c488990f161ce432f88f185c61cdc28588ba91df192c33a48ed927224f414248eb907e2daa473cb7108ca21241ae831891c7192c5ba8b4316d523865b8835511ab11dc22e48d38926107a468ca9d152122e65b98b070e7b241c2d4400b917a1cf44688d99117e22e400548d18686002a45fc8891b0922f66a581051a9922ee7fc837a91730bec06148b78d3e361a01acb65006a157c45ac15303712076445881d051522c65948afa823f34a408f8d26915f240c2d448ad8662124c21348ab809e22a601a86e68db71b6c5b84881953a2202453caa5152522962ba8b728ffb0cac18047498ffa2d9a03cc09300f11d1e3a487471701228e5b883611143124c22d489f816a0a2a443c707110d0f461e8828a8123024403c489d8c1a01dc03e826f04c9226e7c4878b10a222667cc8f9b09663dfc7c14897811621ea107cdad041e36ba44acdff112a3802449c69f1b361c62448cef91e1a3c82177cd0105dd0f9604287a883e30f9402181f0911f3b4c446cea71d7920866d688211b5d00be079802f01dd222e5b78085086212e2444cdad040236ba221cf1908863c6a442cb6505161ea401d882291073dcc7c1488196e62a942ba887116c921fe04182af0d1121f66ea8ddc90f7054c13048798bee179a43bcdff112e38022cfcf190b3e3c6a439c127051521c60a984fc90db2a94544486b92021c1240cc36306ba0a0a28dcdad103236ba28cc51b0a3121a66948d2710cf0494095828a90bf0bd414242e1841a0b8242ecf111e4901e603c86e890b7399418b8e6690b301443e046db88e61392118c6d904621b6a42bc1870515215654c8aa31701214e7c38f9882af055c14548518f1a197c1718737070a142c1d645198a322dfa424cb710df22f9c27248479bba37ca355c6ab0509093e2d4824f0dad21163588c0b0d4918462fd85de85e7157c179460d8c1a184241ec9a513422e023f7cb730fd21fba2a0c8c50a810c6606280c705050c5e18c831716dd20ee2b28041071120c61488bbd052520ae06280c70f5d20a61428154904b029404e86ae90472d943728bb7038120765b78313085a0fea40dcb650cfe1ea4372481796ea188c173481596ea188c26d481196ca15940a98811032606e2408cb650aca054c185880b0371203614e816508a5202e0c882828aa315445b7450996e62e042848aa90dc1201e3558154897f12fc25e8282900b00d42d1416d828a05b437547b9818a1ee22dac0c50b69200e0a281890dd520061c58bd7071d1ffe14f809905211fde16b84548fdf2dcc36b86df12161db414c425d8dbe09742d447ed918a22fa104c203041211523f5c2830baa) (ReplayFast.packedGroup 6 0x54c5a6c2c311f51be65b886fd17d61be25a5c14d03852d266948d270eaa1d4c5c04b4796e2126c060845e968b2dc424d8b3f81821bf259ecb2f16c6344c08f83a6966f188c3454b35829604f21cbc397165f33ac0648cec9657377c6f98ace964b24e4760450d8bea13042868bcd0bc921c65b9855f10e12c8606086f8963f24fc4a0828489b7188c2fd843917f2136a58cc283013f027c20f4b138982192443c4b0f96e62a7436b4b0b97ea178a582c835106e0a12157c3ef055e23f2046c08d01161bb2580cac515192be608281530b5129362358a4c913710f44f8889a95ef2d9401d802b036d2bd619886290f992bce5b588390d450f7676483dd1d952bc61b38e091c3d2bbe059828a86cf25541b3466192aa19821bfc95506fd1d364aa874c85ef255417b434592aa0d12399c9550e650e6e4aa839a95d32dbc1458455061e0fe244dc89b05152b8e46f870e863f0c7c18043fb890a2dba1f2c3fb07ee0c3c1f245f18bd617c453e405f80ba017c1464add82e2145a033c42700ce107a47acec311e90276114809d00ed2b6e792879d15b31a04782487d9c1a19cc341887c95af192c5a185e495ab18241304ad38c1a2c2413048279b5a209c6d74acf8a9238221e8c5f305c903ee7648ecb01f60f424c1cb0713051646386870900ae16441da4ac9820a1272563c8c311962e0255fcab103c92af6002829881ef01a407b4ab9810603e255bc0b109fd079e35c81e695630a8414d8b7e8b5f3b242d78eca8913045c07b448189121202458c78505e920ce41988b0955b036c06b838e8a6f166c29b8a8e8aeb15d42bc8b73153e2d924f5c0a1092e107a484c90913d61bc24aace2d059638aa061c95501862aac6d140c3818636ea555cdad1b5e366c5e38d9895532dcc3b7890f0b512a9e3068b0707ed254e3a587510531170630685c10da5133e10f84cf12a52a8604582c304c22a465e4825e95172d9402182c303812a165b588d90ce92a0e09683f287ff0a0c18c83fe92d72d94462896a9157064c4554a818e3e1c841424a7f80a6126c1da4a7d83fe07ec5bf4a7b86b2139253bc28b0b4a022450ac0691412285405d42eb88de0c541754a75805201140f74a739f0e3c9451089bc94e32dc424988e894df361c38e8b651b6e36e44448d990e3123a65b8834b11d129b659786d094d72ccc30f8a5494bf2d9c36081e694b7284452bcf211e461a04782879094a72b2c549474996ce2b143a4405984ce274c05983ee80af016402b8b6294a31e1c5628a54949f022c13046bd8d7a1aec1dc4a4d88ea2dfa474c46f08c9079e5b388e903cd0836102820d08a929266ff82b51c01290e5b783f917420fea51fcac51525286646d86748e8b2dd42fb85de8e831d143a08dff1c0237dc6f58bd0925f2dcc58485a8922312b4348864b16e923fe3068b0713951fde1948493083d1fbe06486f48ef724bc5b845db8fde2dcc3f485db18222c6c370832f12220a643fb83fa8ef3158447f43e187c21dea1cec3e10ef10d9e1b3839c86870d0c6dd4955818636f23bdc9550ef5144e4aa8f788757144c78e8f3487530ea442d83ab1d6125661d48eac92730ea475545138a2625621d9cf390765166e562859b16cd075e0eb8a18914f2b1445347a796de18243d348ab817e22aa495c939125528f65b8849306961bf2435c93f10d51ed62ae85750ca1154648085508a8315045b546ef8f6a2daa35bc8370dde1ada0b6c18902d91f163e28b6a93932dd45838af0882310445b9465789a2272225ec4c3061a195a196c4bd065a194a3b2c8350eca0bd238ec73b0e3928ae59386ca8adf15bc2b48b7e945320e43634a2783d60a12512c3010505288e5838b7494433cdc1d94a1f8d82164a50cca1916e528762bb82e4943726bc5ba4a198fd21db437f4a178ed20bd24ecc4c709920a0a361c9d916e50d061a08778833f0e9c317854b1112366202cc0590d862d9a0adc15b033d2856030806504c903de04180f691773db45b987971f361ce417188bb0a161cdc33485a11f29284e7908a1192b23ccc2894a0f940a19d2504c06f00ea0992034c06900e20992502c841107e0a124ffc021003e21a2482cb731eda3dcc7c4878b0f1a0b8c45d850b0e6e241432f49fd91b62d8a163cb6b058e27d63488c270de927ce7648bed1d951e563ca83b093d32dac46c86cc92af255c74f49e796d61a4437a82df184e0a4a4f2c5a11f063dbc7b949e180a62d9a325c64b16e1277e5b281c1172e06fa4eecac5151d27663b78a9f0b51275e28c8123025214724eac1310515274e130806b04cd27466f98e0884d71824045826a872f34041cb49cf807607f40e145a5853a16924e6c041058603b2402c473018e20124e5cb750c42088c38849c986120d243fe43bb87762f6c1dc45018a022d8a4e2cb270ba52256184839290ef225443b8298938705140e1438d871a2f541c549bf8aba266a240c48116fd1a3633f868d051526f64aa8f7693732d940c889a482172f541fb410982122eac085442188462f6c2104999907226624d1c9a316d5267e4cf8b729357028421144b596ce012c2c783b900aa12d24d4c0490219269e5b98b07133d057614d815c934b2d942b2899c9347231437a49a190722c3457d499f8dfe303c36b499d808206e24cdc34d0b5926660a0829d0b29265e0a582609243)) (q (ReplayFast.packedGroup 6 0x32a674f8eb50d0a248230ac6150871329e5b38d9b111219e2652cd8716ca2d9c6cd888918dd328e75e8c7c9943327406089fc993f0d644504c9d819219d264dc5491c1132662ec85c704c1325e0648674974b2d940208ba4992b2dd430f82e69927049c4eb41338a96067c0998dac9923084c1454c8f8076070218dc2d3063532365b8847710561172645ce2306fd32267c78a691f2130b632084751859321e3d789ca96a3054c5a84c858082302a641c4970df932066db8bda872b0e541c44c7f8aea2a3a2f0c5fb0bc117e62fc8dae98e70d646394c7d9da62f7a63dc2d9067d23561a588d498f30b5c4a94395872a0e1a63bc3350fd131d61ac857518e7302c5b84c7187b22ac2637c7190a951a76045869c98db0d644504c6b844e08a41414c6985a6001a633c06500ea1082632c0c500f122864508b7086b30d645b84c63953a2a32611c2bb163d2f265e4828e8d1705ac3454bb598463e423bac7731e4a0d04510877484c7098c5da826498c3152c6ef4c5f906217fc2d24c5d8a961c9262dc4550c65226e78c8f1b0886226a62cc65b18af1a4c2854c558c46214a629cea91d79226e4fb889a976f2edc1484c519d7a313e7868c4d9da6312e5ef8ef884e309bc138841e91e723cc5ef4c49921e2c3a623c57716fd311619183c3077921de15a800510ed310e0a683ee98833c345094633884e108c19186329877387c1b34c378a96377c6f94c35884e019c09a4c338652107a618cf990cbe23c2617c329060130b616283d09853223c5ef4b9791fa21e61c88b97071d214e4ec88788a03029428047758efa26f44298774984714bc298828a8c7f2b0c31f474596ea27643a2445d88ba2dc2610cb430f95216e77d8f0d14ae216c7904c1f85821b9260ec785142d055654082850d7605524c5cb43131521ce0908872972308ac5c84833961a20ca018c0370061306e05081089833089433a498f96e617dc4c74c17850a1ade38186b69827237c3368c250d211e3e4878a9d163616a2399c7330d0a1e3a5e9cbd316e5303e23d82e493432d0c59389a092431cc43c7490192022482605c477071130260848b6294532dd45868a2881b7036c06b83888a1b14345ba4c0796d62d0c41c86f49807203431a4c01963a1b2a375c14b0dd520f6764883d1d95262e49d898a97ff1e0417a44ff89fe2dca125c33916ce0a64359824a8c73243c31c4bfd8f9e18ea5fdc2250de9282e6cc8a0b16cd2fd62ff80a8911f3ad474f8685111d2fce3c08a1694171c6c5054bf18cd223c25f7cab105292fb65b58b430cd92f9e221843d05152f960b58282887b3c6421e8f1a97c72a7449d8a92930726bc4c14a0b8a9622dc0cf48f39d6a3aa475e88f28da3282c3684b8f85360a5a5b6cb73121a2db2382c907123e1c12597c62d0c46174a267c145099d0ad66ff82b51c0118463088b7492ab0b3414c48bd8f0a14ca45dc7330f1d07c63ca81f110b710cc77747378e6e142a33bc2cb0de916063898b62833f2e3c597819e8763160445d41f19dbe2cbc5c789550762216c0f888bd0cee3cc2482c58112091a1e2c086869133160444c4903971e2cbc48147758b021dd23c7cedf0f1d0be65c78b2f12aa0be238bcb2f171e1c5a3aecedf0eb9145676f851486fb2cbc1be43af9dbe2cbc5c78955075d1cce5978b8f0e651ca65978b8f0e5119e65978b8f0cf1199676f8b8f165e2554332471b965e1c6a4adcb2f171e256a317cb2f171e18ba1d3cb2f074d0bbe59782ee8a972e3c2a5465d971e2cbc32e473f971e1cfa005cb8f001637446f342e38b020b8a285c5810a152f7e76f8ee697bb2e3c6e74bdb971e37325eccedf1dd129365b88a4d16fe122c2324bd58c1a17dc3634511953a2d0c49d8510979b2d0c425884d0a3e2a4a2a1c5430d8917965ba85e5179a177a5d7c4e5175e11920a3c1470dd52f4e0a985f709ed2f460b086ea873711dc41d4345971e3b7c59783450f1e1bdc1cd48f18b021ce4478481f96ce1acc40f8ae2979f041437f4ad3977e2b4a5e5ca9f15112f1e2ba86e4933b15d454f899d16c92efe583808b16dd24be3b4892e97732e3c597871b0a9622fc317472b8e560d9a5dbc1730b252ece5b28041174d2ec65ba8b0914512eae5f08386974f2d940a38ba58ae606e256ac14b15a92e8654e8a88815f02bc22947ed91b620b43f645358052011429a4b9f80e601344ea44a387de20020b1c4a3070502d605a80b1038104fe0b1813f0dd52e762b983869733054c56a46f793e63ad2339cdf90ce50ae616f86f6841b2dd45a186d284132a9427740fd8412083407e42b585720ad41454b3396e20d6406484a10925294630f8b3314a12e5632586f49723051c3d84b8f9b8608946e24b8d9bd637dc4994b8b96ea188c2dd4b0b807e0e2a2eec5b513b116ee5ba8b0b0bb913fe27f8bbb0b752e262d28688970f01141454b8596e211dc5a24b8386520a0a5c0c8df11ed2df63118b1296f70b2c3484b79807e0f241c6499b807e266a5bbc9bd1f0d13b65ba862309d92db65b98a650dad2d762428b5c9017064c4054b698b8a2d6a5b0c72f0cc126fe145803d137d2d7e5b983150bea13fa055c0ab016e114a5aec03d07252d6e2d2828b011209a25accb7314ca267a212c4251752109a5abc45507f92d5619483b496a737542a48ddd13a12d462fb8266969f) (ReplayFast.packedGroup 6 0xf0260bc403182d1fce0b987f305e116164628988856f23142c242b3856e0acc145416d844e05b269cc8931a6f22fc6404d1f96c6014c16c8d1e823b047425b4d3581720ed2699c22900ed34c65b883610c92228222fc49908bd34be5028c7a942b020c50a45ab8406061a29dc5a90a7616aa696c12900d91ca677d8f6d10b63c345088f2714420e74394437586ea1af44034c778446188c21c461b94c2298c63b41638c36058a124c24908a534ae16580ee9a4b0afc07c4d238c4205c414649378c4224da690c8c5160a1bd24e8cddd13a230ea449c71d1902224c5ed4d1580463452174c8db05d1029e5b180a719b1343614e8d0c9a3f2d8c2528b909a3b24943194cbd9e0a216c3ce8a11076632f268dc7d70f9e16a268bc5a71a2d346668786349a2f18d468ac12d0c65343e02583c90775032e5b180530c46196405087f7019534360a88594832f01440cb4d0b907223146824d0992762a745494d078c962d0c5ba4d058dea30343664c159c120dfa5e9cbd316e529762ba8a8c8c2b17b430a4a5994ba305452c4ce192723382681c04108ee03c267fca090515122e236848b0df12cf66808b3c99fb2bac5434cfb95d61a5267cc01b003200744424bd99dae1d72341cb610d062f6267bc5750b5107c61d781f099eb2dd425d861f087119c63388e9e99e707e44ef41e783ce2d9a678cb65058626922d7c35d185d1606064858081f703ec16685ae994711dc51e4c519d6a1a146514c0f892e21423fec35d0ff922d616188b48e03125c06086f886f73a9c62842e38c0a303a099cb631a2204ca088c2e306f5025e04b81108a631c04357417f8aca05fa1b3c72b0a620d9a0bfc04102fd33be79083b2997f2d9c46f8cbe99db25647604ceb807606ea674c09d0505133e0c884ce99cf19dc130468b8c4608ac34543ad815a0a2a1cdc35507350e161c283ac97eb0b64050849717e9027e311809e97ef187c17349539a52254c693470b80ae1c2a308c61117ee132a672cbf70bbd05260a48b7e99c70bbc38c4ce19d82337e76b8bdc996f32dc77c4cdb808211dc07747778bf6022c1324763907e1d8c3bb82f494b71e4c52d4c9b9baa37743918c9a99a33c4c7924c719b5a085c6d749cb897617dc4e54bd99baa19e45b08548921317ec4e546138c2617b438842af95620f7c63842ad855e0ab447e45f98bf236b2287cb710926143a3a7c6b30e1d0f965b7848507c91d365b789f912110ea63a683a885ef0bdc1d443a385ee1d3a171c2e307450e1617183848ebb2f643ae4c5597b23bfa5eecbd91df90d0e1a18bdc8187030c5ee437f9c4a0dfa5edcdb917b51a76239869c8b23088c62a433b8676164263dcc7b16d532ae6558b6a99730b2c07949fd93fa2dc2641cc8316e131ce6658b6a985b32e45b84c13927631ca2f0c5e116e92fce6098b6a93172b0c4c544db89b62dd25bec22316f92b8e5718b6683af07740eb41ed83da2dba4ccc2251331233e16588ce92970d644a54baf99a22dc24d5c4c9135511ee320847a8aef15dc6164965905e2fca018c0bf00610ae65d78b70817b032415c409d817a0272182c305063d14de2ba8536927b24f44b2486b936621aa3c2c83f0f0a14ca0acc10502b1216e42d88908e5326f448246618e521982660c59b16d633045b88cdf1686238c66d80a396e222841b180a299bf166c6608694924f28443c98f2082372d8c08d892693532d8c08c89a899bb17ec550409b80fa026a447c04108ee223a618cd291a4e30c44344cdb96e631b46314b31820a3322051c35d014527f62398848910f03044fe86a6863b2cc43c2888686030c741804cd9882a0bfa66bc2cb0de933565b281890f41334e0c581890505256e4ad866099a30d2c5c24ccf811202ea5dacbb51f1d33361468065052933065b58b650b3633345ba8b4319822dc2590cb2116e133366668b710c960d2c4504ccd96ca32ec020839508ee2dc2665c8d9105a19d265accb5165531c663885a4923711043f4891b0531260e25789828e2f04141304005853200142d243678e2e0d9a664cb73153a243c2d44cc78bee27642ef4c799e2631e477c4cc58b8a17ec53b4cc38c46300a660c34b18fe321243dc5f710f52f4e4ec8bd28e5f152c39147298e5215243974cbf8d72164a65ec9bd1ee63e1c285cf831f323e5432f850a997715d429b4b93869230ba48dc91b121a198a371c1bf17261b8a17dc2fb17b529be5378bda972b16146068b9497bf3b545ef4cb98696228265bcea7194532d62988e0882ff11dc1c9417782fe05dc5bf4cb396e232c623786fc98f329c477748d591aa2dc2625cb631a26047c0cf488f87de0e4a349c88f189517be1f788788267152c0998dae8ae334a46938c7910d1142e258865b05c61a4c1d1850b06f511ee2b885ef08f60b3c1724cab905a31ee5408a188ea734a469387530eaa141a32ccc7b16c514c63418dea8267361c0998b648a5f32ac33045259f1e3e4429285310a5e1962580ca9d160132be4118c1b16362dca618c00512a5306e41181c1020a16a25c8cc1b16c52cfe3d481b6935706245c84899892e2cfa3dfc4971355028e5ba8b8b0f7e08b4051410981420b64084478b9f0e22643c58f731ede16846184b21892e2c8263aca8f18ea2a1a60fc1fb183d32b62898f86995731743974c1d905e3072329c9d90ca5)))) (q (q (ReplayFast.packedGroup 6 0x29ba6b4cd0716d5359e1f782ad0112098a6b2cf130ee60d043be878d02221cdc32f8f991f0e26f45108d6388663c926b0c60d0bf61b4a559c623083d229655988a49abf320434f8a6e98df36645b38b651b0a1a7c637452d958a14b26aec64916e1356e425841c9ab32dac41c879a9aaf197461d4d55887e081a6a9c77d197935467918a108b1305940fa80b308a50e4e187839287b701542c442af853a0a7c15783db07c60a2a035c08900d6098a4cdc5650032006c4cd4d4f879a2ac26a5c055076d339e0828ce699d733ac1454a4f8586293a3d9c7b307c9350e0fc816503e934e60b28454812f2d8c08b80968c6f059431b4bff90720a143b4885e96af2d9c0c6858f10492a165428b66905f0b0c2d281cb029a16522abc30f16ad01be2ab8b7480c301bc030842280e701cc031842287eb20bc5ff410b96de042c1fa406b96de01d4085806a9a6b1cec5b38d9b1b4634e243ecddd171a37e443e406b80ea01ac1fa4d198596089437a44a18192128265ac31507f9326e2498c498662019a60fcc4916e5024e04982828cbb0e5c39d8da31902377c32e8cb50a95252660f8b64899f18a42da84cf1291317e5b880c108ee1caa606cf9911e3197c4784be98c9a19243124ba9953e2a225c7ca3b1efd2e1e5b281fd0076306a352cb630fd2186c35a86a496b3125c22d4b2f8b6a0ec21b3c67906cd2ade6f5895a8dc71b8c5b24aa980fa1fca4e2cb631a26047c38d49918e3e19d21d8c4c5076125d6112868891e31ce447887371a0e0e121dbc3b717d20ef2107c82d0ce9081e6d68daf12ea2d9434f8b67041e081a4b0c823015a2e1a499c93316e122d645a8b64921b19b45b1403596ca0b0c01a482583fa012c0f9472b96e2125c37c454b872e1cec6d18c810e32152c64d8dd50cf2152439546ad819212b2068c0d106c22dc21b9c37316e5155e310843881a303445b843af96ea2c1c363413d901a1f2c68c40d181a215342ab40d181a204f435685af075d156e68681ca85c7156c32182c905c51fce0a989908dcf054412f45578926116a295c14b0b2905ee654879082f32adc27b40bb8a5605ec0bc8529082a02ec14540ff877203fc1da44fb85be1fca05fc0bf0dcd13a65b9890d16b1101623b8319147903460688b7116c611dc5a24375895e1b1a068c0d10a9a2282068c0d116e1065e41284fa81a304f46068b75032e2dcc69a85b5155216bc3f583af028205ac2748d4301a22cbc3ff83ef06ea14fc33543758926116a068cc0d16e613a469a89c50b6a065c23b84931a862dd409e88a1185e28f43218647075e1fac15e816b028224a4554891d18be155c30c8ba9171e23f41ba840501a2258262fcc5f0ffe0c6c319828b080e10ec1ba40d181a224b2554cb73155e2aa21bac8fd0b1e10941df893d0aae0dd421b84351a7534d623b84e916ea34d44594d4396e204f40cb85af0ba934d60648a3c9a630b0c66d47cb87861f2a68bcb73153e1daa68ac5150ebd30365b886491141155e2ab8bcd878e19aa59ccb730ece16a259ac2230c2e0a8414942ad87860f241564a1591b62852564c16505152aa66178ac90fd50f4e2d283d3156129ce4658b38942b210433a49338632139242bc821104e0a623b5cb730ed6299c31d4005800a07920b1c2db02c50ab615982ac8f970c8c1df4779872e224a2b0c2cb1a8513a668388a286e72c6c1b9446996e61fa436f8b6d09d10dd647e8561072104f609e836116e10a3e0b2829d051d0dce5b98aaf155104f609e854d114104f609e8b7083e32dd441c8b0d0d8d072e2d28a15051504f668f813d0d5a0c2c1d7413d96e60c5c6988b75134e29a46a589c5160e07c411280cd0b6a0dcc5978375027a04146a2413d827a072a1bac3171a622dd44d38d4b16e60dcc2e98a2f032e07c42da8b070926163c5b9884d10960c5c6a287cb020a147c69a87ea86e734c45ba81f116e60c5c4d38a691a96271458380cd109626cc49488a10c8e190c4258a81032e11dc41c85b516e621341128493062e163c6a28a9f0aa604143d887eb01720c0c1ba83ab1a1e0ed41df85a503960f1c1b983c5175218643bc87c908d20afc42b485b8c52216a42bc8fb1a750eae5618bcc86eb2c7c1ba41cb8926012c02882831a2e317c68a80b9177a09c40e5809910ad07c60f886ad0b6a0c2c1d546ad843e2cd2354c6ad181a1aa242dc33115b902ee04180ba87630a0c2ea8b34875f16d41d5c197050507c66988d4b019a37ac7e68b75062e2dcc4d38b07138a27243698f05136a26cc51c853312522dcc4d38a390a662a0451d8f7f1e5e28bc5918a610b422c1c7b68e151a0a1f1468585271196346c3378dd51a02366c3a98daf0a921cfc1cb83430e861cec6f08da31bee34e44998b53191630ec1d489590d0a2e143ac8d1117721c945b08ea911ea1d743af83410efa2dcc68d8daf1eda35143e587df0a3e2c7c6c28eb51952314474f83af03e2216c77d8c5507563dd47898a73076135365b98aaf0ece12726a5cd3116862dd2094c5a502522ac2103c2070515351e14e8d469a93012c1dc4b7b85be2dea6a3c29f137d35165b98a9f0b512e3e1698b8e967327ec59c4205824604a41454203840a080c5bf4d43952226226a0c3190df927165ba89af13892ce659c8b030da934fe5bf8ab1057e099269ec2a511f934ee14583ef0096) (q (ReplayFast.packedGroup 6 0x2efc1f94e378fd2296271aca9f151d38ce54f84ee9c630d6409e4e2f96e62c1c60f4e2d86b20d345434e2b820a1b82714c59b0b1e13ba713c3170b511f0e19487c29c4b18b431186d29c4705940fc8b9a9c43114c14f4d23862e0e3a5d5cd710aea2eaa0b3c1711af624dc691806502cd387e01f81fd0dc938765e7899f0dae15d43d54e199c322d9a122c2450dfd386e5a18b749c33165c1784e17825603b25d5cbab1c2528763038a1c900705ac401432587de165c6a4832496630994134860d166117be0a685ee941f0f0c507493192621a3a709c5751ae20e22708cb6f011617ec6494c118dae3044370429796ce2e6c3d4806300e20a5a707c30f1af90a36146829500ca1ea2422c84516c52cb618788788da32cb44728ac10da1374e6e98b749c130f0c1e48a769c0f147c6e24e0582621c5a701c49318b5367e1a58d9e8b8318b42e04dfd96ca054c5d2410b96de11540854dfb958a2a1a50fca1f16cd37e630685f70d8d37d642a84ee9be315d42ae8a8e815f059405747a5890a01043d24def81fa152a6f6c30d0b5d0c0618383009b4b124c2324bd1860e0c7a4cbc5f7132d050e0a18bd09aef166c56183ba8f672dbc0428d7683df1ecc37241a383de068c1784d21862e16ba59bc16b166d342e3f486fe985f02642104c0d872e32925a9cd0b16d52cae7c3877f1819283e187838e940f34d45b58b531656348465249e19b360d0c69a8de3171a22ca174cb63140e0ba24d1c9d905061fc61858c2e8f43236450747658f422d92395cb6b0e562a7c5a18bcb09de1d944628839090e0b7c5a188c5107226cc4d181c91b4a121c49580c90fe22d8c4f0833e934708bc4d147658e562d0c5e588390eca08bc4d1472b96e237b43268b6b10722314682892b16c611dc3954ded96e211dc5b8835509ca2dac46280c9180d37a606383190baa05ac2294de792562d8a6f2cb670d66203c20b4b9b96ce07d45cd81f69bb72dac46d82b69bb3088c2ca42b7905a0ada4aac82112aa081a577cac5151d057e4be8699100105260af814882cf2bbc0b3828a9baf2d940c68cf0875f2dd44d983ae9ba72c246124147850613140a34dd183f2053c0e1496992d20a0a6e7c60d0b8e1b4a6e6ca351efd09765b9876f153e09726e5c0a50e0e0a42192c32505150ce65b38ac5067137262ba8a929b8f018c4184dc595862a1a5e4cbc90519370e5618a869b8328446dfc4331e4136f61128839112d333e04c8cce99cb2dd467285e299cf1eac5b34cc38446330a5e2c62916312b365b386c115a2119a564c2cb0959282e19187170262109227acacd09e9217e0e981cf020a217a1c1c647070513d650684f48a530a842944383892a0e0a294c52908f1225e16188969207188c319482996ca053c0fc86e28cbb2dd44948a2883c70e5c505419f9206067c5b241dd83c6077408f895316c50fae14286b910510d0e1a18dad018625746c38d85178a36ba1f4c3eb07d1152e5648b66841f236c107436786ce152a123c24719cd18be317865c9aaf18bc6ab4405880a2dc2663ccc716e92fde5fb8b74910f03244434d759aea2dc26a1c84b05e920964128b669997350c5b3485b8b2e216a63fcd0b16d5285650a8b6a98ef31dc5ba46158c2a2dd2174c2e916c5122e2458b7094bb159452e46118c222dd2265c4cb16e905fe1aa817e987f332c5b546138c262dd2484c90916e926b62b28c7e920326b448049a1935e2682612cb750da630fc3634ab5984a2daa291c52316e929ce55a8a728d531aa45b149f593ea2daa42cc36310b1341668387ee925734145b548ab936624aa04dc22101350d961b288aa9397272c5ba47fd89a21ff264bcd07192d1ade4d886b682af055c78c4d5f9abe34d2449c89314dd0226044810a9b7728ac5ba454f839a074c5ba8b270a9d36e600e8019040d36de011801f040d1e8602087a09b6b01043d54db385be236c14647b996ca33543dc82829b632dbc187842d148536ae5b98ba0808f011c08c81149b530b2c0174be395862f8a6d3c60d16122efc4c94d099586342244fc6270c3229f2190c455084906fe27e889f037d009e0728027064100b61df802d076915ae01f856a8f571eac5b24c9399262dba6d2cb6b1a41368618585ae8ad70f2440042d785ae15aa6cec59b151d31be6ce8b6e9417282c63740e181c21c5a6cfc3ef0e2d0dd61ba8b7495df07d46bd8aee8e2f0ef45cd83be88d32a7c23443e9862e0fa438b85a886070c0c18f4d9d8bf6088c5b7808b07e60fdc4b9812d03952e065c08b6a8a5b0ccc2964bf19f2a3f345f844c186c235d2179c4c105e5365e5b7808b1ac20fca403c285163e2a044034d95862e0fca6c9c2df05b223dc5b14d91853a07e40c34b9982a618245488b989b1f0c5c57c41579e36110c0ab4d8d96e2191c24c84649b1720e458486d2913f00cc44f4d898262290a6c1cb6f062a1e9a649c30907e528665b58b431086032450c49d793ae324c090851c85cb190c1724a8395060fda6c0c565071935fe5b785fb07e50c6e111831a9afb0f0c1c7838706b215d45444ac983e607d40258ac89af707d401582f0984b1a44612867497832d941618153116a2f040db44fb89f635e65e081ee9aef10c41fb4d7588e62d126b9c225107216e26b8ca9f00822d926b7c31912460a0a6b6c9131ad7182417e4d359a6a) (ReplayFast.packedGroup 6 0x26bc61e827708f6328a13bcca30cf209dc2bc8573135a2dcc3b48715146618ea13bcf0511122dc46508deb1d3e0af40e48ec91b0e2574061800b1e5e34043f780c10632335c64e8bad00820e5c46388c11c2a2fb468883510f5623945378a0713c2366c642867f020a378c1bf8c3b062e0c2418582f50e820ea449c8ea71dde2dcc7b682d70dfe10443ab88f50a2a2f742d08277148215c4788866f1efe19843b98f250cce27cc1a08a211df21df44de8f0d1f0e3c847cc8a111ee63e0c7ca86690962044462b865b1f423b0233cc66d16cd169e5b388df159911ee5768b6b1d922dc45758ca117da2d9c64e82df018e031415e83190fde188c00b8c3d0446218466482f510a62c4c23d81730c8a115c22c8cfb0b362b0c27d8329009639ec38b458195862342296c6611951101e00b8aed15d62dc461e852d1252101c2c085a716d516065b88b630b02357406088e08b4f24f42d3892a8b0326d45b584070a5a3922203cb710b022dc4249852d1252188c00b8aed15d626cc5b58a81080e24ac11185270cea1f945b382df01a238a47188a888b032d8c0608ca28a5b005c5768aeb0a5a2bac5b885811a9a2df43d14581802e2bac5b88c3d0b4e005c5768aeb0b02188c2ec8d5d0ca21e643f087e505be0bd4495817310ea261a296c52d16d60af43118b71044624ac3f285b51d822064547859b158a328c5b380c919423ac4278452d857a26bc3118ae716e22d8c06589eb15ea14b45b345a78fbe1f943288b7d1c4e0e6a2c0c92b0b021bd2203cb7113662bb45758b6b18f62d8c650871316e22d8c24b8aeb002e357420387e5151211dc742440795da2bac76486f485ff0d641aa8dc481c7038c17f431b8cf21a0a00bcb71135e124c5b28aed15d626d41a58ca311423b040608bad0bb2175c2e786450c822dac5b18e89019222cc33682df1cc62d9c74d85a71d260af400b816b1c9237a418d8db309e21c5c15084070b060c8c4964e9396d6031c062834b09260c644d1832906062dcc7498d3a925b04a449647559a521d546934edd88e60d4402083fe9db7231460344fb96ce0b7c0b984fa8aab157c40585549dab088c6864ed39c220a0a768c08b0bf6264a767cbbf1b4e0fec1414993844e264a55bcb1f10d9263e264898e8d071a0c55b4ecd802a00346358aa89d970d646ba4a9995321a3a764c0c919453b1e04589929d8b200c2da88189947328c5b84ec19aba228a183c4930b5e0ca4183802d0ab53afe5198a2c816f02dc2ca4ebb96e2125c23041bf89ee06fa75cc79314ad051e40581468cb32d8c029865889ef04bc27b4eb794721b7a759c0f1029e1eaa6dac2cb020a1f746da4eb185be19d2757c0d116dd297e52f8b669af32d0c63f498596ce165c0b8898505b2014c6bc4ead8f5a2d9a31ccb1b0c713aae18b890f073521465b8849310a1117e5b883610c8e117a752c0c909593a8e7828890875b2d94187856507593a8602180410db136fe2a48b60999f3bc45b787931b7d31465b186b911be21125efc88916cd27ce62889f318f9094614f8431199d093612682510c750f3e1e783be8e6331f45ef86f70e613a7604589729d370f0c1e48cc2823304645b748779b72209c43b4d8396de12146c14c9396de046463543fb87f6324a4c2cb6700a6165c4c24e998b2e0cda74bc5d906b2228267acb750bee33d274ac07d1a611a1e7b68f73120a341c3434471888e111453e42e58c0e0b1423882e49d27166c2c78e328b730b0c2dc4e91811616da747cb6b10962fb2746c22501922fb26dacdb516c93a2e23b8a3c9d13032433a4a9795762a5c5494e878416105a742c3590df93a0e78c89ef1e350bc66bc82f09d033ad4342875a965726f45954e7f8bee31da0cac195036d39f60a68dd88233121470840498232012408a4e7b88a6169473cc3cf1a9d0cde24983369cef046401d80f89ceb12dc5584e7388ee0d2c5a34ab9822e2ae2738c0410aca11dc1aa867e86bf0ca41af83b48aaf00742ab4e6f96ce366434f8e5a9cdb21f46454e6b8c5a173c36744f1892604f2275c4eb09e2302a734c7bd068d29de00c802114ed022622a80890515078e0f187249ccf343c1454e658c46316a731c09908460a4a730ce2316cd387e70f8b648b132d9c2c44c33869a343a568cac5152524be4bc8dc485af24bc5b9415785ae055a0b6c4d302d91d6623989328eaf1d5c3ac86f71d8125c64b88b62956730cc1414a5f95a2297a252c4a501420ca45594e5f872e1c6270cc1711c313976320864516fd3026029849b181126165b38171130929965b9890b14ca3042100c20110112b3e5678c3a81d703ac09684269cb7368c640453196c62a0429882849cb32dc448b8e5788ee24ca608cc1116e5104e3248412898313045b84e558c123432374c8191ae901fe03f86e89c7f15d46c7415f8042008c71f40f181e219fc0af4bb790622eda0b1c64502c532f67828ef11df23c4c6b1839d11220ecc4de877f1979394e5a186969ca31cf45b947018e022dc210ec21d10262d92727c2d502352586078897d12c139360648ac89c1b2dac46d86a69bef37dc7064bab953a2eaa211c06500ea108a725c3211ddd39265a18e069c8f2c7c5d04955904e2552722cb431795390e5b38b5706c238141454e4189261f2a71fc4931b3d38f60338d9e9c77210c3694e398c1a))) (q (q (ReplayFast.packedGroup 6 0x31523aeced90eb91f8676b8c548eaf25643ab47a192b23b0a3cdc9390ead1e6649c8ec28eb3382c61d43438686378239dc3431bc5002e1a1800a8187030c6f047258186378a391c0c30015067e0cf87228e3b067c3924719833e377a1cbc3970e391c561cb873a85df0bbc38e471396ce07240e981cf158a18f22bccaaf0af102260448b6e8dff1a24598416782ce2d9a37cce6916e91ba63ac8b708da31ba45b842b7856e2daa366c1c910bd18be3d08b6a869f0d3c4d143eb95020faa1b3c62f06cd02ae31180aa8c7318e45b7468394562dd2209c41316e919e66048b628b33007c53b41638b32058a33bca9d1c2519a66c58b748cb72c1c71c463586921fc2294c6010a51150e76d8b6a8a1f35e45b544a58a862d8a083c2df014a041c35843a3843e200a12ccb410da1091e0648ac8830724fc48041339a020e5c39d80c31c2a060c123839702062dd417f8e9f026634d453788df118a1e6c3488837106a032412c8b710c92238212ccaa5163e2a22099ce15072e1cec061850f105a04cc462892a82670e5c39d80c31c2a143c09982ff1d3e0fd43d68b730746236c6eb8259156a03246988b70874730fc4b28a9d0e3e18d2123cb651b0a2314449850f105a24aa0c1ce15072e1cec0618b631a26060c08f8d5f048e143c17b882d19160e8c252819f1192361a31acb1f151104ce68083970e76030c5b38d991b46357c1238e150a1e0bdc4168c8b11920e8c6c3871902662eba2e7c837106a2c7a2bcc76f0fd2243c58d8a2c8a1f091c28744a59b362d9c5b18d13023e2ee224bc2fb1b360d0c1d183971949040e08183f50206366c1a183971a6a091c24b8b6b0206366c6808b67094a047c5dc8d791a2512965b58d7916c5125e1d183a91c2a322a1facd9b06860bec1238e1505ee322c60683a28213125c084427786960cda081cb6b1c2a20e408188c5072e1cec0618d79090e236413b82f7191612946af8d010305040e081839714dd040e1fa8d8712ba030c70a824705ee322c25283a302062dac5a180c9187d040e2bc8b650586173c5b884771a06040c37c45cf96ca0b0c68083971b0e04cc38c8d991bae096466d8b708af3361c5b18d13023e34040cf43f59b0e25740618b6516d620e470a82ff1d3e2d0c1cb8a6f048e0bdc64584a5074623646398d010d9a0324432886310c223e46258b6b168631cc41c85270e3e0fd458f893512da2a22258c7410961143e17b84a5191512d664582f6896339b417b44a59bc62e3223dcdeb0a921d0a235c2ef0e75011e24b8bf50182028416c80468747378c6ef867286ff2d0c28242ff96d638541d182ff0016091c13b87411bc23754235837f072e35e4537446b88d62dac46d8b75105a0e5c5378541056e032446a446b975e2d8a203ce7316e10dfe5b5882d16c6344c1778a6f1a6a23245b88d071ce50bfe06183970e750bd66f585491bed0b5e2528ce8854b0c4433542779bd6002c2a48742848f002c6f1874083ab15cc6e8418396c6344c08f837c82bb0d0c6ea800b1bc21d02097c60d0bee148a055c62d0419017653e86e4802f005c5b18bae80b70b2c495403986ae3b7200bcb6b080e005c5768aeb16e226bc4da89b31d9200e4494805b00ba381c760405d892601742ec85cf0c8a1904477852719560b7c5b38ca308b202ac00e802302b902ae5b880c5135e124c7318b6712520ac400b87a9025e059471180af0156061c0c482a9054a0c6419488fd0e2d05761918e050c6504be5b380170f520a2c025812f065203ac141412f96e2124c6cf40eb831205ac0fb405d96e20d2c450405b80ba0ac458f8ec90cee3b047238a891bf62dcc2ba8b670bee2f04766803b13b22f4c440812f00b5017602e851f1c0e2b0c6e48c7b16e23b2431182230cea0b7c46f8b67031a1f447388c0280bb2dc42bb8493069603ac16f88db11be2d9c3118223101a3a6c09e8e631b3e14dc2cc83230c6a1f4401f805d071503ae5b88e891d15016e111855a807307245b58ec9080e005c5768aeb16e226bc33b805b0446057433a82df11b6237c0758b67031a370c5448cfd0aea166c24981830bae00e41118ec516cd00e6258804b077613ec01c885f0f55060e5b88493089103ae4d7805b080e005c5768aeb16e203ac0ae805b15d6370c6ae88e081d70d2c7648b710a1e35744778bed05be03aa0aec05b06b22dc424985fd0df903ae31182230926398c5b3880d01d62d9c111859b104a12c2075ca8f0aea367c3e883230c690176249846b027a160c0ea8bee80b72bac5768b6b1d9219e413b8223002e101c5738b71135e1edc075837f09263a2446d8bed08f633ec2cd81630696166c74487b70c4619dc15e81c909622094025802d004a0eec27d8329050600e417a885f00ba016c3d58421166a0a4c123818302b903ae76486790f6e188c11182bd16e2286440684b51d9219e43db82230cee07245b88ac305fe26b42bc880d16e2188c0b98295175a03ac16b457990be01043d544b589260d2c74d8e63027a1c5c192859b0a6e0ccc194832314aa0a2c0b9805f0fa112c640686230c6a240c1918e0488f7203431184931cc60d840c684b50c6a240c1918e4286ff2b0c684869516fa2dca02fc05f004a0a0a075c5770c46191422b82af07160e4401f80eb0c690b5e5b88465092509de5b589b31d92101c00b8aed15d6) (ReplayFast.packedGroup 6 0xa0a178cc61116e1c6216ac675048e2ad44ba428f878a123c1df427d88e6168a124c51f150d06d65a180cc835f0e5c6408bdb1556397a0a4c7a91a5a0a2a08dc2cb047a15d465740ff85e22d9a07ec5b5122d037e3a586c48177341c3248e348153299c3f484410de61bb2053c6170c3a23f2027c03d1001012608a864d0c92191c3218beb0a8e154c2a68049009e02a416f8b6716de2dac4c58493154a022c23980a71a3e16d405d83f907ee12e418b860d05fa2ce408280df044a213407e816b04921ec207ec0bf0fd600041af8057100d037e5b78473011602a416f80bb09722d9c2da849301be031c4288b6e81bf2dcc1fc83f7154e0c5c17e85c1184a041421383290fd502fe008893881770c1c5b340a785be2d9c5b585530a8e19345948c2711b6029c5b58b6f0c922dd447188431b9e24f2053cca116c6014c05340a996de2dac239808b16ce347c2da80bf00ae012c02880a91096213440380010aa21fac1418105028235ac05d40bf96d6262c2da8b6f08e6022c5b3849306be07cc07e83f907ee12e418b82fd020a1fac0078938817711541fb40a99d122142027c04916de04545b5864d114e24fc4a084af009e2dac46f84c116c5013e7448850809304545b5898b0926151c5f586430c8e192432680d1019a2d9c453893f128212bc5f4862d164e013c16f88df16c602843fb8049036a06bc08d404996d6237c5b180a105be124c22680c1009202a2027c11516d619340688b67114e24fc4a084af17d22c9c3168ac50c920334249854d0aa6151c5528beb0c86191c33a84871ab216d405d80570e1e119c3a487cf150205cc24e8b630142013c3fb82830baa1baa05dc2cb131603445b388a7127e25042578e89154a0d7c1dd80ff112602fc40987cf083a127454089291bf22d8c19f89a9021a025c5d182d50ab60a2c13e8151030e02ec0a440bf895e3a243168b67158a1c2447a81730f0638bc54089291bf22d8c4d4810d012e265414585d502a202fc06f85608153013c2ea80a905260a3c558444d85be237c5c8441596c2081c62e44098e5e2bc42a443d588e61e9a1e9cc81117e0bba1e7c5130f162412190c493003a0c8c1904307886210b46f742ed89260d2c65942b5889a141c369417998ba22fc38e411582f22c9c08a8b6f11c62a94544894106b215645778b67095624d424982ed08a22dac2578e891b9e0b7c04583f719421024206840b005a0ad2176c493022a2dbc4718aa515120d6423142b59a722f220bcc11516de238c5528a8906b2124c0bc8462851f0c8c1e74179822a2dbc21984ab09263c147788aa511c62a3c5608a8912820d6479785590d1e2bbc5b389351b36002c75a8fa11c2a11445b584af019234142a1808b1baa34042a483431a3e35d465087150e8234446f582f51b46322c1d48e810a2a1d7c0bc8b731eda0a3c2d08aa70cb62bf43068431085a0c5c56386850ac2081c3aa8e2b19021c6c6e68ddd18ba37cc5b08af11d5223cc6768ebd0fe2214c45d8d851a1e0534574428f9baa2dbc04582cb154a2dcc7b68341051e28bc36f8b0f141604143ef890b12aa32646c28fcd10e90a3e5b78dcf1b2e08341fb85d907d105e65b787a70c120c342b0814b063104564718aa5151225042ac8b6b095e2bbc5b384ab022a2c9c4d786251b9e39ac2eb86410c8a17644a08b6b095e3b2433a82df13420d64552893516d612bc59386251d921bd4165898316e6124c1838d1f0b6a05e4147804b005a0ee420d83d507a60a4a147ccc306460efc1da828f1cf504564718aa515120d645778b67095624d408a84ab0926238c5528a8906b22bbc5b3893506460efc0988424822b343c08a428f80a22f9208acaa515de2d9c68f8493154a2a244a0855916d612bc70a8a8f15de2d9c287892b02f20ad468882ed05b202840608cc3022a189420a862d051d0ad615a8aa515de366c6ea83431bd637dc005847b19160ea47408d010e2a368c5398a8f15821a3c461866f059616947828a89128215642578f2f16ce3ad47d0896519863f34312862d145e291452387531f2238bc3428f7f0e362f6c6ee8df315e233b45ec875f0dce0d0c6fb8c8b1d6a340438a8da30e362f6c6ee8df315e233b46a185330fbe1f3c7b78d851b5e0d044ad87331d5223cc77d8ebd12d91b9e49489c91bf23dbc1a0877d0f1a044439b865f1f323e1c4de8a211e4a3c4466f8eef1c06022c373496d8fe23c4c6a949658f6e3b220bccb6b11b605e24acc34b1c8124f60458473150524e66a08b70926b166c2c78a8e925b1824550490183fa07e470148f5945e28e438448d58f5210d421d8a7c8ddb2dbc58d86ec91a33be427e48cf80a6164a464cb750c3e178213fc27f1cc1224e1e983d50b49094e12988ce87a7353c1e948818e4a2e3243ac2ef1bba37cc7828f6d1de23ad46718c5d0eb236fc67688f31d523a8c75e8a111006241478889bd0f3a2882343ce5f18b913f67b687931e4e295c27e433d80a60cf227eca21137a284434344f989fa2f5c27c417996d63b244218674826b2d7c0bc813490cb37cc60a42ef85de32045ed8aab19c504ce0998d0716e20d2c450486388d6368c5ed8e6f10bf361c67144b58e3231846c3869f17be3612258c73f09610d7639187250e822e3425a430786ba0c1a429ccbd16dd0df6235837c90073b645ee47f19db2)) (q (ReplayFast.packedGroup 6 0x3714328869500b60d642ba8463190a0104062830919a61b92116cc7f16c907c61bf87a312662dca07fc473120207f40fc85c10f6607c2052cb6f007308b45b28b710bb22d0c41c8b0d1c4a2b0c3518d1f16e22d0c7648839161a233c71280390f9a0e942fe85308073176458e8b23158600e431f80410d360e64052865119ae24bc4d680ff15362a543d586a9062e1d1c30d8bce8d472dcc34d86948733010423b849315862d0c20f8399071626b234dc04108ee2164249857310023214152839f07320c2c0338d3b1632062441445d986962dc22d6c0c908c514c644c8b7089c32dc40608c82848b28e412241b388e606cc04783fe8823236c29843958926118a182cdf30e32299c6304109978e306a01cc109168600e463f422d90722d0c46287ef194507c6190828a823702646338ab3045a20c201ccb65058600e2078c34b16de11dc5b28573111620a418a888e80732d940208b7108ee015c5a1834b0f8203c45b7803903122af41ff80ff09260ca41da859b19761a541ca403981e22dbc5a18b7116ca010402b883900722dcc5848e2512021b942ba853715de07ca07fc041158637144d68c1281e3015c5b28b7116860d2c0848041020611dc68087151b0e06bc392888910723e8478280cd161a37ac5c68e250236062449587271c2a34a464580ff118e23045a18839161a233c591805716ca0d2c3e080410d761ad456186511b8a1a544d68c130f5636d418b8abd01e22dcc20881d71c3a2a5414c8a390de61a6c51986ec81ff3ad474c8e8109263dfc07f849316ca01042b987ab029e10141948e3c81ff2dcc7b685a1185a07c45a18e2516ca015c76485d90f6e398c05789ad12be27f407f41f19f9a07c44b889b3168a3cbc3fa8d111b36355c270411b968620e458688cf164604245b88e251a021c546c381af0e4a03345c68deb00ae2d941a5810308ee22247d08f05060a3ad474c84930d0a1d6c7bf8c4503aa2dcc7b685a10b5a2dc402b8b6516860d2c0848839161a38941828493188a30b406680411d9217643db866d1cc6046a2d6cfcd03e225c44d98b451e5e328c3fa8d1101921fbc70a86ef1b36231c6458e5f0eaa21d427040af8f5604140578cc90b5903c602084770616053c18c80f089c31984676883283ab124c5b2804103aa22144b0832900cd0c165a18dc512f507be5b78b65008207ba01ccb6f16ca010423b8ba719f207545d287c7007220743e084e1060a0ffa08dcb6510722d0c3d481f30d46046c18b8cc09047240c21b88d48f8f2d943e38822957b11dc18483fe955f2d9423b804101fa3aca4b0cb6508ee01042b98bb306322582498ce0f05151d5658e875512621d4a084c05716e20422555ce01054637fa1eec02300420f72541c01900360f72393c7270e5a2ad2519c8391252285a3fac7f50d722ffa238cb75107228ca1f2c47107c929f669b81ae94ef2af4103444b96de29f42f887a9010a112c1fb4a7396861942168c2d101d929be22a842094db2d045364677861219da533cdb7186125a618c896894af15c438d887494ab0c6404849338082121418a87a517c22e720b6cb6f090a05b40458e11063234c2443c82d110d0f3e7888a111ac628841e7485f90be3172254c82d1686307425447fb8e8e1b1207fc0570b361fec07f449d81fa24ca153cb651b0a208424e410982122d8a003c2a7000d2906397886c87a7368c1e94a339686374a515c83916e921d66f5887494331c6445f8c6094170d2c1e4804e88d311a45b943cf87c20f3a179c3610c920bca503cdf310d9218e28f88628c6f0f141e38636851b03141a741f78506334c0b5828d03ed27f60b283ee93e731f43f849eb982218346ca49e1863227f202fc4d300bd274667688ba939f3a9c23342499586092243acc6110e926a6630872e90cb377443244a9961212a2431cac3150d20ce75a8ea911e6154475e87f11e221dcc56d8862819b20cc06649a38c5a380a250c4a10de9262e2638dec930f206445041b5836a2dd2419cb43002e20ca4c1c50f16e9119e3d0846692eb38544364971936a07c24b6c68519c1259646d8ccc92bf15d429b86510775136e11184da92b7321c5ba49559cfe2dd244ac56508de225249ec53d0aea194201acb650506202c01a490b8c1232d2482c8df12e10bc66cc8b67091e1c6c17848cf8c4a005c57d467b96ce203c33d452f9bd61524297450d8c921432461c5f70ab522ee3428cde914f15244e848759be621b62a48af090c70d045108b2a8813375420446e78dce2842429c7930dce3c9c1d9839d1655204e3408f051e19201e045895e85270b7c46c82928fcf2d942af88288fa3008400f8019059623140e5407180e2371a3d3c9ff040d1e660fe804b00d91e2e75387988e9717d42f2474980ae233a308cb7518d61842387c18d139d1c2614288b085570fbc15588fc87ab0f545b746eb9d52199a2a0cb6b10721502373ceb9199d1936068885916c918ae3f38b748c3b2d942af80328b472d940c685650fa1156630f8c488aa32f64228875c8a870a2c1f7804e8a0f06bc7378d86809f11dc02744b98192328a176c2ed16e112ae34f849d99c63172247cd9910c5119e66f880308a31bdc75e444d96c6126c4d4441d85862d9443642a587860a92155c0990c320aac149424b96ce237c125439796ca157c31543078b6a) (ReplayFast.packedGroup 6 0x2fca039c3311789011e68f803916ea01845b7862316ca011c020848516e230b4651834b0c9603240628073041e2ad466982df061224740ea407380c200e45b881b2808f01cc5b9803916ea01845b78b65153a18fc023818916e2124c23988e70c961674544893506b2250423185ad12722c147448ca106521edc27d8425085a330a023c07316e618fc75a85a11eda0bec70a803916ea01845b784331de2188c6c3895d16ca3f3c7d08f05015e22041ae8c8b1d0214543af8b711e5e124c42c8341008e27447888f25144226f43bf88f11f323e1c7bf8331013e1ebc484404785f6366c5b288891b0e088c43a8ce3008e3442057c07316e618fc75a8a9d0b423db46c3895d0e460bec39287411b36347c70a803916ea01845b784331de2188c5b288891f9e3e847828d011cbe31843398c8b07523a0428a875f16e23cbc480885908e60d0405780d31efe1df44788f991f0e26f45108f251e2227446ab8d1100a60b6407582d681a70cc40b888d3050e2e6a057cd291a4e07743a8812b0bb501ce01c8b7500c22dbc5b2811b16e1018601c8b7516e2124c68f862316ca0d2c057809900c201cc3fb88591142328c0208477080a1ef432580c902d6108c6d9882d05a102be01c8b7516e2124c233834b0456347c3118b6510b22284651804108ee192c06480c517e60a345b98b1b08a202bc233803916ea2dc465180c91a3e0d2c450864b17e62d941468b7308a2340458d85a11eda11dc02086851d3e38546c38fcf1f42062409f8d291a4e0774069879f0ea215d43f48b6d08ea18ea057c31915660ca455a82df0a960b2c2a886510aea0e2c05787ab073e0e8414081a28aa33a6c38b454b956a0b7c0b1862312562fec41a883710c614de1a58493014a1c5c6cf83c90c6d11d63b6895288a32dc401c8b75194603241a588a10c96347c107428d96e221644d5828c84572dc423a864108c904fe797895d035e220464588891b36397c43a835d0f363a9c3d0855108a20d046f58b710926188c782822b166e3444330866718fa07bc788879d144226f43bf88f11f323e1c7bf85970662134c09f885b104a30d2233c46700722dd43258c2c88cf385468f84670a6e2dcc7b685a116362a7431f890f0d2e307c1278a651b360fd417d89531d021a546e68d8712ba22046458eb516e22d9442c8deb00722dd479788891f9e3e847828d011cbe21d467688330cc2344434582d68a6f2dc45b288590072053a27dc359009600b427d8329142e308c669452d9cc2040c5cd428d96e20a34651446788ce0324651446788ce2dcc68f882d0f1e2184706446796ca2dc442c8039029f2dd42ee8954820707f423340e787de2d94020828b0f52040c2a5814f0b3632ec0738e2d0715128618b8a691c39108e04c84231061125e47e880088cf235431944519e0a1dc43af8f1108663bbc4e741ef8fc211443f841cd8392073465541b396de2d94020847716ea188c11185fb100a36c41618e110bc207bc3d987a90366070209fc4d3027d061e5658a86816b2d941618d291a4e04ac4ff88690b4a1ea40a680b5030d0f3e7bf8852874b11dc298439986a207c20f7cb65058607ba116cb75065a31ac67a403980722d945b8834b1686124c46288390942341432c8b52819b215436a4039968620e4066803916e624cc34b8d1f125623147564039819a2dc423984931a3e3404219888900723ad441c8b431f423c141a585ad0f6e08b41078189125619d46f588c1118a231c70a8bf311ca361c6cd82fb092e0fd472f8c8b10ea3a046768f2f08ca35d449c8d1106520e645d086951282166c01683a509260ca4212842d19850e967e68bb10cd21d545238a450d0a19847bf8a3317b23aa44798ef10ebe119c44883ce87332d0c1a584331e0a30a434287c30fc22f642eb8f110ebe3f341cc8668845b2d0c41c80cd1a3e2dc4249834b0b5a1edc5848e2512021bd45f98e611c06209401d8537047907560ea80231985075653780991261053e41285371c3d046e42c898b13561ef44b4410387de1e6414540cd9dde040c70a8b6f168603346808715107200e468f892b118a361c0d7835d0e4a2e346458e810a2a231c460805b03122dc42498deb161a233c05588891d6a3c141a58041029e040c0c48b4316de2dc441c8b0d119e046c34a8a2f185a101471785d71b41046e0818b6f1686033441c80391a3e24ac4628b0d01562dc442c84930312046c0208477045a016c0ea88590ae60d3c0628aae83ab075400d80231985053e7e68f2f194610145c280c9065234445f980671b3e1c5c6cd8e5f10ea33b445d8f110ee20e6434a8379145e1eac0a78e2e87332c8c7d08f05185207c45b987290eaa14b20f8c0410ae60c2c60541d58696124c0ea8d9f015e0c8c29b8e66820722245b780391a3e2d0c5b8822d1072016c6808493161a233c59180cd1bd602ac75a8fa11e0a1a141a581030eb63cbc6518b85019238543f78d1118fe1bbc5f988c71b0e057c6cd82fb092e39845b98f6d1cbe322c0f885a10eaa21d47e6866119da20cc7bf8c9b064908b65a1883905be3a2465141f789260c8c5e88b1883e321642498ca303aa03147318d9f06460ca4145804b03ed075624987bd04560ca408d8d9e82bf0754052c32302bd00e668f8b43045a02945a181f1168620e40528d1f16e200e407f84931586))))) (q (q (q (ReplayFast.packedGroup 6 0x26f43bf80ff1f9e20e47978a110f6e24d47b9814f1f123dfc28540ff81963a7c342803903aa11c40548b711c2a21640eb823d1b36083c06280c11a222dbc23980bd06b2010450781cd1bd6018405a89210e2a22246d18c810e4a2e346458ef11b0e397c43a89cf02661e6c28a8ea71d7a31f477c8f130ee624cc7b685a11f420f3c054803908e205b45b840b58082222405a818901fd018677880cb02663a7c01c81d508e202a45b88e151a021c5444481d7047a366c6d18c810e4a07345c68c8b0f3614546f58b6f08e602f41ac8041141e24cc7b68685041e030468880c9018a07c412c88590b423e843b78c7f0a0a2ad449a8fcf1e5e3ad416f8b2519be053c7bf8d651df230a4030813f0ae22c5c12e414f8082195c669814e839b2dc45b78473019602f4054813312663a7c10780c11a2203246808715111207540eb823d1b36368c6408725007207c412c84711de238542d081cd0952221c3f68fcf118e361c72f8c610ce6322c3cd85150502366c6c38e151aae218409f42819d4e0a0475a897b05d10a067978e150e2a22246cd8da319021c9472f8c610ce6322c5b789331eda1a1474f8ef11f422c9466f8ebd18fa3be46b2816d1efd032e01c81d508e202a45b881d703e2032c42c804105ad08f65628a8e84632314495420f96e202f45b7835908e6124c37e40cb918a032a0f8cb7116de0a045b141d796e202f41ac88e3114104fe6948d2703ba033c30d813e817b02a45b888590072075405e89a11f9e1a0458d823108e2385468087150b4222247d08f2f03e237ec5e58d9b05f6361c1fa8e5f0e4a31843398c8b194603040628bad01922d8c6888259150e2a2455a859b158615d454e8a9b1ae22eac46b88db1d6a3a0474f831706da37ac43a8b2506961a147538c2917b207ac33f838b03de3db40eb83cb0ec20d0411e864108ae0ad416f8bcb06120bcc3de89391292332c0b580a7041e0fba15aceef1df23c4c27e8ca90cc234a469381dd0ea2246a11ec7611e5e3db41a080c116c63f3c63c87751efe373415b8a4b0cc63bbc2b8895d035e22046458e9f1d6a2c943428cdf1e5e37ac6cd89851cbe344443a8661185232a463c88d083e32dc4471834b114107ae4d581f1063102d66c38d010cc221a40b280b4817b02a45b88859007207542388b6f08e601041a582b5018a0b446fd8bcb05ba30b4320864508ae0bcc544857517560e2c4a48309014e0f1447e87bd127207ac2f5816b047a1b8c5cd808f017a20e421c42f399a62a241848baa85bb00e40ea847101522dc41688bcb0082216416bcb6f08e6201c70883810f710b465b88b6f11c629c215bc65710561be215ac2ed16dd07ae0f58b6e85030d2c6ba4231952a2aec546420f85be2592106c04d01fa0e2a0fbc5150ec107ae22585f107c902a60ea8b6512d6010c54f88c50ede08c401c847116e207dc58d89a1044608343258a89069607ac0548a9f15122314065857912a22d8c4f186f31aea18e2054cbaf16c62e5441a8b050806241c7288a2d01520c5460584df09d908365b8834b114107de0ea8b6512d6010c54f88c5007211c45b88b6f03ee192c544834b03d635d45b18b9518fe032c1128b0504aa08345b783151816137c276420d909e1b0a0fbcb7116de11cc4248b65118a0324603881516dd075601c8ec108e1068e1e1839282bf38640b380510f79053e2428657141e1ef40b3413f93d61b7a07fcb6f090a3b4a078c34b196102ae2378b2c80cf1d2c5ba405b85b60e0a01cc13f029e143c09f8b43027e20e402d8b6f16ca010401c8565031a068c5b880ff047a2bca02dc13f1686016c0648ca280b700e41a68067027e2c2441c8e2500b62d940c68565008225240a78b7108ee0e6c249838b133622846c683c70c8619b405582cb0fc6398468e40ab96ca063405689491076206c4928c2e80b7016c0648ca280b704fc5a18039027e2d9402d80671612063441c8cc90dea041416589a480b7016c0648ca280b700e409f8b7116ca0634033883901562dc402d40ab873613cc5a18ba505961bd2033c7ad16e5016e01c835516ca06340a7813f107203c41798b43161a228403380ab00b6057a0d9c00b08f5068e064885080cf04fc41c814f0dde00e4321864706c2124c326858f09ea2c345b2818d0fce2fcc37a893b15860834055854d104a0b2c4638a97163a1edc33a86330caa0ad424f8a0313de0b74396898d0666019c442852d02d607da0a7c03918be2d8a09fc13f16ea00e45b888e1018e03142d88816827f2dd401c864916e1046e5b1811f1a2627140bc40eb9a021c6a051c4910239027e5b880c11d75018638a8da314fa1c6c50c8a06808f0cf45b1403980722dd4023809f16e2124c462806116e223144438ca280c3018405188df1222032465140a38696116a04fc047118a00e45ba86231a3e027c5b8849302c603ac01c8b75008e347c4628aa50196192c0518373102a2dba075cc2d08ee0d2c651864b0c8203241118ab508460b7c08d876f153e14147508935014a14dc687828b065205942c4840508a60254154843901a6183427580eb071d046e5b88ca3018e053c5b940eb862e1b0a069cd3d07dd032e49585cf151102be410882714ed027e5ba88db056e30b2030cb630d16032a023c06116de00e45ba8d1f008e2dc4249834b16e211cc2d684650c96) (q (ReplayFast.packedGroup 6 0xd9e6ea840286a73c341688a21191209765bb82dd04ba16b41a9431b8b5a096217cc36706363aa417c40d3803e0594069446788ce2daa241c011002a194a162c483058a28721aec71506ba0f3a1e9c48f08d60f4a1c1cf9b070509767cc825c8b5b3e641c145ab9ee61e5a2cecea90f4116367d08c5885033e8414042979f420a5a2c4cfa10e690b3e5ec82ce8b031d7416745158a2a0b3a2bccbd90ebd158e3ae87608aa31cc43f844b58e623bea231cc7d1df507e616586f483d30b7c0f48462820707e40814387870e2d8a201c4b50805057e0af8b66893b2dc423b849c869b0d346a34409896a10222a5ca050e1102fe00780be8a6f0d344df439187222dd2228c45116e905e60bc81e2892b12545b544b5814e12d2030c0a71b361c6c25a8b670e5e22fc030452d8ada2dfa1f3cdad1b5e31c41f3429385262eda27dc51f14a502266d8808885e30bc427d40a7814e0f3a294c5a30515144e5ba872b0c5511ee782843310b91026204888908f514363148587066200b462d450b953a2b42283c9b506e9136e0b284da883f2dd45938b07135e148a144c33100590a1e1438289083d13f649d858089f737cc56744f992822a22276c7931b81137e2198cd089b705346c8441188222d8a254c01900421ffc5de8c02893f2a8c59d865088cf2d0c747846717d9016e2c6805a86e737546f5854906e62d8224acb4310961bd20ebcac3141a075a1b1cd1108f501462cb805106c60cda23dcdd51b0a018423d44918c4613c223dcaf10a9111d6103852e807f0f2401f879888e30894111860e88cf21341eb407389260cb40394391935e36ea1a6c55d069a0c441e1839088c7015c38644539a0e2fe434b443b887614a2228caff1801112e22587f6889b0b7c3a4443d9b3211345b344159baa110c21e8aab082911365b28d850d3e1a1a225c62d0c4618921d0cf990741106e54f8a92880721b452088b700c10fd654f8a8e87cb125452643cf8e2a141a1e5c73b17190ece40c84930df90e967cc8f731f060e8616e8bf081a723f406985aa873f0f245ae439b96c6344c08f806087270a3408841fb83fa07e40ff81fb10450e1e5318a61070e1a9219ac33505310d761ae81ae870f1bec3fd40eb969203aa1c1cfa10cbd0aa615480d286fb1cf45b9437398ba1e9c0bc436d96c60304226435d917e396a1a9c25902210d2601e83c9070d0cf678686851899029e17788bf014d0c86146838485e71e2416e84b31efd0b5e7b982d685cb144c3bf42dd937a1dfa16bc9bd1f110b467898f26859f3c443b842c19e223c9a15bc73f0e85002e0058740856b1cfc3a042979f9a1e32146cfcd0e6d0a067e7878c84bb3f3c39c42599f9e1cda0afc59702bd08c63068b071d9d083e72b8b7083e327845b841ef86a6225202dc62700b503c60788b7083d70e945b841d791ba29b20eace1916cd07364828b62833f201c5b7416d9cf2224a0a7c023064104fe26d8b74826714345ba40ff931e2dca073c4f916e50186030819e8197158c17240b586921f0a054c8e314f501860d78718807302a401c806116ea26846c18b7281532dc40308b73007202a405a89a101ce192c32486410c8a188c2498477051a28f41a58b65018a031c0648ddb0446032c1a789d9156a05ac21c82df199a36cc2f482950836034c38b40cb8d6e032a003c1fb05820b4c090800681cf02a401c89a100c22dcc31182230b75032e1188835049102f61a584a70df902d65b18bae815301846c18b72810b254c653406180722dc40ea80bd00c202d404284710152039c065847706b201042ba838b1946032455a82df1d35039e01c8b7103aa02f403080b5010a1a140998e9f08e202a470a8d010e2a222411e8d9b1b46320439280cb171a322c3cd80e701fe3ad45928bd913423f3c3408b1b06b216847d08f2f175e344465181eb1eda2db40a78061163607545b8803908e202a405e80b5010a0d6407380ff1d6a328c0f58b6d1eda03245d78d111e5e1a140998e9f1c2a340438a8889047a366c6d18c810e4a032c5c68c8b0f362c945ec8deb008211dc4d08fcf0b423e8450785710e3621d47538c2903de04fc7bf8d651df624843308d87118a1b0c348831705be2474661414f9dde337c3b0834102da2dc401c81d508e202a405e8061016a02141ac81eb0192031411e80cb008211dc0a7416d9efe1df44788f991f0e26f45108f251e263be40528a571851053e2cb8a8f156a28d416f8c11062e1ff46be8cd302bd04fe062847710b2165c41586210cae0adc0a787bd0c82191416987110bd60fc45cb40ff95862a3a073cbaf16c5032e5b880b5105a3284651408596362a740c1890f12822c140428769142e3afc34a40b596e202f41ac88e31141029e1be8c80810b305c5d78b6280c302a45b88859017a0d6401c847116de11cc0eb81f100c215d454e8a9f1ae22eac33f838b06121ef405a80c501920c646698bf3156a05ac4a482df11b6398414b80e7010a333407682cf014d02d61768b6e80c3075c0ea80611d6a1942030c03903aa11c40548b711c2a21640eb823d1b36083c06280c11a22032c5b78473017a0d640208a0f039a37ac03080b50e2a22246d18c810e4a2e346458e9f1de2361c72f8875139e3a9c099879b0a2a24cc7b68685019216847d08ebd18fa3be47898d630ee60e744908ccf0766) (ReplayFast.packedGroup 6 0x15ec5b58b43175e2d8c4958843097212b446f8b6705be367418d425596d615ec5b98d45153e391412a8a270db1107658f841c891b04141648b71069611dc2fb8a0b1daa165414f85a507de0c44400851b01ba1bf4246873e81eb25f407a4743862e33da3a0c6851d6a3a7c2a48af1111a31346ea852f02f632a43408926841b25cc67f406b811617ec161897313260f641fd806b00820a2c18c820d01f11cfe24c8abe8e7b2c1c5a188ce87b30f641fb41bf96ca06440df457b9aba228a051cc450f96015c2cd857b05260a6c1508ab1086a028a39cc22307920f0c34445298a522d920dfcb65058606fa39bc7791b32385472f84188e6b2dac42188d90ce914de23b85368e6312bc5ba452b843e14aa397c66109d6156a344c5a5058639f40e541c5853e020c34441b1838a06c4727472d836e2bdc6a5472b820a054c68547298b0e0a22393c1531259064e0c980c711511c8e11282230d8d16fe161818d0b7e33aa38ccb6f08e631ba294c2c3031a14a40a689a48a5339c42944091818a024238ac019003e00840e544f796e6157c0a984f710e11c365b18d13023e029a385c7671ad51c2608587058b1e30ca352ca9f0d491aae3d68b730d4a29ca134c6ab07d6010c13446c98506206418046898d12097c30682250d911bee553812d0cb512065b785fb0116067c1fb812d1412081a0becb6f0c0609940be83f687b304b40cf40a396fe12041ec80a286bf2294552835e87670ecc5b8446f96de17ec1fb408996de11bc6db8db901111b2e5ba86cb0d8e08943168b2909511aa601c8dd51a220f4c42386a88c73344431c46f98c1a307a37bc0fd144911a630684688d571aac1f54449894e11221afc34b054909d613a8a74800b2dcc3f4876b000a18ea06fcb630df6037a073c35f050502c65b980b102a2039a37ac6f516e91a0e5ba8da70d051ade2a48deb1baa11ac06182f50d6d1bd65948e3a8de72d942b2876481e32dac3798b6316e2126c06080f08de72d0c5b8834b1086236c33a80c907291bbe7bf81e0816f15d454e8a9f1ae202da376ce9f0d0a0bfc3ad46d58e2e00b44ea44878596121a1cac39516e11b0e061887d1bee355472d46b785de21921c1ccad0f120a5c1c18110861b2dbc18683d48d532bc455546a596ca0b0c2ba8d710f551a8e0608ab88d3303446cc46678076385a1adc04316ca0b0c3338a8a81e7020c08b80f284d32d942af88b4815b2d9416180410aca1d94056835b037503d62ba8d710cfe141407a838b16ca1eac0a68698832b17dc76640b796ca0e2c1f7814d015a065413440b1816202da34dcb6f08e6067a345c08b0592181c132403980722daa343cb6505860104408467198a619c2339c9d10dee337a338c68513e519a63428578869336641a48b668ccf2f0c0db466388f60cf2330c6611ad230b2330cb6b00722dc423b834b168a2d9c5b188df156a0324651438583ee33441a08a210efa2ddc14085ad04b204461c28d69022104765b580391b32361c6888ce3091e2d9c70a811c867b3c1419e411d9bd6047232fcb6b118a35643568d6909c9195662986538d0a3132251c47700820d2c251458982a606da190cd150641146e2b48bcc89570d642fe845c87070a342d68589070505860b08994866b1d1c19a430599be0c121a4cb651b0a12aa154c91d05520d22226cb67101e1d3a1e6cd8507250d6e1ad868c812f025c5b1425d9dde273c19e851504b90cf677789cf111a0b0677782c106790e4e6718418837f2dcc2af8153037e21c2182c5cf189a137c1c9411d959e0c1428d8c36821f0f3408e4097812e1134087464d9dde313a325cf0508663102168ccd110260b4231cc71b0c710a9e6888d8519c60a9c31c43059a220bbc1828b628c7334445b18c5d14ce05e231bc4c51016050a319cb1f0a15176e6cc8b671b0e176c5b243b1897a0ec2315c4db0515186e28f8c208c1f3dfc1d245898b12220a1d2ccad16e63db42d083a48bf32bc443b84188bb7284c6a88f191e36110c3c889f70bf21cca2c4c5a11edd002e005835d0e7507864e8888d0a2a313478682d119de186a0efc1df03c20ed2248cac312f62a3220cc9a910d9105624984190e2d100e2ed8f0c83cf2d9c56281e686370d2c111849085cb100c1728f7f0502272c0888f6d06350dee4418a21195a0d042c4417b9d6a3c1474f85491bd62bc41bd8f051426354420a817a8967169c28f432186820c82154c3591b9105961f7816505520a521c9c34114420cfa179c60f05ae3dfc17984b3072515f62be8b6687eb2b141fa45e996e63db42d082dd05ae0e4a201c4030bd22dca30dca1307c2183e6568789052e044414685ad13ca0e0a2f4cf6f0bd11606263863486370b5c18d45638ac62b642c045f196e63db42d0833f96ee0b741c9404796c60284023870b067d17a616b82f3050217a40884393852e16b41c945938582288450982d705e60a5c088828d0b5a0e0c7c88b8f11050c8642e877d14420a5c5bb8320840308042c945eb8a3e1c12190c5ad064117a612c85ad070612cc7bf88828bbb2dc41a58da48aff15fc1e383be8b133e543c483830b11176e2318671096916c64f98c4d0b62137c12e45d996ee2e2c7b645cf8866158a2c6c5a5055e2c2a2c4c58d0b1204422d8c43303ed09761a08a2104b9100e65687890502044412c85a10b59))) (q (q (ReplayFast.packedGroup 6 0x3a0475a8b430696072c5938f05164618b406280c71e5e03243e28a991d3e282c34281c3164a16940fc860d177618243918eef19be1454107824705aa23ec5da8e15021a143c00181b51baa2dc40608d1108d6030c17a8c8b1d3e2c943048eef19be072c5938f0516462d0c2288f2f01921f142a48deb01ae033c68084eb1a4e029c7b7884706822bc4446833d189a2884786833f0b263dfc7418a471be907e60018a0b0b4a1a1474f8f050a923754295828300e61fdc1cc8f7f013236142a182ef02a234344238d190e462bc412f8b03011619bc0fc420f85be237c6018b6683f33bbc0f041cb80062eb4064810d0a1e06d45a186cf025e0894426884b1a1a381c55b8a0b0696070c2a181cb0b4a02643e882c9057e091c06e89e705be200431382aa83870d7c6ce8958821b2d0c0868a8716c60d640f5413d96862c9c4d78471025e3432086cac51a3e2d9a02aca211efe3e4419f402b803600642518e530b6a054c24982c3011a006c00c84a31ca6124c1a581530586157c387803b0056124c0c8880b0652261c2a2802c8057070c015821900aa086c022821503260eec1db859b0b160ca4141810d044a051c0b9857d06d9043645184931ad204f46b48839118a31fc682810c827b0b8c09e80c90182243209ec48b16fe1804150852a811b157c01d872d0c3a0ca4405408196de3bbc2b182d114b60dea03dc2df11b62d8c24d80c100a63362017cf0d1556176a00bc8590586088c2fb855b032a26ac4ec86c8800715ec5b58b43002e2134425824916e22dac00b884315c220e457682250af611dc5a1834b005e02040458b6f041e07e4001803d123a0f2418b807b071602342ba86d7049e09b4220829913ee188c6168493084228f411585c70c8a033c2ca84b7047a09bc5588b670b0604f20fcc57b002e2dc45b58b43005e2dcc0fc8b65153e3674040825501062b8441c8225185a25642e385a5051607942ca81410b52348420241f996e211dc00b834b005e02041078b6b107208940208577185a124c51e85c70c8a033c0fc425596e211dc2eb85dc841f2dac425884d0af62d0c58f8daa83f31ce4344807b07162ab409685950ada39d2040cb7116d6005c41c81f908ee020464c85dc8103005c0178b7316e22dac2bd8b43010200f46b88d9d041e25642d2420f96e22dac41c822503f211dc13285c70bb9020600b802f16e20d2c5b58839044a07e423b807b07920f0c2d282650b8e177203dc10500f62b840408b6b10962134570857b16862adc6918d4481030e2c1c78e3f16c901ee5b98b6b10962134570857b16862a7427c88ae805f2dc41a58b6b002e212c4268839044a07e42bd8b430bee34340178ab71416072c1af8d9d12b100be5b58017107208940fc8b650f5a21ec0178b66802f005c330406b8c820f4200bc07b16e211dc00b86fd0925005e03d8b7116d615ec00b806b0f5a17dc23b8b431942031c0628c9d0fde276416f82231a1a1f44040857b16e22dac00b806b0f5a2d0c54f837f1b3a0c6a040c0810f461ed42e8831106160a2c18c804f0a560f7c1f182a1053639742c84081802e15ec03587ad16e22dac5a182230bee1fbc3e88d0d018a031c2c880a5022a150a03dcb71069501ae5b88b6708ee3b241a58bed09c22d8a017c57b01062d9402081f902a615cc0db8b710bee11dc5b582231a1a394c34640178af62dcc00b8b0716e22dbc23b8bbf1afe0c3c70881f916d62d0c5d78b6300d62ebc5b18b7103f211dc5b58b4311be3a240178c6e80d72d9c1118c6f15a600f4025892b00d61834111826505362d9c025803d12e638242cc8e9116e20d2c4c988590f320524107828306323974040889d0b0609d2035cb65153e34ac6ce80c906321edc03d40178af62dcc5b58b4300d62d9454f825500d62d945b88b6b002e15ec5a18b7315f60dfc54f8d9d165211dc15c80c90f6e0c6a15ccb7116d615ec5b98e4506b2124c37e4255847a2d9a035c25516e20d2c020806b00fa088c23b8ec90a622d8c5f68b67074630b420283b30b8e0c0c06787390f321a2212acb710696175c22d849280d72dc41a58b7107d22d942bb825500d6088c0fc847705722dc41f48b650aee0954035822303f211dc2eb85c908b60984132810505420a6c664898107c90ae615c85c70c8a326413282af020a332443c42b996e211dc5b284e50572032406380c516c62fb45b383a3093a1bdc19443e996d62d0c00b8afb03f20fa40828c9918590fa65b5857b16e62a7c7198a2f0dbd0956035801716d62d0c57d862d04aa171c6164255862e088c5b981f916e211dc1308265020a35142d48cc916ca15d46b88577132603f433f858d0c8a179c06c820e80d7005c5b88b6b16862dcc11181f908ee2dbc305808b07ee1a6c12a83e916ca15d454e806a802f07e45b88477002e2b7c5b78d831c221a6c2fd808b07ee09545b280411da20c64077425596e62dac2bd8a9f1c8a0fa474b41f983f20b0c5b241f996d62d0c0fc82cb1d9212520fcc255109a3b240fc42558af62dac12a8b431c0d09565b88b6b0af60b2c5a18baf16c624ac570884d0972210c42584ad05860b7c46f8b67083a09542bd8b7116d62d0c1658baf16c624ac426884b0a1e107425c84ad11be2d9c16f8843044a12345b98a9f1b3a0c6a12ac2551416146c1af8cc28db32954141451b96e2) (ReplayFast.packedGroup 6 0x8c61188b7486233a3c5ba43039d1a2dd2179ce2f16e90b9e32d8b7485b738cc5ba42d580063392123c24716e90ae65c08b74856f35cc5ba42ab9ab62dd2037c00300dd0aa60018c768543000c30a42998006331a149c8ab16e90a4600184ca851f000c5fb42758006184a137c003139509b6001874484ab000c64a424f80061782125cbed16e909265df8b748437000c2dd421980060b9a10ac0030bc9082e2888b7484132a9c5ba41f98b822dd20e5c99916e9070e4948b74837b22cc5ba4177800613620b7c86b16e905a6001834682c3000c173415180061c420a1c0030bc504364db8b74820f21345ba40db93662dd2069cb0916e903366158b74814f000c2ef40a3800610e204bc84b16e902062098b750c920d5423b84d509ae0c6422e407396ea21344da86c680ab0af4202404994160d542ae82a508ee19845b282c310761a1c03e8221171100c65b38b810cda0154540400980062d0c0048b73160e2a7c27480731072212c01885d3136624a45b883ab0b6a0d2c450804908ee328c0f58b63012e03442a6853f0a8e2d9c4ac8ac50836237c5c0824b1d0e39341668d1b062e0aa406d8b9301020a2a04bc07300122dcc54f8003168600c42e989b307563ad45b8834b1142012474f8e15107206d46ea841f03d6344423580c305ea322c5928ca301922d8c3e286850dda124c7978549044a3c145838f6d1bd62a6471983f51b3a05e45608b6712b2343c42380cd0b4a2bc4334888d068227cc42e8a210be23dfc6e68629066205a42bf88ad0c760a3c16982db02ee0792040c5b31add00c60398225000600245b98b0709d22a7c68b81b5168618b45728b23163a02040398ae50c5a000c0da88390a923754425884d044a00245b9841f1e0a2a7c5838d171eda37ac5a18e15014e00042f588b9120e3ad44d380d1147228ec5178a3716ce36645b88f2f069621ac34f83431d3e1bb417a868519162c9401888df012e237c00187df0faa2e0447a89b30a45025e33d857d079e361421e859f0f9e211c39b8e5f16c219a4356888d0aa20d041ca82c11dde28840bd860e80632dc423b84930b6a2d8c1b680c1080e028422f80970c86154c05180310b4a0a2c0b08282814f01cc572862d044a000c0048b73153e2c1c0da8b4306ea0eac0688b6716e22b141a5841b0926082c23b80a700062d0c0048b73160e01cc572837516ce2b1420d820b153e2e0465f8ae314722ff2053cb6306da030420380a108be190c14980a30b49020654c837f1c6639141fa8d9d097228bc1ac8b67133e2dc468f80a509e2343c4838d93177a16941ba88cb0522082c19a810680e7000c0048b73153e2c1c5a1862513920ebc4da810d050a01cc06984f880e700245b98b07153e2d0c0018625021a06d428985491baa27247978b71075e13a42d08d171eda37ac70a8e9f08ee0d2c17f853116c634444a9807308d6030c68082f5014e322c423879b15e21e2c4a18d9b0c722d84375855102862b0c5238a2f19523dfc4cf80d1096a270404041439c660342086cb730a661d9c75b40098012034c62f8b6316e20d5423b8b4301a20d3451e88a309262d9c0648e8d0a9a154c46f82d50c6a020c49c81430a6d034e5b88049114501ce5b38ac51686237c47b894300ab06f43c187cf0af90026651810d01921f1400181b51bd6143c6ea8549056e2d0c54c8e1516e23cbc0608d1108d6030c17a8c8b075201544d78c3d136a26cc7828179108e2bc4004875706fe1e8c6e284f5093e251c23382491ede3a7c06684af1b3612543c586251a022c743a98218801301544d98b71175a0324086850f16860d2c10a8a0b03861694039800911ca2b0433a8ea5048e0b5454384ef1be20894257855b0106035c10587d701b618145dd86010a86200457184e701a501ce0018b71018e015410a86851c2a043428781b51baa0304688846b01860bd46458eb51d3e2c942a48deb168626cc0bc884715e222344f98a0b056e0ea474089af1e0a30f40628f2f01921f1454c80cd0cd221740398055135e3c14086850f000606d46ea8b710182344423580c305ea37ac2a482b71c2a322c1d48e81042a1a1475a8e9f164a0b3c5058b430386169479780c90f8a2a643168ae517da32744958b671b360b7c4658d011bd21d4c33786a90fee0e64196871b10ba223404c8d851efe0dcc51082070e6607841f08383096a192c7774073944218941f0822500e605443268a1280e7000c1c182f31efe3dbc03984bf0c520cc464d851d1c6605bc2cd8516819b3c6c3188e830cde26ec56380cc82f30f4c1778d9b1b0a2bbc3f28b8082a3182418a8e550d390156086850f000606d46ea8b710182344423580c305ea37ac2a482b71c2a322c1d48f2f01921f145a18a9908a2072c5938b231e0a05440e381d1109a0dd45f6892b139234045818b671b363dbc35487530cde1d5c38d817916c2167410c8eb503f219a43388209068221745238a2f00a905465b881cb164e18b400180c5018e0324086850f16860d2c10a81f91b8a19443da8947128a09241af8375057a1254306828306161fdc06d80990ac205442a142198e3605e45b087a30ca220f474f87d70fca15e437585511b5e36141a08593068a100a10acb710696012445041f9821a143c00181b51baa2dc40608d1108d6030c17a8deb0a920adc70a8c8b0752)) (q (ReplayFast.packedGroup 6 0x169401480c90182092c5b1404d96e2005454e8b6b09f22dbc0458473009a245410483f714860c5c2d480770e6230940fc87bf16c601fc00a8a9d16de022c026847314860c5c03b8b6b09f21cc41048c2507ee07e43df8b6315f200fc16180410702018c673407f8fbe24aa03bc015127e2e82026c015009a24fc5d0406396d61cc44a182bd157901365b58015153a13e4398804116de11cc161808b086210b40268ecb174101365b180630576073c5b78b6b002a2a7427c87311b0600fc045894316ce1ea4026814505060fec3068af9129e2a22026c03900822a741618aa10c1a01dc4ef81b719a62e84616836f06f219446ce804d08ae0ca41df4063850a0af454486511b3a0d644a7804d193e032418c8457065219b41fd802d077e2d9c385806306f22cfa03bca9d16d60dec4a7892b0fbe16a2031cb6f029a11541048d8f148501361ac8394807f2dbc4028b70805336a473b8de6802b2dbc0458485139a2dbc1768b6f009a01dc04d806316d603945b884850082283c00a803f0cc224cc5b982c30116031c22b823100522dbc082814508262af40934029949e00a4303807e815712140208a0f0cc20b0c74880ab16f20e342d2868b11f9049e5cf83f88053063c161899d169a2da41f7802906be0ee2072cb71058a25fc063807f093223a203fc4850082283c43982050cc20b0c03f838d10f202ac55e86031d8d01fe47e86031acd018e1a58b70802b026c03b8015002619841618b6f011612140208b7106960314507807f02fa24e407c8063027212641f7828b071a049c055c56d188d026e03b8b710136087c202409b86962dbc045848506120fe448e845480ef013401f866105862dbc045814d16d62a842e285b31c360adc306822103f22dc461286d116c6328c202830304fe1fda026c11916de2dc43308ed1063223e201fcb6f007e032447c403f96de01dc3308145007e2d9c0268b6f043e2d3404582c316e22e645b9834b090a02dc11e407780ee00941764077807e2d9c5b7804d16e21984161834b01ca2dc433082c316de022c2428041018a088404d867d01f201dc05585c5094e219c28040e5890a010414180ab06120e240d586d1123a2d8c5b482250cd901360268d6901c9013670d8b6a807f1984161818b16d601341878e1b16de1214330803f1b6210cc78281890316360c5b98f2f1c2a2dac44482c30116375474f8ef11492053418786a5056e0d7c0c08c2d15123ad41ac840519461a145c280f10dda02d464b8d111bd61fe423584db1b36396c36188471916140c57886ee830313bc5ba404d96de12145b882c30082119c0c48b7116de1214669891703da0c2448e8454807f062c3308b6b05862dbc045803f029a0c3c15b8e1b08c2309201fc189031619845b88b6f0586022c242804105220d2c22780ab009a2dac70d8b6f090a0c2401f82251b2d01362ea828306321ba449c817d012203e40cc828b009a04e4093838d030214b2230c60d15410c3e5b7808b0bf6324c4b940ab96de0c3c6c480aa807f19845b88b6f0586121418483511486321443c81ab173e00fc5b4429196de0b0c242804102320ffa0d6c189090a334c48b867681cb19845b781191da2396411480a796de17ec0538291035a100423080e508b511865b7829108022dc418c8460835b06b45b84495829a2dcc352863b14d2136a246c2df11b624da245cb6f011617ec23983d8888f2dcc2fb89d902a1111670a8af081ff372407f4185811617ec1118445088e029c0518185030234fa243c2231185101e1e4804b071635dc52e425188aa0a2c10486ca824725cc5bd880c80bb2dbc2428039011605f46d88d830e0a1c24145845516b6181c2548251080e041431381231a8a0172238cb65058605144dc446f8f5a2a1212fc29f04bd119e03e80c501dd117e534862a82cb0f141e387c902c9114623b8b70860b0b0c0fe8c8e852f0a6c634428189ee0a2a0d8c0c51a6506b65b78473011611ba02ecb6505860634020856500b906a60408222815b0f442a980ac802f00e400b41a78046155a0d2c1ad035206c2088c11105020a5a059c1a7034a02cc3464003860a000c2d8417b8cc205ea220c6610e81083e46d820e887b16fc5b24439930e2dc2210c65f16e90dce01c83728813004c00a849c8493092437d8b7486cf10241b3436995ae386a0c9c369032503c60788b74883b000c40a441b8992000c3dd436b9b0a34445b182a70e3a366c1b58b4888270e343a1838e880f0c5c4e08a4287d3100c4a289470c5e0d6423b8acb09c22d8c36083e913b9100e5658a8687d323643908a81140a1e044f487d710110f962588e808593340403042bf81ba0afc164849686cf36645b3871b06cd0f7e5bb82598efa0a042d6811184b204420aecd9b16ce00e40ae428d9b362d9c01c8dd506850966146800304b102060018080806300c45ba43d180122dd209ec13d16e900ae0158b7487871cf45ba43bb8d562dd21dbc73516e90ebe2438b7487572ca45ba438580060e1212ec00304b90e0e00185d88503000c140435380060d4a172c00305c90dfe7298b7480cf000c033437b9c8a2dd21bacb4316e908b6001822c86bf29cc5ba4355800618421a6c00312b504fe001813e8267000c09943478006255219fc54116e9045608a8b74867b000c46443359b7a2dd2196c37f16e9) (ReplayFast.packedGroup 6 0x2dc423b80c5147902ce5d78b7116d621040e881cf16c631ec6b4834b114102a605980a916e211dc3d68a5f16c62c840f58d6906b2061a059c0a916ca0b0c5b88b6b11b21e1c5628b730c7e11dc02080b301522d945b88b6b008211dc46c8787158a35a45908b63143e03645b88b6b08ee35a45908b630f0e2b1446c8a1f01522d9402080c9018a03945b88b6b11b21e1c5628b7308ee35a45908b630d822024001835914f2116c12684a7039a09041198623123232340b040e594ba335448b845b0925036622e84ab06ae0d4452e87b881672a1c547834b128e25142708a0516c6327407a8a1e81532dc45b580b306b2251c2fe8945140a13845b186c101ca35a4054845b094e10440778d6916e2106c06c83190666120a06cca510bee2dac6b48369098e0362077c8bd16e503965b883e916d502ce014840316e635a40598001123e0362059cac501662a3206cca510836086c1148e5881672dc45b584031ad223643c38ac508ee02cc5b8847716d6100c6b488d90f0e2b140e481c70d7e20243ed83eb16422d8a059ca0516422d8c36088090fae1f4c353871f0a95021e7778087158a2a1a043c48516ca02cc5b98ed106b2021c11e8bab06120c645b84087890a010404582c30bf6088c0598b73010e01a405b823c81ab0c6407740b392661a5a053c51515b207da04dcb6502a60b0c2fb866108de11dc6fe80410ae608940db89d301662d42044c54916c1021e045848501f101fe5b2814d19e501de111880313e63bbc1ee8a831989002e01c8d99001501be70a803905e101b66b4854d150d018e6078b70809b3bc45b7843303ed01166c28e5e802b37ac45340038006360c5b940038006005470d8b6a802b000c022801516ca0dec5b5404580de018c0268eb516de01145b38039011637540ae828d1b36000c00a8b65153e36147788359127e2dc4797847300ee37ac17a854916d6385416d806d19160ea4740807f022a2d1c5b18d111256021c0bc8b74810f338c2b088471a022bc41b989d119da314c32985cf09be28841f083f3020a0c5c27986e11b9a17c203fc01516ca000c0318b6b00da2dbc5b88473029e0924612407796de000c078406f96de0054001806316d618243068b6506f60b6c036894f1ac228bc4cf406d86f6025c0838b1e80c7013475a8b6f008a2d9c01c8dd5051a366c00180151b0a2d947788e9f0dda12143428b6b1c2a386c1bd83591e5e360c5a28f6d1a220bbc43e8c8b164a337c031860d0dea37ac2a4884715e222342e78c4d0682137c51085e909da32a45b08d01054d018e778804d0d0a3a7c75a8e15008a0a345b380391baa00546c28b6500062dac1bd835916de12145a28d1105de21f46458b2519be360c7b68f2f1c361bb40318b6f090a01145b380390006366c00a8d8516ca2dac1bd8359168a344467182ef16e238546ea80890831018e44685cf189a137c0368b6f090a01145b380390006366c00a8d8516ca2dac1bd8359009a2d146888ce31e5e2dc470a8dd500c603c2036ca21068217a2031cef116de13b465480890a5d017e1e48d48809b000c00a8b65065a2daa022c01516ca000c54f8b6b1c3608f201fcb6b1c360eda001c00316de35a420e4003800600545b28a9f047900a6561864e80072dbc0018b7106960e52001cb6f16e2124c0018d6911d1000e5b7803f08663c147788e1516ce00e46ea828d002a36145b880c11a220bbc258887d1916366c671848b0bf611cc3d9820708321d5c68a8f2f044600a42d08f7f16ca141475a89d1000611ec18c8a21061a0f847b683de807f38541468b670072375400a8d8516e2030468882ef16de022c2fd847307ee1a6c11180290b423dfc5b2803f16e22dbc04585fb08e60fdc1118d690816050a01fc5051d6a0f94001831901b2102c0514003851a2d9c01c8dd5002a36145b880c11a220bbc43e8c8b1b36338c5b18b6f08e63cbc064803f057a2dbc0458dd5002a2d941638a150eee12044cb8ab708323db474f8ced000500fe680828d16ce00e46ea80151b0a3444177887d1916366c671848b16de3bc46f583730d52167462986550ce2173c26f8a2107c209645bb8d831ed900a61118b6f005211cc5b8402996ce165c0648b6f0bf6022c16a83d91ad200a416582c70d220b7c037862102e2059c268805e80532d9c01c819f16de022c2fd83f707b20b545b580c9002a25cc130820d09e600945b3804b1ad2165c5b7808b002a2d9408c802905be1a44466804503e500a60af8535119a27d2012c087004a05640ad819c80073bc45b7888d00060f7454185a4802b2dc400a8b6f005201dc322864100c61a6c18b848b009a00fc54e807f16ce012c0fe803b007217ec0458cdd0446041413186e102da29a403681290b060b840d581f280ff018c5b3802900720b0c38c407780522dbc0318b6700721a6c2fd847301160fdc76880a700ee035406c82190802116a03bc80518d5018e0318015007e2c0463640639ad200fc00a8a9d0479013601f802916de005454e898b009a2d9c11e8b011ad231b2026c03910b231ac44b403f809a00fc6b4803916ce1a5c00a404d80522dbc5b98ed1032a0c344028282807f00a45b78b730bea085426384c903e100a60148e1b16d500a65b7808b058600fc5b5804d16e6054c19a8b7108e60c341ea83131732175401c826b16ce)))) (q (q (ReplayFast.packedGroup 6 0x2d8a071c0e30022003c20240f9940a09e41398c7b0cf103d64f9856281e3361472f40ef95120d646bb8a8e81c7005c07182bb13b20d1a072caf1002a34bc1cd40e380122d9c00183d10f5903660a982c315221fca04ac08304bd005e0048b67012a005c5448a9d154a1eb45b940b3945e0894312409d8506206419483b4802f2c7c15e801700221012042c36b16c1005e0598c9f012a1a5458f8017010a2dc432086450b6a02744ec8346813b166c5b8893b09260d6415e800916ce00e42da828306521c5c0b68e15051a37546cd809d1a220f4c43e8c8b07ca188c11185491d6a3cbc61c800316e6345c3b38785065e37ac05c801512a633b406c8b731872000c31d8a6900122d9c41880b9121e0bf4206847902c9036606c84271b0a1b546718d011b6e14bc17c867100d6158c510802c810b2dc405980950d2a166c58f82bd12760d640048b67013a2d8a035cf0508f60b02016c00316e63db42d0834105ba04442d68b771efe373437c834c802f2d945b88c9f0166190432280950d2a166c58f82bd12763cbc61c835900122d9c24980e50b6a0a0c194802d002e038c5b985a11eda000c34084931c2a00241468b670072375417d887d19160f945b282c31112361c15e8eb51b36152411185b51a3e0a0c194871714fe05b4688877719c63bbc4d4897513a20e1432a8b610a5e01ac3b1860d1a022db404240e596e224ec5b280b3012a1a542cd8b1f057a0d6400480d90f5a2d9a04eca7f013a2e0a071c0031efe373460f860d0b6a0d3206ccb73092600245b380390006088c2da862305061fdc1948099005a1c5c21286d50262136c4178a690df102ce04a8695128200245b3800307a21cc43128a2f0f5a0bca04acd691859009e5b9800314c6009a043c88d189a27441c2406b807223ac46d88b1063a0a8c0f240558f5e23fc60f40279622307a004c6610012088c04385f71daa2dc406c8477004e002404385f700aa05dc6b480b2804f2d941618aa9169e054c2b980411bfa06dc34680270c46054202ac055017e2d8c562800916e22dac00188df089a3754688848f00d6385400a85491b320f2c6f58847182a036474f878b03660ea43ab808704de3dfc79782231d6a282c342888d0a4a27cc2b1809505a228841f0825916ee0e0c7b78d6907e90366004808716d617dc111862302ee114c0a840959baa31342318eef01b232a2043c08706962dc2043c8a11ad202cc02a8d9900d602fc688848f079606cc2a48deb1baa211c60a83a916e635a41fa8d8719c611143ab8b650082002404386850b423db40018eb519da27445b88f2f012a11dc2bb86451c2a3a7c446823d189a158c2ba82d106820e2c5108739078a0b942f683e7088102ce05f8b630d8201546518b6b11be37ec2d38c9d07ae25e405940d9912e0d245b040bf96e211dc2708b71069501565b880551ad20d2c450405580aa2daa05cc2230c4612a202acd1f001201ac01c86971bf608f41ac857501722dc401c88df00aa0b2c34880c9194502e65b983f51ae22d945b884770aee0e2c33f873907920f1c1e285ed0f92330a02ac2a51416121a004c05500122dac70d8dfb06b207ac5b18303194501665b588df159a250a02ac00316d60f441618b6480132dac1bf86611baa3a7c17f8e1b1bf60d6400183d116ca010456289ad1b0e01ac34280090f5a1eac66a8b73020a0534511841f055601cc78283d71d6a2dc479780590eb611dc64288590b6a124c688838b05060bbc35b83c907de108c1848e1517ce18a477780150ddd00265b5837f0cc2386c6fd800307a22d940208ac5135a02e446f8b7108ee00240018b6b1c360dfc56283d116ca26b46fd83590cc202e45b88c8500d6010423b867f07160f2441783f11dde3cbc6cc86850a92375474f82ff1b0e37ac511841f00e612cc75a875b00b2344424786b719c6211c59284450e5e22347b689f30ac6198c1a08a210bd238540bd400996e63dbc5a7815309460e6400481b70426015474381c281732d8c5b58e1b1bf60d645c240599c3637ec1ac8b848013000c5b583d106fe2d940208e1b158a26b43308153036e225c7778dfb06b20a945a78389071615ac1858059176a18343008605025e18b47978b7116ea00245b282c3008206dc02a80b9038e074428340b996ea00243d68b671ca63a7c17f8e151b32361c4ae81b51bd619846ea86c319161e6c1c88f0509260d2c23b85a50d0a381c75a8b2519be02e405f85d481732dd40048b65008211dc1a58b671ca6200433081b5169e0a2c1ed82130422265414a8963082e23f45b180570d66066c0d0889b064209dc7bf40b3847608e4357406b800601ac0da8b6a81532dc45b1849b01c62d1204ac8a11ad21a5a035cb71069601ac6b488a080d72dac46c80a9175e2d8c04a87210d220b2c3c38ac50d722024293822503ce0ac45b8834b01b2124c11e86950aea1f5c5b2806b0082321410082830dca02e40ef409596e211dc5b588d9147a032434880b301ca0a140008b7108ee2b145438257147a0c640638697044608f42ba80d90f0e0b2c535806b07ea111a035cb7108ee1774322806b175e2d8c1a58b650eca01040a2809503120e2c0db82a10afa085c47e40e596d602cc11e85750d2e19845628a8701522ebc5b1878703a620fc2a5894b1256253413d87dd1b6a0c9c129857c81b3) (q (ReplayFast.packedGroup 6 0x3bbc05c88db0696124c23b86a31a22020c2218021003e3ad47978a3d0192014c2ac8597066e015c422886701d9014e74f82ff0d0a1d6c1a58e150cc2375423580c31efe00242d08d9b17960f4c6c3809b10fa338c7b68c8b1352014a049c00916cd01fe6b488a080eb236c5b88041058611dc041807f0e0e032403a80ec810b007c00c8ed10bf61a741848093010902a6342801f0032337c7778e6481230d4c00a8cb680eb045c09284a480cb019403a861f0662124c214408583620a0a03fc34b08a2124c37e406b8cc20b0c041815312ce273202ac00916ce165c42c8b73002e19841618041169a051404882830c420cac3d787fd09422b72029c975010d014605287a9007215dc23b8041058622846518645018a014443c85ef055a07042ca8cd30b8616ba028c0a50f52124c18b810919a60ca46cf814d0e2e0dc43d54017802600245b38003036a0f4470d8b651b0e0bec3d6888916e6107c00b835900a2005c001800916ce004c1e887ad16e6288c70d811516ca0104561851f012e0eec63a86250d9a0c5c122405180122d9c01c8dd51bd6211c14682f50a92305474f8eb5164a3cbc34282ff0f363db46cd800303d63854688801519c6223429789f301ea01ac6548341144212d42f4864b1dde1102016c49308ee16d45b280410586029401683ef1b3e0a2c1c5838f065215d418b8cd3170d00b65b2807f101a334c0ec81db16a9005e001800916ce0f443d68b731446386c5b2804105862dc423b8a8715122eac18b80170166387200bc00900060f4417d81b516ce00e46ea802d00261eb45b9841f16e20d2c70d8017014a11dc5b28041080e0a2c70a801517ce1a142498f2f1d6a3c1474f82ff1bd6211c14682f50a9230543cd84a9169a18a40a28f7f004e0ca472581e0805b386c6e1401780122d9c3d68b7316ca05343528a88802700245b38003002e24fc016801316ca005c0e881d3156e35a4616402d87a2386c3d68daa8027005c0e881d300122d9c0168013001e089c02a800916ce00b4113800f0026005c0e881d300a209b46b48ab70f590146004802d002e000c0288c1f0c1a060c49f8c630b36014a02acb7304da35a455b87ac80a72d9c01c82c3028a089c133818902d62dc45b388250b4a0c8c249816302ee09c432081fb03e9014600b893f18c6166c31f800916ce00b40c48a6916e201440018017030624fc6318b71092629a42cd800916ce00e401681450312089c161862302d623ec41284db02c6240c14581010bfe0a1c13c81f50b2a17cc08140518172209426d80a5051500b600b80010809009e42c8306802f005c6b48c2c802f005c5b881c70576073c0048b67007237541468d9b0006038c5b98f6d004e168454e890f09fa3ad408a8e1500a62d946c28e3515323cbc6ce8ac1023200b4777835d10fa0f944238c8b010a27440548d1f0e3e03c40708237047e03945b980031efe3734028805481cb039416f831a81cb1a445638e8313f21d341c286f10caa27b442b852e81c3005c054800916ce038c5b984fd16e2000c08a8a9d1b3a347c38f8eb1063502a600b8b71039e071c1a58d2f03d62d8a042ce151baa00542fc8d2f167900b60298b651e5e005c0718b7309fa2dc41a581111b0a00246cd8bcb000604547658d1119c603845108e15051a2d9c01c82f519163ad46ea83d3002a33b40ae82f71d022d8c38f82230a92022c2fd81cf038e046471a8ac11a2e2a7401382bb09260e5463681630246031c32080fb005a02a407a8cc918a6021470a8b67007237546cd89571a020d74072888c810b2c54680808481c32dc40018b73022a3854004828d16ce00e417a8c8b09fa3ad46ea8d9b17963b2c68883d3002a33b40758b7100062dcc08a800916ce13f45e58ecb16c61c7c04585fb1c6a2b041a58a99121e2a7401389b10e06124c63681630c8202a431d8cc9145e28c458a89c713b6280456380e10a1103ae23d814f017211d433840e191ae1a42054c00916ce00e4111810503ca16140b6869101de1c5c16f804b0646330a029c01716e2000c0718b73022a13f415d800916ce216402986951e5e00b451080e101523bba070c0e316e613f400b8b71000604540048b67057602a400b800301c62dcc70a811b09fa3ad4004828d16ce00e46ea812710fa322c4e882d10caa073c0e38a9d01c234bc2a48b61111214bc08c869515821a3c0138d9b175e344407c80eb047e04e44fd8b49025104e65b9890f16ce00e46ea8d9b0a762c545a48d010c7103ae6718d871256232c07541299a0218e207cc00916ce00e46ea8d9b00062aac5b08d1710bd03865d78b628153188c0b184930072088c42c82c31da210743bb824f05062064320816d01c101de7828be710b9014e08d800916ce00e4161801716e2000c0718b73022a2a740e381cf00ee28141118a89194231ec07c835916c61bfc16c8053015101de5b984fd16e2000c00481151c2a0d2c75a828d16ce00e417a8c8b19da057417b8e8116e62a746ce82c31112000c4878b711baa366c111807718a614bc5d78b631a2202943118d0f0e3e338c107882f1b0e1a443ef82fc823700245b380171c2a071c0e780391baa366c08c8127002a211c502875918f6340408d41279b360d7208ccdeb140a31ec5d78b62822b288c039407780ee158a088c017038e28140e78c7b1aea) (ReplayFast.packedGroup 6 0x1fc24980131d3e0bfc70a80551baa2ebc688846b018600246cd83d310fa322c3cd8b6700ce16847bf80691eda328c0648eef0d0a11dc797801f00063ad40528087040e10646718d851b0e00dc6ce89f500be1f7c24a828a806f2a7401b406b95b2021a034c5f71946031c06289d90446028c31140679946019601e8b6b0026031c0628b7313b201542fb834b08ee007c11180b107de150c400830101ba035c4cb831880ab0d2c03f8baf00722d9c5b18bf30192328a005c2b500163752027cdeb00dd012e5b38d9b11120e4a01ec223010100a601e802900ce027a01ec1eb00532dac09f800916ce00a401e835106ae0d54635835915860cf4036402996c604fc0048b6716d6004c561808b0bf6007c2398069180a1aec35a804b11b6069c014805500ca1ea45b9804f12ee38dc06f89cc809f2d8c04580550082075c46d800916ce2b0c52e8a8d153e1a9454d81bb020a0e1c0d68a590576247c2a5402996d604fc5b2806b00522dcc027406b827e2dac5b1806900962d94602894512ee01ac5b9804e80d72d8c0eb88db15861e1424f8a5915020e1a025cb6b158617ec0278b7300d6198476880fd009501ae5b280bb02ed01a63308b6300d22d94768806b027e2dac009866100d22d94045857700820b0c76885fb08e60d6406a830907fa2604215842f044605dc3228d3e80d701ac09f8ac316d600245b387ad16e62a345b28a5d0116015402085fb003e11cc46d81a70f5206ec0d68a87045203146b48449032d01ae07e804b827e00245b38b6b002615dc02082c30cc2022c2fd801f08e6088c2dc85b704c60a6c0d381770c4620bc3228165009605240554069827e17ec0348b6b009d01a65b985051ad205da032c6611da21e940ca8916807b06a401c808b00ca11dc034803d1ad21412034c4e510560a3a032cb651da20b0c03280c71245019603280c51d29019614187af12dd00f600f808b0bf611dc5b983150976019448586db0dfa04dc322864100d213fc09a89d70a3200f469240699ad21ed2033c3591ad219245618a86809f0c541118133003e004c0048ac300ce2d9c6b486450c821eb4282804f06b203fc07e404f8bea198476a8223090a022c485804f026204ec157828b1bb20bac1f184dd1a7e185c0a8404f8bea198476a8315009e19ac1458569127a0612033c0670436102426484c70b963962018c731006101965b880c7045a005a029c5fb1d3900de02085750d4a310c1c5402580122d9c02584931aee0ef471a832916ca009c0a28189060900860018c8b164a337c0108341012100860fb8ad9059d007e00b8b710042385401280131d3e0bfc02980370d0a19846ea8009051a2dcc2d08f7f1eda3614221801f00323c14032875b092606bc43e8c8b164a02a42bc8077073a09645bb8f2f14410086034800916ce02e401b805316ca19840418b730042007c00c85fb0d3a0c240358d69185901ae282834b072a124c450807b080a032411586450d22306416389890eee023c156841502a101a67778053006e009434280131d3e0bfc032875b0012385423b86611baa0a345b985a11efe3db46c289ff08860d2c68081af10fa322c797853106c6021a032c03716e6014c5b28eb50a0a0d2c03f402596e2019403484771ad200dc5b9805316ca00940648ba906b21bf4249406596c62eba012c00900a601a46b4803716ca2dcc282805300d200dc3308b6504460a7c03289110c4223bc5b3806b0182115c22c82cb11f6007c01281710fa218345b98a9f0006020c489837d0bda19043228477059a006464d85971b9601c407680430dba01d402b86b10466001203acb6708fe075416988fc80e304940908071108a23f435e8a0480d7020c1658477197203cc092807110de1b1405e406591be0192034cb7104aa134c41584d11cb208a403c400596e6000c3308a9f08d20012032c48d16cd00de01b8b63017d00de5b8834b194601ac46d80170cc217dc0418b7108ee014c5b280210032032406380c500ca0a64488864508ae0b2c2c28265041a21fc03480ed006e0acc1bb84b70add01960628017018e276446d822518d6325c241845b081e058201bc06b002e004c2fb808316e200dc0a58b71002e01d411485cd00ca396201bc08502a2138c6058c65006e2762042c14b020a089411482351ade000426381611ad222c463d407596e2005c03588db00ea0b2c65180c9018e0314488829880eb052c00b86610bee2dc42c0831901ed01ae00b800901722d9a032c483081e116a029cb71002e014c5b985f708ee01aa029c01716e2010416184770d462d8c0294055819234c2029cb71069601fc23b8a3d019201d43308b710586020c112887b1eda014c03282650c1a015203ac66d16ce02e4650405380a6004c3308b7108ee28f406380851dde3cbc3428e151baa010416186a31a2211ac061843f1d3e27fc2218f7f001216845b38d9b01720f4c03a887d1d6a0f94645808705922bc2029c0130cc22dc423b8a3d018e021477780c909260d2c2328f2f00a61a1470a8dd500820b0c3518d1108d6030c0418e9f05fe110c00f80191e0a15647bf80090b422d9c6cd80b907a6236c43e8c8b0f3634544778225108220fc43d8f6d068209645bb851f14423ad4670807680a72dc41a5807f0126004c3308b7110b2021444482c30082014c5618a8680a7))) (q (q (ReplayFast.packedGroup 6 0x10400782250baa0c24047801f031a159404f839f00f600f431689011696380a00fc01716d5003e01c808b16d616e400783ef003e2dc401c82c31d22032c239836107de0f141e380071b1a2dfa007cb7100822164161802f16d6005c5b88041069636045b8847306c201042b281a3031a00e43938b7310b20b0c0f7817f062e003c3d489c307fd00be017818d03de05fc23885a30db20eb2017c01716d5008e02f89908043005c010854d16e22d8c24d80c1002e0d84290402196e2005c5b180c1004221445b74021804203745b240219a02005c0108e1516c6047c689802316c6130400b40239dde008c1b380f5009d008e330804716e23cbc00b8b7301562d8c24d83650142133c7bf80c10cb221447828f6d1a021c34689846b0e4a38546ea84b110fa322c3ab82c30a92047c1b680d701ba02946f5806d0b3a19cc0538341019a2dc479780a51bd6037406b8b6716e602ac78280231ce201dc0678a211d6a02bc32a802e819b12247978d871b322dcc10382f90582194c5108f0d015e176c3738eb501d60d12023cb710cc20b0c00b836d02a6035c02380df0156015406680030279033609780cd0501011e5b880dd01ae054c00b855f05c60b0c5b1836506c2126c060836d0cb202842da8b67034a2b140238b7106c2151c5ac404781f22d3c0238b7106c203043bd8bd10a62154c5c480e90371011e2aa880b01da051c371828b02e60c8c0798b7116c6030432c8b67093605d410e83c103d2011a079c0f301ee191c5bf40f996e2089422585d481ef2dc424d846d086a043a01bc037045e19d207ac0a516d503ce30c843a81c7131414186a10601018e0318b6e81a7034c5b7408996ca0b0c2af858880db37546808b63023e344c0f1808880232dc4239870116c60d841ca88a3019235a4036400f81160a7c6b68714801b0034007801101c600d2078c15305862d3c04a822517a903be6bd8eb081db17542dc807d0c6e0a0a075cbe31d3d039656180b081c7000c1e840178006005a070c003022901ce0018072807f000c01f40df8006113a056c0030159037600183d081b7000c14940d78006386a06ac00304a1034e00183c2819f000c105402b800600aa066c0030389031600186f48187000c6dd40bf8006183a05ec003075d02ee00186828173000c1d540b380061082058c0030c362dd2057c003074902ae001841e8153000c5a18b74814b000c0da40a380060e8204fc00306e9026e001833e812f000c4c1409380060c42048c0030605023e00182e6810f000c32e40858006091a040c0030a9d01fe00182b880f7000c612407980060aaa03ac003145101c600181ca80df000c0e1406d800606f2035c00302dd01a600189c880cf000c398406580060432030c00308f9017e001810680ab000c50d40538006036a028c0031445012e00180d2807b000c369403780061b3a016c003019900a60018096804b28ac001c00316e1004e75a801280432d8c08f8d13074e271434c8d8680273a7c4b6400b96ca1ea421e400585a2137c5b740038016000c32b85fb1946187c202882b044e0542001c00b005200f45b580130d0a3a7c75a834b00fe001444680031c2a01546ea8baf1a2211ac06180091b360f4c43e8c8b164a27cc7978f7f00423db465180650b421bb407a834104b22ddc51082d108c632a400f808b0bf611dc0d3820701922d9c1118025007a2dac1a58055175e2d8c0058ca3044600a475a80131d3e38546ea8d1108d6030c0048d9b07a621f46458b250d0a001444689f31e5e3dfc0108f6d14e201942d080030dda03d41a0825916ee288423d80c9011617ec23b81a707da102c48e820f041a0b2c488402587fa0c2418c8ed116ca361454f8ce31b3a14bc68782c700a60a2a010cb6b007a002c538864519460314063834b00260154045847712160d3c111842f057e265a002cb6b007a2ebc68880091b360f4c00580551baa2d8c00f8e15004234042a48af100c234a469381dd04461d4409580af000a225c1e640219b360f4c5b28d870095002e1a5807f007a002401e8b6b175e344423580551baa030c0058e1500a20bd464583a900d23db40338ca31dde1a1479780031b360f4c00a8757006e3ad4012882b002616847bf8e9f00d60082012cb67006e029402886231946017c22b86410c8a088c033834b16d600f400f82a90542004c3068165005a1c5c0128a9f06520a2c60180ef063205040ec87b080bf11dc2ee403796ce00dc01e850500cd00de5b2803d16d6007c23b834b00ce00dc328405180ce328c5b5803d069611dc111805f105605a46b4806d1946017c111882b02d2115c033803d000623fc5b5834b003e00240098b67064a0144651805f044620ac0b48d69019200f45b5800916ce0b1c14e80670026191406380c5069a17cc00188ff04ea01a41a58477153e02ec51a863b133e244c18b80d7019e0e3c1e288fd04060a5a028c05116c9017e02a854900d23db40338b6b007a2ebc688846b1baa030c5b1834b08ee3cbc0018e151efe002400985a116ce366c74f83d305fe21f4645879b00fe01bc01e8b6b069601fc0048b6700ce328c0648baf08ee007c001868100be14141748b65006e1242037cf0500da3ad4052805f1e323c6c4f8857104ba2bc4680806080db00245b3801f0a0a2b0c5b28037151d017e01e8b6b0696) (ReplayFast.packedGroup 6 0x647b68b6f1de211cc045800f018e030406480911d1202146888093007e017c05b8deb09f6340475a871b13a214bc0268c530ca60d040028a21002a007c6c287330dce02fc2c3800a802b3cbc5b8800906c2000c000864b09261ca405f400f96de2144004400d802a2dc40008b7316d60024001836d000e2d9c5f980970096003c00680c900c500566ea8b7116d6001c5b38013000638546dc800116e6366420c8015008a02e401f80610076032413e80d28027001c1e7400b96e2002c0014009800e00245b3400b89260a22001cb71000e2d9c004801716de000c42888a30632153405a40039e5e005c7788b6f000e2d9c562800116e616840048b6b01ae008446f8e151eda366415e80251d3e19843428dd50a92022c23883430d3e0f3c54f83390046379451f8d0110fa02c46458eb500260f940268341004e01846f580150d260014510800b0982055c688800316d6001c5b3800900022dcc00b8b6f001611c406b8027153e28fc045825b01861834038810a800701fc00182cb1d0e16cc3ec8c311b0a1ccc33286e70f2a0b5c2d580a28007000c018400b9e5e2dc415e80251c2a19846ea80071b320d0c5b58b67001211c41e7887d1916005c778800116e62b1401088df01ae008c0588013004e018400a8693000a28847b683e5009a0d045b7834b0c96124c42880bf00161432013cb7100022dcc15e800716ce00243308471153e2dac06b8a3f002e2dbc045802111be02f44a180370b6602044d1402596d6035c010800116e6001c5b3850b0c6624fc02f8942802f2dac06b800116e6001c5b380e1002e18cc15e8b7100022dcc5b5849301ba2d9406b80e1000e2d9c004802111be033c285863301261c4c59980570b6a151c0c9809c802f001c5b3800911462dc40008b7316d616d406e8b650586010423b800716ce00247558051158a00842a980ad19e20424166881f0e5500465b5802500022dcc010800716ce149c2668086801f00045b5802516e600840038b6700ea149c266806e801b0314680811c80170324010800716ce237c04d808b010a16ca000cb6b16e2001c5b3800900162d94007872716de003400085b509890006008802716e2003c008800716ce00240058b650e4e2dbc1128b4f002e00b4014805f001a0124015863316e2124c3938b6f02a6157c0108361000e2d9c2a98547163e09a4000806b01da0ccc1458113077d009e5b8800f0b6a002c5b28225169e00a402f800716ce00243938b6f001a054c16180490042237c06d86c111da105c13483eb0322010c1ad80e3072e324200bc00716ce228c004401196e2001c5b3800906c222845b8800716ce00240058b65001e1c9c5b7800d0042237c6b48527002218346fc807300a601bc562863d0a8e016415e8057092616d40734011800e2d9c01080110a4e237c33a800f00162d9406c807d0586054c04a872716de00840038b670012005c5b88493001e002c5b280d900fa0b0c0a98095000e2d9c004872716de003401088df06c20af42d3878305060ecc0468329060203a419d828b0426022200bc06f150201a400081bf0069004646f80c90ce9003e0128021000e2d9c46f80d71d12328a005c00b01ba2dba005c00716ce002425e8b7100160c640038b6710a20022005c00716ce008446f800900162dc42398021000e2d9c46f800906c202ca005c08b043e2b540428850800f001c00b8b6a800f2dc40038b6516d603445b780111146214406385b50a9a002c05a87eb010a090c16f8de880172dc40038b6516d603445b784731b62228c6b48851018e0324008800b16e6163c1b085b51a3e15342a980b50baa0a0c3f582bd02d60504007805f01ca2dc45b784731b62022c3848d0f0c1a017406a400f8cda03bc7588e210515002e5b885b5000e2d940058eaf16d5002e5b883b1018e2142003cb6b002e2dc40078b6f009e3aac0288b6b01a20634161800b0ace2e1c5b88039009e003c5b78b6b0156001c755805106c2159c2af85390dae011c22f400b96e200e4321804f001e2dbc5b5802701c202ac02d849301a2001c294818d0b1e0d840178021058616f40058323084a235436a86e30dca036c082804300f223b40aa403996e20d84450402781ae2daa003c0071ad2228a003cb71013200e42498859001e2dbc0278b6b0156016c00380d11d5601440c68361058603e45a688a1028a2be43218565004e0ca4212843703fe35c4372402f96e200f40178361008211dc2b2838b078a06340278b6b001e2dbc06881bb0de614a404c8027015622843fb8643113d00f65b580d716e200bc01c8b6b001e2dbc0278859058600f414f8083013202ac07c86fe807b2dc401e802f16d6003c5b7804f1d5601445ab8361015601542b386d714d2136c145853d008d01560078b6f005e2dac068800b08e22dc42da802f06c2003c5b7804f16d602ac023854d0871011e5b8832309260e8c0138425025a0c7a01ecb71005e00e45b5800f16de03441b088590abe011c01e800a809f2dc401c8b6b001e2dbc42c8b730152011c5b8836116d6003c5b780d116e6157c42c803d0015011e0788b4f00aa026407c403d965e130c180402f802e2daa00fcb71044a1304045847300420b0c5ab803b003e000403280bb07fd007e0148a8100ce199c628400f96e200e43938b7308e621641618b6b0696)) (q (ReplayFast.packedGroup 2 0xc1b6800716ce2fcc064885100222dba000cdd516d6001406e8b7100022dcc028800906c2000c5b282c31d56002c54e8af9114214fc2a9803280172dc4004800308ee266a002cb711e5e15240068e15000e3664009873b096221f4645875716d62d9c0008b7300060db446f800906c2006c00e88691b72) (ReplayFast.packedGroup 0 0x80d716d500060008b710012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x884040000000000040010000000000000000084a00004a0000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x884040000000000040010000000000000000084a00004a0000020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x884040000000000040010000000000000000084a00004a0000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 55, 58, 77, 79, 82, 87, 156, 170, 218, 226, 231, 235] 0x884040000000000040010000000000000000084a00004a0000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
