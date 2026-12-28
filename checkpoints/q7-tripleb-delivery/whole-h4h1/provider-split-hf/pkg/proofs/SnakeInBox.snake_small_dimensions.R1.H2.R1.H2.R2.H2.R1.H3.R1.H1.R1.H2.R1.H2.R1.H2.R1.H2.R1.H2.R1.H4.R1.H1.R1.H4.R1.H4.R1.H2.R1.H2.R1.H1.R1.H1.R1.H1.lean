import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac3184b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x6704e)) (.fork (leaf 0x1c22844e891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb8569236)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x124898)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc8589310)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021f43a86d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233448851)) (.fork (leaf 0x10216d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x122894)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738e3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c62cc51883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdb5af24a)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61d439863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a2644a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x14622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1458da))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123896)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb4561234)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x5)) (.fork (leaf 0x1822844f899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x12a824)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61bc35863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x16629451883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba56d236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc588af) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023c4778b1)) (.fork (leaf 0x1762744d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c436851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22c454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xca58d240)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2022043f841) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe45c124e)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x10d18f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdf5b736c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd1d9c336)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe9dcc252)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbf57723a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e638c698b3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b1360)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c728e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe6dc638a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1111d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13583a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd5da4246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6565234)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd4254)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x72064)) (.fork (leaf 0x14e29451883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x114a27)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd85a9248)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x120890)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe3dc024e)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239454869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdedb624c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd159b244)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb155b2b4)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1298a2)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11620c05803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11d80a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17a2744d895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb035e)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3986b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd4da2246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5563234)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7)) (.fork (leaf 0x1822844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xecdd2254)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x15629c51883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbc5712e0)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1762744d81b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12581a)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d639c718a3)) (.fork (leaf 0x20220438841) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x128820)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de3ac658ab)) (.fork (leaf 0x11318f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744a88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdfdb836e)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd2d9e33a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb355f2bc)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xeadce252)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e27c4780f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc05792f0)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb2362)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe75c738c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x102a03) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd65a5348)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11b806)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x5702e)) (.fork (leaf 0x1422744c821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61b435863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd7da8248)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x120810)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239464869)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee19c2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12681c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1762bc5588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd0d9a244)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x129822)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422744d895) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xdbdb024a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x130830))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x121892)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1b235c6a8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11f80e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b454831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744681d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x106605262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd45a1246)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12a8a4)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1c629451883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e27c4888f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d42a835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd9dac248)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a626c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x2022043c871) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe45c1380)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11218f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc54831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdfdb824c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1318b2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd259d338)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c718c7)) (.fork (leaf 0x15623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xea5cd252)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbfd782ee)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e638c69873)) (.fork (leaf 0x13a26c4681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb224a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61dc39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa25449815) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xced96242)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac728e3)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee15c1b817)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc758723e)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2b45282d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd5da4346)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6d66234)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5602c)) (.fork (leaf 0x1c22844e899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x79072)) (.fork (leaf 0x15629451883) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb9d6c236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c4578a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c436869) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a452889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe3dc037e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b452825) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdf5b724c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec39833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2644b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd1d9c244)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe95cb252)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12620c09803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d88a)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61d439853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b45588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcdd94242)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe6dc6250)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc658523e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x107607262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd55a3246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5d64234)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x87)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xed5d3254)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xd618c2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62ac51883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbcd722e2)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17627c4d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12589a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0x12622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1288a0)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x12223c46889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e22c457831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123816)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11a804)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x101163) (leaf 0xeb5cf252)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e234466851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba15422815) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744a88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b324a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x122814)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac738e3)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe7dc8250)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea35469895)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba16c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021f43d86d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xe2dbe37a)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d439855) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124818)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb7d68236)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5d03a)) (.fork (leaf 0x1822844e891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xeedd63aa)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce21c4c1e108f1085e74f82171d410e1e1dc8a00870b1cdc2c385b886f319444ff87370ea6161c390437793f625541bc87b513fe0ddc1bec65912850de649f865913fd0dde4fd8737068616e40b68589039d06ce0d989fc86a70b7c1ce419d833a280a164c2c914010d4610b84ae86930f0c50043478c4e28121a1c9fb0e6e19641a1434588e2281a1a1c9fb0a02255433f434193fa0564217826c867f0d8c1af81ec867306b44fe433787ba0cd624c846c866321cc198433386060c140e4419d833a212c198c87703dd0ca6087811103d90c9624d846c8647208c41381ce863f11b417ec2ff05fa07220ceca03108e0674425431d9d823b42139c2731a090c561398d02862709cc680431184e633fa187c27319f9087610e8c1a8613087460c42f1843a305a177c21d18290ba610e8c12845b08b460642e5845a302a170c22d18110b361168c06857f08b4602424d849a2fba15ec24d17d90aee1268bea856f09345f442b5849a2f9a159c00b17bd0aae1388b88854f09c45c342a584e22e12151c27117050a861288b6684c7098c5ab429f84c62d52135c26b169109d61358b46848b2ce413a824516550a7613a8b26853727dc3ca429993ee149a14bc9f70a4905164f88144852b27e405083cb02010a4e17c81c8851f0a44160428d8bea17dc5094287940a1df448988e280ff01fc0e44281820a27e213fcd171a3209ee1498a0084e733e40008cfa84db06a44fe426192e227f40298a0084b72d7c5b0808f8ac6023c501424d97c608245f2422d9802300c0adc63902b627f210fcbf1149a2fca10ecc0f0422304210dc58d13fd03c65e78bcd148e2e8a077cbb701de2ee2005c00b17922edc5dc812f001609bc1388bc901e22de45c48b9b001609c41288bc901e22f2c5d78bb117462e5c5c3827b16ed04be5c68a45171d03c65dc8bb716de28e45b8400b84fe03c41388b8b04de2df41368b6d04c62d74097821d043e08b4126821b00163b3c7668aec8017002c57d421b84362c22126c25b162508b61268b20843f08b4598421d843a2d02097c261169d03c6138826f04a2098c1358b9f17422e345c78b8916f22dec5b78b7116d22d5c5a480f1048a087c5948b2b164a2c640978b1681e32ce45998b3501e209ca13fc27104de09445d98bb5174609e45cd8b8916f609ee5b38b5f14622d8213ccba3171a29045c7427584ea2c540f98b1684eb087c58c42738b9e27e2138cb7f041e2e02137c25104da2daa128c26f04e20944122821f16762cf459a8b2916562c9458c812d162d09c61358b4a84df098c5ac426d84da09ac1308b4c84db098c5ad426b9686000c5a2426396a208045a94261843a094459f421d845a0874597422d849a08b458f424d84b60934588425b84b609847668ecb15d509860058af884b7086c5834251843a0914596421d845a087458e422d849a08b4587424d849a09447658ec915d109460058af6849b086c5824245843a087c58d421d845a0874586422d845a09147648ec715cd09160058af4845b086c581421f843a2c2c10f822d1d8a3b0c571422d80162bc210fc21b15fd087610e821f1d8e3b14572421f80162bca10ecb01043727d457e400b93e22bba004c0091522002a10cc009151e002a10bc009151a002a10ac0091516002a109c009150a002a003c00914ce002a002c0051446001a108c0051442001a107c005143e001a001c005143a001a000c0011436000a104c0011432000a100c001142e000a0f9c001142a000a0f7c9f713e6283a0f6c9f513e228320e7c9f313ee282a0e4c9f113ea28220e3c9eb0015070e458800a838322bc00541a78f4e001a0d2c7a5000d068e3d18006833b1e84003419b8f3e001a0cac76d0005064e3b38002831b1d8c005418b8c92001a0c4c647000d05ee322800682f31844001416d8c16000a0b5c609000505a62bd800682cf15dc00341658a9a000a0b1c547000505862a1800282bf14f4003415d8a72001a0a5c537000d04fe29a8006827314cc00341358a62001a099c52f000d04c62758002825f13a4001412d89ce000a095c00709ca0012094c00709c60012093c00709c20012092c00709be0012090c00709ba001208fc00709b6001208ec00309b2000208ac00309ae0002089c00309aa0002083c00309a6000207fc003099e000207ec009099a002a079c0090996002a071c0090992002a070c445001103761eb800881b70a8c00240d9853e0012067c29d000902f614c8004816f0a5c00240b5852a0012059c273000102c61388000815f09bc00040ad84da0002055c26b000102a60b48004814f059400240a582c20012049c15f0009024609a800080ff04cc000407d8262000203cc129000101de05b800480eb02d4002407381660012038c0b1000901b6057800480d702b4002406981560012033c0a900090196053800480c70294002406180f2000202fc0770001017603a800080b701b4002405580d60012021c0670009010603280048067018c002403180c20012017c05f000900b60198000805700c40004029805e0002013c02d000100960158000804700a40004021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e00080150005003600080110005) (ReplayFast.packedGroup 6 0x137e4738a04843308644f442cb85962802160c2c11401002600489ee89bb1c944ff44db91ba2812081c10313f1040608089f888df11bc50344d98bbe27e226bc2010a9d13562f189f889a717644fc44d18bc227e2267c5db13f1131e39389fe896717744fc42bb8e4227fa152c71d13fd09ae00484c6825f28144b184310799030615d80c117ae03c45e68bcf17b217bc5dc8bbd174e09ac5c6821b171d030625982a517722edc09782a5176e12cc060826b17522e44151846104b60a7c13a8487053a2c8c5138b24825f2e8c5d3812f04d503065c680c1171d106e6dd841b1b7913364ff871f156e1c8a0c8c19113f5132e06480c7039113264fe817d02a609b21e0c501078113164fe814d036e06ca261cc530d523152260c887111a284a162ca0105820b14141805503d912fe4b884bd92862b3c49d4487890e2cda152c2a51781119e2338e948973119c74944b3854a2f0a12dc25b16c511862308b72895f06fc35789fc895b259c4a144ab81420974115443b94061e0444d8846884f10ec2138a10894b39bc4b98e708353080417681a8893f328c3858ca4893b36ec43c8dbc89231ab40ed81ef000a07b2246ccdf04ce3372245ccb11966328c6528c9714ca323a244c88914250f161ca8a3f073d0ece3a9871c836306c44fe437f90ea21c4509436190520cd619a8a06868f0284251822a858f08e411942b387460ecc1cf42a78caa19740e7426793fe0a9c133875713f90a9e3ad89f885430f14503427993fa18dc01b4271828600e2137c14b02be1f42128c37f10f2280a126c2c7140108b6336866f039d087e0f984ee8287050c1a389fa821727e41408a37021508761b0835d142103be6b582dd1ad9002e10f8489043a08b41318bff049a0a9c150800b04a209bc1388bdf179a2f845c6827901de2e3c5e7859316c103be5b38b7b01de2e3c5c68bcf179a2dbc5b880ed0b8a27e2077cb8916ee2e1c5ce8baf01de2f12150c2a1172e0acc0788baa854f0acc07882a7175e2f1c0058be08913118c614421f987a30ec2448c2b043e30b2244c26317f60b9418482bd88c6309a131c2bd09120a945e38263054e2ec2244cbdd054a2f045db8bb917b62f3c5248bcc854b098c5d68bab04f209ae1228b9284c709141508b98848b0a94244848b04c609ac24382448917096c5b2448988c22dd2243ca010912121c4fc8b350a362cca244c9fd166a01645994487966600cc59a448599d6001c67644799a4a00146934473940234cc1588d3488d737d41e38df688d339944ab8e6688cf3a442188e8e88cb3ac410c8eb285573ae40048eba854f0a845ce82ab08c209bc5bc42a1854e119412d82a088cb11845bb4463983a27fc3388c1e88c32dbc0518b70835b2f345e786030bfa07ba0d4c08500f5024e4fe81a9012606b222fc8971126284a22ec1a703dd116e2c18585039d11664a7894088af28144718ac711c911564228a0288a70294227c09903d90e260a8838885eb36ec6de8365111e280a149c2f50525112649e8ab91289111e2398a06888b0d3c05e83548873230446181ce886f1a044fd44338cb627fa218c485140d059e4fc85dd02ce10be2f481ee885b1cec12989fa84b3284412c8239046110ae51981fc884b08ec0a081fe8847077c03d4421902e20840f743ff9406212c563884c82cf27e42ee81670bb10f564238a02879b237c5024389847608ca052c22b046202941c3c23d03d90dde2ff8601142505b648a8911121e244c0f785f90bf6284a02bce45122e391a021c88b112207ba020ca0303de154c198884c8077253c3da893c807307e451781fc806f1a6c4fe403380ae2802012c49b0711008e2ab85b8804327f450083d5086a0e3c16081a9016e024c0f6401f8046009400f802103e600dc01d8041008600e44fd83ff00660de44fd8a07097625544ff87370b0e19641a1871f0e420f3419c8973127e1ed4500819507720dda019c3ff007207cc0b68033140e12ec4fd865112aa27fc39b875706861c84392816b0b12073c3da8971127d00ce019801f00420a041c3441f9d2e129c74c441d8e6e1c7a20dc88310fe07ba0d7ca4f035d0ffe010802507fe281c17b83948833233446581ce882f1ed43e94415858a2802207cc5918dd102e65182411949042608489f8880f27fc3278726880b213c501419582c205ac0e74193832606543e944018c3a184a1ffc3b914010ff673c82151cf50d966dd83651b790fbe7228e47123e24840f743ed85c611c21f5c2e308e504164fc8a3502090f861cc8a7707290f6e6c78da287af380c1098e0487a33a6c1e8416d870e00e40218025003e07cc1eb83db13fe27ec4aa89fd0e6e19641a18a01058a110c49f89430f6a05b40e7858902c21c7a1edc3db00720f5c5038387006e010c01d8025003e00840f9837687bf22dc502437793fa29fc500839d058a110c450837687b7281c1c3802500420bdc1ca43d7940e12ec0128387140e00841eb43d985ee0e521ebc2f707290f5650084350589085e10b8ea487a3085c75143cf9222243c50943cd8eb627fa1e3c3cd14010f1623b8a5f08d9068e0d181a70fa10f0639b85870b7505ee4fd87370cb205ea1dfc785140905ee4fd868102f619fa1ddc3b914010ed62c1854e876318840f743af89060eb60f0847287431b043094391890611ca1c7c9fd086a)) (q (ReplayFast.packedGroup 6 0x155426b4189879a062426f461589aa2a842594613929e1e040aec7d302ba1f6a308c4fd0bd216fa307ca05129e22dc2ed460d890611ba305ca030f02272c1ea46098a02258c3e94607913214042b0873f0b71181625181590955180e0af815d0b75176e50285c70bb5031624d846c8187030c06281c88c0308bc52782308bff252c4a245fb940e126c1d745f9940e10c40f084468bef0a9455984f0843f13dc10f45f5885a13c22f2c23b029a08d227dc16d0b8e13ec23a45e3940a284c1e7895b09c9178632b8653039d160e09e8155026d0be617c80c30b05177e11e8099045d100632984008bbb157c2f385bc8bb7281426f84e30efa188c0f745d9917622f40e745cf8eee13d22e3c913122a07ba2e2c26709e108d61198a3b046906be4fe81af067116be12b825f142100f601e80c502e600d21d7c3af140d16ae0f581e90391168e13382a48b331d2c39584f08b2f06dc0dd833e8b2b05dc152459387ca0f8c0e4418f831e29540c8458d836e06ec0f64583813e02041bb45818b1e135a2bfcdc91b960d946d78d911b3515f67128e368623385c6f583108af737046ea4579853e36c229acd971b61149e6cb8daa8a4b35c46c345239a8a356a242cd451ac111ce24284728a3f32a465e451d9952330a28cc47d1925145e63f8c928a2b31fc64c446388c631ba15ac2b51895144e6188c4a891b0ad4622447998623112187c2cd0a4e375a166c2cd0a4a370a166c29f0a4636b214fc29f0a3e366214fc27f0a3a362213fc27f091a35ca13fc27f08f2357213fc27f053e0b341878d0e84ff09fc6a3429f8a260a7c28c8cd48a27143c28b8cbe8a1f122428a8caa891311f42898c9488fb11f42878c8088fb118c2448c7084b3297c240847d04b1118e174846318b50ba615a82e9188d0ad615f82b51865124635581d509210e8632f88bd041218cc30f83a08953261431e446993be20e2233c9df0f2d11964f386b8828f12a40a34245848a14d213ac245177a09d42348bd4857f091415f8465177d0ff61fe84668a630ff4298452d8a5a14c22bbce431ca915d67208e548ad7390c72945659c82394a2b1ce1f1c65156e70f8e308aa7378418a45519b72373a2a7cdb71b9d15366dc8dcc8a9736dc6e645499b1e36922a3cd671af915166b48d7e8a870bc46a84273999209ca2a0cccb04e514fe6508cb48a7b327c65a453b994232da29ccc771915002e0058c668a6f002c6324535977a0afa122c535048a2e5229acb9117510aae75482aa86133a9c15542e59d523ab215ecea71d5903060608c4e853b0304626400b8182002c6284263853a30d2060c535057a0c2417280c104c62ff229ac29d187114ce14e8c3685573aac15542179d3a085a233ce8d08cd14c6745846689733a2425c452f9d0e12e21fece6307f914b673083fc890f397c243446b9cba121a230ce5908c10c566f98314862737c418943d79bde0f5c2358dfc87af0f5c70545279b7e14966d485239b2a147e6c2851d9ade12366ac847984fe350a178cd1505e10bbe68982ee85c3344417044739a1a0b3213fc30f08e611e4685827f1a3511e623c8d2888e711cc69b427399b609ca15bccd9056d0a8e66b82a2890b334c14f430f8a320c3c2428cd1091a3382242c48519dd146665d8517994e1456648851398fa143e636848998ae118e62182e9856a30ba15fcbd304e90ad6234846305d20afc5fa8bd10569118e2318c2088d32eec232cb911749096e592825a863b2c8c12d42ab863a0aac2328eb685570aac75f431d863a11a42328eb488d30aac75e43fd87fa39dc2348e6c87fb0ff47404487890e39d42348e6a890f0ff473f446188c239cc2348e6888c30ff473e4315862a11ac700431587ae383a189c31308d637fa189c3d71c190c46188846b1bf50c461eb8e0885e30bc4188827f1a450c4623c8d3085e311cc69f42ef85de0bc413f8d2085e311e469742ef88e634f2170c2e105de09fc68f42ef88f234b2170c4731a750b3616682e104fe3472170c4791a550b362398d3884e709cc166848d19d10b362428cf6856f0c5415b848d19cd0ade2428cf485470c4c151848d19c90a8e2428cf2853f0c4414f848d19c50a7e2428cf0853b0a7417880c117f20b8214ec463184909d613a82ef059a0adc5fb427588c6308a12dc2a308c2096c14f8275053a121a1a4c7b906920e5218fca07092e0c7a211c2010136108a17acdbb1b7a0bd4244450d8402154c2a7407b8402020403d443f928610fc5004509840202ec04d807a885708ec0a0842b08491006104840086ef0804211416d921e24441bb816c8047162401143b584020ed2283c2670eb90c06503830106490cde19b8a068a072f3c2f78bcc88eb16ec54f85c088e3281c23a8a7f08e1041608281088173083c05c44ff88ea281a236c46d140d11de23b8a06800f001c3b244f98d4227f2193c327140513d60008770842b08544c544f391c22812278c72313fd13be38f89fe89db213450144eb9092280a274c15b13ee18ea13bc00104ed0cbe4258a028427084c45a4137841204da195c32b14050cb61978a0283e70cb4501403583e600d20b7c21102dd112e10a844a835706ac4fe4199833227ea037c00300dd063e0c789fa832f065c4fd44e78412184a134c00704d10b0e1618a0089cb238c50244e391ca2812270c67f13f5) (ReplayFast.packedGroup 6 0x28023b9c6650e4d07d6046824f03ee29740fa44f3940a13cc56284e28b23163c2c881ce8e8b280402983c305811cfe0de81b9142102e62ab84d680d707b41c3808b00c701ac038806301711b26616851313f6317462f865b187e11e2363c74f0b0e136202ccdc51b8e12746d385268067016401989f88d8b023c2e046798c6e25c4480459984c209b2275c77f09d50cb650181f314660cb229fc74f054914ee29f853b1946329464d8a65191d05a62dd81690b71160e218871e8ac70034008829305120ee41a7455b9ad6207c6b64315862a158a170c3150ab50a8e15182e0853b0a7463045818182318a2b1c6c50ac50dc63628e2e861f0dc46e08dda85e30c44322825b063a0c3a177c2ef0c8a0bc46a9444385de353a1ebc2ef1a990dc61eb86c88627377c189425392e2110c4fe405b84a61d144fd402180b60082186c1150e7d059e2c38370815b04840b340ab815a02ac18683588967161c3a585eb0965031650386c7018915662cc89fe8a231b0c2ac8580865f05c42c141a58f6e14420cdc32f140501160cd8a03034a19e402245f78bee27fa289c5330a251dc63c0894f0fa51dbe6ee83128b0b187c27345118a2216123b6c9c904311dae3c4827903dd18263c086088aa7154c2ad451b85ae1d24508418585d2118c207865b187d016602c851b13f9051e0a3818480c7018c03381fa8ed337143b3c6c91bb20f5a2f7c01b00260e1c04a8600823304642f789f880e301c403b81fa80d701ac03981fa8ecb16f454985be8ec7196439b87290ec31b3c36681ce8ebb2f3c5e681190d6627e2358ca051c4238a471f85770a5a085c34883d10a5e1ac4235475b8e9e27e23abc9c5043110b64ff842d0eab0aec55f84ee8e9335ac16d8d6c8e7f10e43bc84f485af35b46b582d714010b6e16d8a008af715ec188473b8f8635b239ac9ff09e21334133874f13fa27e4029810289ff281c2378a7d09fd1c9e4ff82a5154a1372158c2b114011c9606d81ec80db07dc03681fc8e47325c65646af93f61404357463b88d61b1431d47218da616321c3c23b070d1c7e503849903c211c20ecca01049a29a420a41d783ae0764508471d9bba38f4189871b8d8a38b2387c73512be0862386c0e901ca07da385c08f03f11c262af81ee8e0f040451e81028c9f1e3c32747018e022812382c0a106a9016e50089fd009610d420a805b071d1c0e39985610b71000e00181ec8e0313cc55484de8de7000c1b781ec827704ec11d80388ddb1e3c27a422f846628d411746eb827a093c0fb425584aa07da36cc25d04d91b5e26684f104ce06ca36ac0a102051b4e14080650201076e44c88a114060b7c1cf41d598a631540ea81db03d91b461e580a1069d10be2f3842e814f07dc05381fa80b30164500469b89060c9a349c21103dd18a644a889f142513ae501867909d5098e18e8c4113fa27ec616865b04c6312462e44a5894a18a22a9c6930aa50c4634d869306211186252846087af1a4c1eb4533863a14ca239c64508e50b8632282e085df191417745438c8a150a14ec31d05391b2e18e8262856b096c18e82b481830c74060429f84b6191418e829f1b55146618e825b0a31122618e825b091109fe12d831d0c8a09fc6c3448d84b60c74246450f84b60c742878cbc88c70c7412d846285d30c7412d82e8857f0c7412d82be81e30c7412d80f088fb0c7412d847d193114e600585388af30c74322825b0af114b6252852c87fb12941fe4531894a14c2243c4a5090d11ae252846a8ac71a6c2b1455b8d36156a189c69306250c563498de306291b2634d8e1a8d8b1a6c70e46bf8b12162c0e74157913e086209bc157026d0dc6399837087670ecc4ff466982b208ca2c2c5850cd2087a35cc40b1961059e4fc81250a16059a1b8c7530cca1ca2197c4eb15860cba1b4c36906e228421d6ca0709360eb2359cbcf0bde2f32122ca031b260d9412246b180ae393a357c73f09c11aa612d831d05d2103c23184c318811a9e043823d03fd1a966ab8d7b0d47357c350cd411a910d4e1d483528d3f35dc6a085228d1b085c29783d10d2114de4a7894480170c7429b869f187e1a74346800a8d3f0a74005469d8cb630aa34dce11119e384a18ecbf102862fca12dc25b0a0a0c72349cde711423792348ceaf05551a3613180c08d0f130c616468391221152340c29107720d6231ec63d13f9134e26c813509a519fe047856103e519f62f484fd0c222a742dd467b8bd617b4509456993f2179c2b484d48cf32a7c2024045834a066c275401f803e011401a43b58ada0ed213bc28b04ed17ce2f985f1142519de15683c587720f1233ac2d303d919ce10181fa8ce338e4725466398a6073462a42758986310423c42459b3636bc6e240f1848a03c413a46619a92357a32ecc530d66315232dcc53037e315232bcdbb06ea36f232ac4a305220d3c541835a89f327f43178909031613e2329c9f90142040213cc27913f9194663d8c828c9f09ec1ac40439b76010c6de464d92aa24f2325c781129e0622324c2af05520722323cd931b35191668383bf1a11112e3c088e884f318dc4b88279027213e20e5c1cb0895190e6d98dc88c830f0c4fc463f80a200f231ec97104f118ee71686399c7a393a319c3c3078918c612881ec8c5314b423582170a5e0af41e883088c4f0e6c53783968c47))) (q (q (ReplayFast.packedGroup 6 0x27e2427c49f191d1f863f08472909b253c3d2484b8332050c1e647078e0e27e2134c26913f1212612e81008e0f028412e8706908f0dc471e47e1900e147a35ec6bd0fc1211661689fb13fa310432d88169083210405f875a878b0ac41e28a009083086c1524839881632b241ac439128920ce3db8760858f36ec6de836b06e62842150ca07092e0a8212bc257058d1f8e26587e29063331415b43bb87760f62417ce45122e391a416c6bb0e6613c2415c22d10531d843a78726904b164c38f48218e9a1d84393481f845a10e44a147ab98ba1fb2149c2930f550bfe2b381fa813b0bfc04e481d8ede371438d87670d610fb624183ec8923124462a409f85fe027a40dcd750fe10a5612e829490330a342e3481788f2103a40ac2b110270bdc1e248119b7636f4355837306d6075a04ec09d069d0ed636783b483bb0774407c153095520360fc8a4b03f5202e2078c84901318042228386900f103c28b480585be200e19f83588ab735ac6b6855b1036284a026cdbb1b7a195c026480188c21ffe25c83d08ffb352c6af404d912201323fdc5170f8d08166ba87f11b35080e1018205069d0b4e6b582d31ad91a0e34187f08ff31e043d4450b98a631540ea820f0a151fd64ff87738e9a1dca227c71b1d0a1fd21acc35906aa0a0c22742a399820a8a3fbcdb30aa215fc2a9876f0aca1c6c3face3d1c9e11ac34647f3916e14da31cc0c7013a0402252c5650e3618e4252441f9c8a245c72340599b3a36bc02c841f1b891f8631a85848c5b1f8450246178c2e18b427347e19396183a134c0a10e0d092e12582688a2315bc28847d38ea60ecc55d82ba8eeb1e044a789cb0799149629185248ed71dd4376467993ba27f43b586788f731c1c4fc44538bca114a192c2f7064911d621784748f0f1e0422a477f8d9e15c2190c9cf14250c2e185832108ed1a4661f869113f91d9622280a48ae315c405c44c780b6131a348c48d0d210e7e2c3839e8de705840e7460b8ac2182a356c8990f021f4a355c65703da1a7e6dd836f1b791a46207868703091a0e6ab8d4b1abe1a7a004c8a900111916107858c8c1b36ec6de86570de6010a1dac557076913ae502877f0f990676275819c8b03157c341450b8d561ab40f742479946091c65240ad885e02b42858aa109a90a8617b82a08a5f281c175860c895f083c0f741918eca16fc282819084b715ec12d841f86ca364218ec52f07a10c4617b8676842b12bc10a42f1883e1a420c2c7e10f720612166c7870f721f84178425b8f0e1ee43f085810622191412d831d059a3752358c41f0d611aa63f087b90d51129620f84a48a4b1e1c29245498f0e15221edc78707b50ad63dc82b4853f1e1c3dc87e10b020a7a28cc7b90fc21462244c7b90fc21222246c7b90919143e3dc87e10a1d118e3dc87e108c50ba63dc82e881e31ee4078440f8fc2103a23ec7e10f7211f229cc7e10a71002e3f0800b18ee32322bcc7870fc21ee42c08578842f107c10b43d1883e0f423f8c7871b151fbe3f08c748fdb1f8463947eb8f0e36323f4c8990a0a16e2305c8990c1511de503847714c211ba1cfc9f907860e521cbc39714860e7a317c62f122a1e8a3f3c9dd0cf11f9626583948fc70ef41ec427f8fc21e1c3dc8d5704fd1a3620f85310d1905ae0b58179079919064a886591279147628e82a28b83255c49e448b80ea015439243c9879209aa1f0cc9d091509be2de8a950b81092610d85870c820f820afc26f02be2b3c3ec42478492091c0f6466b8cd605dc4fe47e198d2078c63546b9991e326c35c47df8236040a3eec28903911f5638d8e3c8f9f199425f47cd940a244c26f47c78a3e11ca1abc35714760d623e2cc7b0816320c3914399878602fc1cc47c3878602fc1ce47bf893612aa076c7b901ea03b45dc8bcd05d11ef6450839e8f771ee44fc8bb70d660ba215fc2bf0f732e3410d8b8e8f33321464b879887d7126c1f547b387ae358a3d8ca031132158422a439b875202fc1cd47af8f6a1edc0e747ad89360b8c241834515120eba3d5c1c9013f027c1a747a9940a253c26f47a78d821b0c0e742bf857e03c43598bb88f4b25c445b894089cf19b427347a3920e2b2c48447a182860f32026c36f11160132349c29109461b42266c9ff0e6613322a0c2a3195a3302054c0a903d911fe03e822a8547160415142f18b020bc2239c58108e50ade2c082b688f716042a042738b0209ca13fc58104fd013634981ec806b0324026803480bf11ec23f873e80bb017402f822a8f3f05641fd406180ba01841a7479d86b201a41a74729913214042dc41e78b0e1ccc394407b83ce0bfc04e807a8d23366c6da85510aa6159429682170d220f44297846b1c9e38f438d876f1b9215fc3cdc49d1b4d1946658848b093e194235acc530d6a31523ccc40b19591e5e4808ad912051e566b58d6d01de19d2396c72d0e72284a0ceca030e120672275ca0310e613aa2b3c23f04722842286c1950b7108be2b3850c82a308ec0a8822e8f2728041658a2b04991e466b584211ad91e3e500843d00a60b023c6c0a1077a0d3a3bdc77b110a13b22c0cccf00b63332060c58101821e2c62440c1818231823c5cc5318aa310452d8c3e8f0f360c17d8d8084a7094c500421f8b16087a3c2ca050c4a1e0426d8ad907991e0e500828306b2036c164477985a6) (ReplayFast.packedGroup 6 0x1eac23c840f107231ec244840b0a390096156802489c7138c50245e189320d1221bc501086d11d625d863285bb0b7433a44218646220a1e6c415016e0b021d8c2670d1d0c265028951116e187a180c3db0a9507e60f08600832725843ab418b84f624120b4ca050c3a22f41e6404583c2123c11f8230804b281c01289f9079620fc44c8a050a0210d402982c105121cdc011860909760bdc4534025940e20fc2c386070e6e226450289630f0214043e8860302d210d40f08025119e0ec42e388d70862115c23a8421028600140ec81f900960e1a012c83f0b0e07840c98a0512c61e0444c85010fa21cdc25d86590612062c23a80250089064e2c388990e6e14040118a0512c61e040c987850bc2062c23a81a30e02233c25d830091b305340f6483f940e12ec41f42d5870e0b542b3483f9026281a310c65d0d6a07ba30fca050c42245422b42d384be124a077c81b0c3e0b4c07782470f8d20f612e84c88c1322643044785907e20f41c244e393961e12142c28503d90ec650285c709c613ac1d844758e6e11d23c2ca0512c61e12250c3b900a6028412e84cb02190f2625083c880c70e1c03181ec90e738d417844cf89a22a9c26743418e6e21ca091c3870246159a0fcc03903f2023c394417d82fa0724028834090e71afc27741c5838a07b2342c4cb0739062e0c58a0489b725b422f418b8c42136c0c5868482ff21cc080417d82fe05f2347c15b0d1e09b212ac73104a908de0a68236865f079419748c593f2014c12e88c48c670ab431948d7940a188448a84e4810f1d8429f4063810e018a46ac3cd032a0f52469c0d9070d23460f0849b0689206648789111031124e24983c8919b272c27f48c989320564115479f89321e7a334c4990cd1231e39887a709dd1c8e6418723054509d628987ab04ea1fb205ac0b5019e0b0a462c9f9079609a245fc9f900a6126c14a80a10ac6132a3f2c3c30fc905f60be81c887f30fe471a48b989de2a9c26e48b5995a0ada42bc7b7045a215a3fbca051c42015c3fb48b381e214845dc48b192162abc48348af89fa17a42dd46cd8b161b32456c5870d8d01c603881ec915713f42dd48a995a61ec224fcd790a910a7e3e3849f10bd096e14f825a914f1ebc1a4820909951dee3ca820f0f21116671087ef1b66153c2a9877a85571ebc22c4277855209da10bc2170555042604b81088e0b1c142e340ad824202b20ebc36f03ad0c4e6e283129103256448784de90ab0164189480f8e5e16f23ffc4431ac517c62f881ee8a1321543c841eb83d614223b2c55f11011c162af887710a1009624182e30049187e6a58d4110e1176624d870489ff073c2ec861f07990c2621884fe83d3126c0f4880e857b0af4184470384ba02841de8764813f126c04f43ab8aae0f5217fc3ab01ca0bfa366c89909ee1c0a315c52f150e0e421fcc3f907e611b230cca8708dd15f6078847889cf35e43f7439185d60e421bac483011a07ea1b5c8c30d9a186431584e683af0dd41b581d688c338ac71c8e5108d60ff410b82ab0ffe11847268e210af922966a088708fef20b43fb483998f6320c28a883890eb36d46e44871890a1fc46ab852287a3392c1e8485f98f6122420587c68ee71aec3b9481d89061c7a3bfc5890efd12462488c528fd7391448b8e468ef7366c40e4277860609da30bc8cd0d82185a23dca0311261dea177c47b05dd09ce13982ee8a8711ec2a142e584e6150a10bc21705c90af610b82bc8a931fac2a4482d8fd636823f7c7eb1b3d0a7614e87ee818303043f742b7998e0ada3f6cc5f0fd914fe29f89fe904320844ff4829905227fa1cfc21b073d1f4e43889fe8f5b20b44ff46398c7227e21f6c3ed140d1b1e41689fe8ae3209c2b846bd8fa627fa31ac7ad140d0fae1f58a068c171b1c4fc430d820e0c32290c87513fd057e45e86bc8297182c50140bb8296057a03dc0bb00f512ce25989f888031b3445e8635080105160a18144853300cc14c429780660a5a28fc03313ee148214dc27b0535016602c8244826f217c09b44738a3e11ca441c41911050e6e175839a83eb120c0fa40818102142227cc9dd09f122760a1888c887710c421d8a048c4f0bac1d486268eb702fc3ad84f0912f132c080421382da084c1e7488f82da171c2af826e884702142114757913a1d5a2dcce850b7122160b981710391143e2878472903b37246d7881c873329fc1cc484f9ac635e23ccc73d0e5e0f3a119c22b00ce08ca385c84f0f3116e66da8dc90ede0c5444241259116016c525870b0b7102b64fc812501592236502894f0f020f323ecc7d9159e1f42445c42b090601aa33cc49b08a513e627c8678910b38d45028e2100ae1292441c7af0ed6073a3a0c89912a61d02440c87709d91db620785148a3f1464205851e8e831d043b6487f80ae0bc2436c86d10d61e5a131c2630fd919561dc86548d931b243f6487b89ba2a9c27747f19aee1fc241ac94f0cda19bc3d7883490eb161c3a7882c90e7099c26e48718b0e1f4a427c84f195916fe4fe8c410cb609fa22dc42f08b616fa431c43107a912e65e7811b17990f461fe8461042e12e417283d1055502761e5809c90bf050c27141d783ae07b242ec74b09e1216e32488128b231ccc35f84ee8a7f164429f4857883212f21ddc2b107752156108879490a719ec1374295852a)) (q (ReplayFast.packedGroup 6 0x2a241a2406b8026006c035427d84fa145a2d3c5a711f5008e28087370c12008c3d748fb893623ea249c441092523f604c802b046123ee171880291f3169c4fe48f78cca25c44a3477d940a1df43e6431f940a22643c085dd115e06240f7400d8022003450383e3063d106e20d8630865f0f9419745458a8a355c6b148f58d92108217ec3cb01420a2417e4479857e11e2479c2eb11c523b60ac859e91d7037c08548e7896212dc50847b980a60f0c3dc478d85ee1e3236cc9fd02b21b62390ca050efa244c46d419f833e1c82472cc490f55236e46d8a04864b12ec19248e38c9207aa35ac28314010b4e25b82d2886f241456f890280ef27fc3a784f080cf326c658406192aa10da013ca010522125c03080268057019c03b8354804f0f942c9802b004e0b022f8c2ad0be1053e35a814e80ff0b7c03f4149829206ca2e1c5610b85238601982b105220ee421e82c0919310bc2ae41db855a076a44ec5c711610df64a8837c8f1f281445b85c703de1df43d445a7829a06dc25740a9864a281a017c159005e19a4464806701511576399855c85172804145878e8b3f22744fe44e189c227ea1ffc5a70b3e0ffa44ec43d04d91d8e2e387a286f736ec1bd8dbc8b83233c20185c083ff1d3c3b141fb83f607fc218889c8be30ac43f944df84a625c4017426b888209aa269c9f9140a13ac26f8189079e1d2c26985f109b122065018d931101237e5008d570f2a151a427ca011aae1e5442748dd93f217b445184d891b7137c55584e48a3b171c48245198a32102c28e415f8cda057a30ac61513f100264ed875912da0022307ca050bce17a433d89c30c1d166612985988c5f25c43174805877220121c2c501070900ae059802b0391063e282818e8fbf19944b8893a8abb1574137404793f2011c3ef48d99c6a146a424c9fd037621220edc3b903b5138628084e091af13dc3b8464589fa14140f786451095076612981d8883b27fc32c841c86c7280c04483628aef15dc23048b382a61efa422c8b31089180e422860291a3245c3d448c785c60cfc1ad465d91960bca257c9fd036228b40d9414f8cba12bc0e240a98152053c0f648bd808e042a45dca0107960a443c748b991e238d2456c66b04a62ae4303406580ca1802440cd9b0a3520f63b383651b8918665038619088d1a3e4fc849b0142097422281030d1e07b2253c4a7092e1e5a10cc899138a257c39e82188cf3078433c483782b61efa149c4a305250a8650383dd09760a8240ec55504dd1fee41e87da8d53126c1ac401f803e072213ec2bf04f90616354818513f51ade2c3855f1132179c219c5010e6e170a14ec29d18a603043658c2d1856296462a41bf93fa27ec0df86b6830727ec219818285cf280c173883685ff0e9417f404f809e280227fc7fb13f905f60be89fc88c713fc502440f88c6103a077c0ef14010d061a089fe8eb7086c3ad42a7823a0a9a10fc0ff043d07564ff874b03a901a600d80688c0f181c4fe4237917608da3bfc8d1140d0e461c88a068c5718ac5034773910228123b2c76514051dae3b989fe8877120c21d4755903a281a179c8230ed50a9615289fe81070bcc04146678562199a2e9c2670ba5133e26789f88e871d544ff463f855e18fa0c9c7430325077e45c89fe8103077c040427787c609da364c8270efd144641385108c6318c46dd427584ea1b22407c01d003207122f5c5eb101d17fe4b385fe832316f402d81908de7011c088810c80ff0cfc1ab402d816600b403f447f859600c4160418f831e27ea048c09108fd1b864ff8659118d106e108841a8dbf27044e28a128d23094c4a1406380c6280a13ec69104f919ce058861a815306c401780a88c3728041648a2d059505e60bc86f280c7120c0f08a03011a0c9c19580a701b2018a0d4c0850ce606a20bdc9fb12aa14040bd43a78dc21b7c13742a793f60a9c4aa861a87470e9c1d1873e82df08ec0db816e8c6336f432b8630910705d44fd46af94020ab4357484980960ce2357c4350e89186e30d86ae907f27e41e180530da520f654a87d6843f1edc116821e907322b44ff481793fe1ccc3d388b88d0b0f0c34247fb835e06c402588d8805f06c4017826c854b0aec55d82a48e031c0449f43b187621fe652a81aa8f271ccc2dd85bd09fa15742e3436386c60caa0f5c3a90f85020e04181ea8ccf09ec160464d811620322a8c6590c99146e6da85510aa615942968217063a11ac7278e3d0e361dbc1b28dc885fb004400682fd09360d3a1b9c94f08910b3e33389fe84fb30fc4fe89fb1856130c40b42378eee1bb2027c793082a012402781ed04fa0722052c23b046d01a600980690149075e1678566821f0dcc0eb410993f2043c08442438f2a090c28d472b93fe1cac3a384f08f3b27f40ba84350c0d1e16127838700c6050401c45e18bc2281a3abc9fd086a014c41e470b89361b42380cadf12791a3e03a806506a9194664186b9193a1942346c21b072919d61dc82910f3911f63fc8a04881f0afc2998c490f56321423e870b081d198e235868c8c67254449e45f793f606ec01f884a8a1f323c287409b93f2026c42440239132008a0eac58f0bed07166298c5503aa27ec26189fd0cc607122e9c0a30ba6040230fc14d0955181e0dd804b035d092615682488c0731ec647840b0ff5103e15f85331892) (q (ReplayFast.packedGroup 6 0x14ec35c82ec880b19144fd43f78b4e27f215ac2b705690fce6bd87ee87df35ec41643e99af615221ebc4430a890f4e2218d6487630f5c2a242a3995e0a8a14ec29d190d03060608c86874b0304644400b8182002a0c2c1850a290dde0c2851686bf061464242bf857e144a1a3c2bf0a6503c60788512805f00bc4fe41a1881e14620aaca5114020a3c0aa864881c31b0407040f3881a03ca0cfc1a1033d0c9624d8a0684b325c412c40bb8176280a058c0b113f901ae3dc89f88033006403542d388820b4a183c9710b310bfe4e3870e845f209c117425f818e097a07dc267014603ec26a42f391fe281a10fc7b50cb9041e083821e854f044c15342f18d861b043d742c78cca1f4a14ac58717710a06620829d04c60a0465c827310620b1c422829485b714ec16d42ed906209ca16dc90104e50b1e64486b8856f03c4299429f877a1c0c05f80a104ba1bca14acc89190a0f82033cc8f0816019a140c00b191214ea13ac9ff04db1d3c41c426b853a31ec0058c870a75074e012888283a320440e881d3058d00c601881ec84cb05c40a981b280bb017401481c881ab035414041f1891207c212fc2ed0845026e4fc83c301350966130825313fa06ac52a8598847727f4133815b076108e611f823d048508ae0468483045508c613283d304d508ae0f286ea84271ebc2a841f1853e143a04dc9f900a6026a0f3c2b103d628020d4c94d0959063e17b84bb0ced011600e804482a327e40298294820b233c05440e593fa10f40ac80e504ba014c3fc40bb93961e1a02ac4fd017616da018c03100aa041207bc7f11aae148a075c25f092503964fe8053087a1b62070c65f03cd02ce3bb81ce8163014c1c7408185620e72034cdbb111236f2027c30708dd01263fc826c801b013c5d182bf13fe1ccc39b8c8f04ea1f1429980c119121ae415b800b0a760bbc6e8800d0092364404883db1406355c503849b03c23a140588d6300d2054465c82a3140a388435288b70fde03f417f4069809e2e8c15f89ff0e661cdc64782750f8a14cc0608c890d720adc005853b05de374400680491b22280c05980691aae32e415180808167281c0f080fc80d302441ed8a0700d238d472b8da717460afc74287ef016632e415140b38166281445b8cb905b502ce22c8dbb1b7a1834448812107de388417840b1888632e415140918a8a35041eb4081888603aa034ca0105ee1a4a024ca01140e369c24d81e11d0a016c1718483085601ac31a83ed0d26237c4678e351972395c21582a308860b6c42785490fed011600b8283118d003650382f7009e27fc6e88d571402126c0508ba3057e14cc060800b04ea322429d86b9191e1ccc3e282b705de078455287371d0a016c07e800d19720a8c22185451ac61a942a48069140e32e425884b703c203f417b8a010936028446784510092024402282b107261f7c4fe889905e622cc300864904020ddc11681f1010217040c74045940e233c0f080fd01620bdc50083cb093602840f0825d0bca22cc2f7860100a6128402286850472037407282c4816327f433284be8123281c17b81e101fa01245018d930fde281c0f0842b119e03f472b8a010796126c0508e8505b6366c0598e210a3638d414883e507e60fdc1a388c7099606a4070406987da11c45018d9108621fbc5028e2100d222dc5024069913222343c082ff0c0a19544fe8455080a19941d981a510460652006ca0705ee28041e5849b0142078439e872f072202a42238a03119e2814218825901220e541cb800d016203e407b88a106b608c4115806905820b2400488790476056c12982dd0f4621b410942ff9cae38d416d887e81c3192423f40b380ae2812024c8cf1cae28041e58a070936028474283e3016602c471a8a051c420d6c02b82db105a220450083cb140e126c05081e11d0a0bc46c8842b118e0d7c18d847f0092203416480e105a90b6e34187cf0c0509665028a03056222644a787810ee2184c0c485ad0662115207ec0fd140d024624d80a10fc60e5407c809081fb12ec19283e701e70fa420887e281d7358c35240e58852239a05bc25312e209840d782c113fa105405b858c81031dc4502404f940e0bdc5038a01017e27fc399805b01d607842d985b508ea240c6ab8cb9191e09d44ff87330f8a0a8c5038a011a8235246af83c3017e016c075840b18f614e429e8737185a1b2c0608c890d7220c417784430a8a358c352854903c216cc2da85b1089a0d4c40987c31b2203943f7842504b2206c0278431087628145698786809f281c0f08a01017e03ac040844d0f86039421283a5102612c425b83c306a6364423a8e571ba23a1438682ff0dd61dfc406814301e603f45028e21119e08f43c0894f0fa2139416d8917009e3914213887292070bf422687c307be037c3e789fd11661282226c2b10ee2281212cc3a5096e07843a4879505fe0254226825881d7280c1d482eb01d50e6e0888049021908d611a838705a30b440eb427584ea30b439b89fe851f28041dc828e84eb280450382f7120627fc13a8263140e12ec33283df097d03ae5018063011a044401f80ea84eb281413a80f1176e0afc5d185b50b660f0c50380bf07360e5450182b10ee1240e39b89fe851728041e1828a898727f461f84c311c924063288830882f253c3bb8416846f1ed411b48ff888e) (ReplayFast.packedGroup 6 0xf41cb83e70615008624d82f7055a0ee447e802081af026c5008435000a281c38a81e30d2a099c39980331406126c17180d705e62814008838f00be12ec15682b281c7071c19040d7896a0f2204dc0050e2a1b0c36087af0e02253c502409393f222cc45f403d93f2132c04d81c8806b00cc01e87e90b7a00d404940d390360fba067ca050f022332066ca05129e087c2888781139610940968462816722dc4a787210e6618cc2dd855d0b4e1e4c09681ef11b6185c05940cb929e10e449e403193f2094c12c83cd082a0534018405d87ca017205ac7ff0bdd025e6a48538812717244fc4073895213a2023c80b0b85005e405876c800b281c5028057116e1ccc08c8005078a011c00b8a0305be364c34a82670e9e00cc262865b129e175c5db82b7188231242218423191e17245538dd1097621ec25884b70936395c09886590cda32e41408a011aae30b441883b909a615f40488e3510160f6c64b859f0ffe17bc6a08d491abe01cc21385971d0a024c50182df1b260ea4710851b1b36206c16b859900be0d8a049c55d0b4e20d43d781cf04a61ddc32784f504761fec433813f0a3901ce50083b914060b7c19c8253085217c441a85a707520d4c06680cb09060cac1ae821d01c601ca023c17703bd005e0028aa70b921094282812d0ac222642198a050e6609bc08c869504ce00cc50382f7116e0f1426289cb064a1e0444c8561129e1ccc43d84b1096e19b450085d50772005c21381bb0176043c35440178672212c12980e901a217c41ce4005940e27e41de8a0502321a54133803305ee12ec25b817f0cb219b44fd8177008e28040028555045a20d43d7877704a621240498339002e22841c686d30585005e501833f011e0cac33f805f016a045a002c03304ce1a5450282f702fe19644fd8177008e046425d80d304d21d443a381310a3e14ac2348467026a22dc38c873304de00140db80930366094c0ad8835022a05243d189090dfa035a002c26713f20ef438c87330cb227ec0bb80d304de025c3a88135116e005c450838d07160bfc08585d302da046c28a88b103da20d400281150c46219414d401784ce27e41de87190e6605dc069826f012e280450180170376165c2c680cf065a17c412980b4802f099c4fc83bd0e321ccc0bb80d304de025c500833904a617c40678017076d045e08b81ec8293243c488811182da18a417f40d785ce188a067ca01140607b419f8283065a033c30d40d39402280c4fc83bd0c72034c05f811106a6238c08585f10292035c1948253067e02d40f9426985ee27e41de81c30142110424d84c506b5011e0bf865913f605dc33681310e3200cc13386950e66158431288f505ee27e41de8269008e09ba161c94f14021fcc1298849012607b435a844d058518964fd82f713f20ef434a82670066070c0508441093613141ad417f8e6600cc0bf45d58a2210822e8c2110b31046608c8a0305be17ea269c159087a0122245c75d0b310d6e500828905520d6c245861a878b27ec3128342808f27e405084c5008e1a3a1d7c2ad0a1d05fe4fc80a102fe13ba09ac9f9077a18e409a800f1109070e4fc83bd03d2132c329411982321d642eb8aa70b9217542e88a05140e1d043c088b7129e158444c89cb064a1ccc13782f7078a1f6c1d787b10386134a08cc899023204cc4fc83bd04ce00cc13484410c6a18b208cc9f9077a099c019821b0ca5025e4fc80970232040a322c6290f2514e61e98538884b2264212459f997217020a4c1b70291004600889fa83f31bfc37d87968023189400841558142126c0fc4135940205542cf4133826a04cc21246358bfa1572069c0d311d518ce09a88aa8c1b01142c643b7898a089438381ed008e09ba08bc9f9012e045c1db8102871f05d41c7417f93f2086c1de817e8c0b2094503428b881e30fc4fe8bb717461acc246828a80631b4c0184603991e102c3f045ef8d460fca2f2c40b0e45170e64b85c1881615022dbcc7b08a109a64fc83bd04d116d624e8da71b5d092e046869a80e7159c125406580e601922d8c66d1279169e399881c884b1ccc2e1422980661092080c223045204022bbcd4b0909140e09987d6859f0dc471e85768303060416789fc880f101c4ff428b93f22edc281828a80b3369c02c45998f2a28022a8c53307d115262c3872f10b9130e15f84c31859151611e864c881f30fc207453987e614ce6ab8d5e849b093453782c28a4738f423045198c6628121aac49b05ee0d5228bc2f903910a2e405868706bd00464fd896309c1003e5008011001e1924145411193f2044445e451584a625c404982c48a270bdc503450f8562154215fc2bf0f561fb43c58478892727fc33286bc809301244fe4225844208940d944758862111a237c4bb06f911663e381c5100d11463b6840b0a8111363bc87da889727e45db86b30919110e3d5869d01e101fe1dc8017050601fa1bbc8070d3a0dda086c25d014202fc086444193f2097436a443b84a610d44a14427837606dc402436d92c6112a1b3c58d06ce0db439f442580a600da203c737080d027624b82910139075e0eb82d9070d0b56418809083af075c16a4423874a1ae2208cc8f0816325c45a40f181e21eac3f6878b0af9103e15b8c490fda130c616857c881b280c0a5c781139622a40a542db8a720b6a176c00b074a))))) (q (q (q (ReplayFast.packedGroup 6 0x1034500808313f214441168134800f001c15880bb031e281c50182eb140207ac4fc858700120ea439988b7129e06fc3db87b5026a1e9c116854909e215bc04d824b077e236c0a483cf11461342003c18f116e253c2d88241017624f474281db02ee1fcc4b68d57037e35043208c2d0d961f7c13183a5188207cc500863f140e280c1758d930e66015c32d8e571ba2022405f8cb9000e0a044fc8bb70d7215f441880471c42183c09b83b11a92025c71a800307b6357c28d86151b36099c3a5881b11f2156c3bd89c3023102266e8818f116e076c6ab8d410c8230b436587df04c60e946208a01140e280c17583a91b26196c31384b1096e32e4140808313f22edc290857d0d72011c41883d71a92025c1ed8d5f048a076c500818f0fe622dc4a7893d1d0a05dc12987df0c7e281c50182eb0752364c02b8e570112206c6cd8e21026e2362122c3b9073909062cd859d082e1afa118c2b50f5508764b88665128500c64fc825d0786014c0184137929e22dc47888db077e1ddc13b822d0b56080409b81c8811335ac16b81030572022209bc59311e204dc21885e081070974175808303d605c40a983070be107e61cc87c283e722dc4a489671289078e1ed854c811302240d741db83b6138c4fd41db831e22dc50089fb0cb225443988a0714060bac28781eb026a27e20c7ca01031e281a0e9c2a9055e00f20e3c4b70387125411841bf913e0bfa0d9c81911d105fe3e487cb11b502ee05d817f0366281c1888a00836702ec25d8a068303179c07d417f82fe27e405d8a07097628142c38a0705ee1ccc45b894f0e42060450289cb063d06062fd8a0282ff02ec50381e101f904d60ef82f10e01046e36187ae8177280408d80ba823f27e40f488be823719644aa87010f6a1edc40b86e10436054205dc0bb1406280408d88c5026a19941dc8a05023e0ac4426411f823e124a09aca051aae015c7108263023632e450380bb14060b8c1b28d93093630b436589fb14023a1472b8da7026a108c176883101220f6c2a58dd1077218fc2a9817f016a36cc6e4876f0e3615ac3318e4f1c7a38d4148809f0b261d520bfc263188227ec32d8c2d03c2011c2be829f176d04d6500811b04da231208dc135058e02ec50183651b4e364c65c8c2d0d962e8c15f813504da108c41882ed13f6196c6208479008e0f5c1ed854b191e1acc5008e851cae37445028e2100ae154c6ab87ff0bde36cc6e4876f0e361ac42b587670cc609147278683023638f2096c587024e04b209ac0bb140627ec50382e3140227e41e585d90b2e054410d82fd04ba014c45f806502a605c4363874d036504c66d38130817702ec5008a0705ee0ee424d813504da078401540bb826a27ec50288b7129e02ec0bb803b0e021edc40b40bb826a161c2b08733140a272c45b847d12221e043b987750f9e253c0bf813513f6093c37185f70ab2171405d417f826a1ccc2c3856111321774308862c823738d4239811b176d02ee50382f714020ee424d89fb11f20fdc0f683590506036c1b7861b0176136c2f8413f837604fa015c0990056180209fc36706b104d6503849b13f628044fc815100a6097417e821b023622fc3c681c302a609ec3638a0504b207e2099c8c1007504c62bf81291b6504ae6d3854f0a9636cc1b28d91012d04a629983ee823f086c1a9411b89460a4428986d0822f0ee41a9401f8c92007a087c6a906d20d9a085c57b062a0dc42b28522820b32941208ca28207007400d859881af047c0908790819b04a40958790802b004c00a859881673504452848507dd016602c87668113280c39f805f0b1a02241c0832a81271dbc74284a4806b1a2c34c8942800f1aec3ad4005827e140a001c0030066161c10d80b28007035c0828a0714020014399810313f6046c0018741113204cc2b08033006a0aec27886c7019a04c434586c3052e106421087af0a52024c2ff8465140a18b44e587f3024e179c446825312da06fc36d817f000e130405d41058976281a081c6590575035e503800500061ccc24d803505ee0414278844708621b8c44640038006281a062c76d0b8102ce4fc83bd022d000e500810b01ae12ec0e38a0305c603144678a0101ae076c0f186bb09360bcc50284310066253c3908119000610bc18880b2802306040ba801081af071c35d849b0d861b045008a0305c6001401987af140a0f144a788b70fe604d408d8721127a094c4b6822d035e00043bb842711b61bb448a886110d2019421780d709b207a40414065821e27e2001c49b13f2231405083cb04ba187c08180450c6a0194001878e838f28040e3821b0b0e05420e3c0050e6613c20bfc49b084e06ba0a5c0f71b35020e04188e28273312422140d78e6609bc37288b7129e1c8408c842f0e66232405983a704de176c44f889509e61b7409c80d6826b1a2c34c83a1055504b609488c8823705dc15241198242049c2ed411793f20974329410f84ba070a085c21b0b0e0542023cc8f008d03a65db80f113f21acc3dd82b70846008432d8c2b06be104206bc007079d0336360866d09b900d60f184f08043202c20840058136001450386bb03c61a5413380331402035c0e980210136280406b802513f6074c44c856104ce00cc34a8005086a132438b8733055a00d4502814b01d2172406640e9940e0ccc15684bb13f2) (ReplayFast.packedGroup 6 0x3ce0b18d9117460d1c63d81db1a8201440768cb905ca030450289ff1406008c61682bf0ca220c41d883db19061e0432d804f116e253c24e80f31cae1f3c6ab8c4108f216dc6a480971abe153417b80f505621ab427b88f509360dac2fc810b0f5103d66e8878107860bdc1ec8e2101f203d42a982b50ede21d46cd881b093617e405281890ef5058e17585fa81db27fc50288b7129e27f407e821c809f281402b8e3513fe01446a08ba3068e31ec0ed80c1009e196c65c82e502c605b45018d91004630b415f8c830ca220c41d883db1ba203f472b8d57032a37446c88ba3068e31ec0ed8cb905ca030415f865110620ec41ed8c8305ee014c5dc83c3140a015c4b885f1072a388408c831105d203b425c849b04ba02943474195988211e42db8e21023106363b78d9b0faa36bc727817b8ed2018415e416d85ee17ea0b1cba3068e31ec0ed8d4100a2013c65c82e50cb62ee450288b713fe03040b18e570f9e355c62082d11906194441883b11ba205b45018d91093a0f6c0118c2d08f216dc04b814f0a9a366c2dc40238802008a0b6c2eb0bf5058e02780f385ee03cc236834b0d5d013e1e18a05129e015c71a89ff00a235045d1834718f6076c06089fd187e0aac4b886650e9a18dc64186511ba217c431e82790452150c02782f7073e388465c8831076203f472b87a51aae1ed43db87b30ec20a64203852b185a119c23c8311065a0a7c08c80cd07220a6c253404f93fa1d34332827912e217c445b87cf0fce18bc27c827b058210242978a030f022264198855f0eca1154218804e829f35046a48d5f18f62e8c0d641339b3636bc1258313062a149c14b82cc82330a7c06b8d911406369c14f809705e5042e50188990f02253c30987db0662069c384845481c7226446088c3039e1ebc46b407393f21acc5db8ba3190608c408c40619c52006a028ca0513f630ac1b789ff0e6e19641a1817b1ba2018430e84bb0046280c2418073026612ec25884b70cb21cdc4b183590576099c38f8499119e0b7c1c4846f087e1ebc3448a01040227f430281590cd201440d5823300fe09340e6828480e7281430e80231b2635045d1834718f6076c06082bf0ca2150c65c883107620f6c50184bb1cae196439b8c8312c6140471a8057116e12fc38084ad08de00ec4fe8c411402355c3db87af12da0d0435f84790f661b3c0b18165032a0aec18e8c8f04de063444f88950f8218a42058c9702da35b42a083531a92357c0a78d9b021606344b6825313fa09841e185cd0cce047c28380e30ebe01cc21b410b93f21acc21785cb06ce1f1c292853504961dbc1b88da7025601641b28527021504ce09986be86e3038c3c4887d10dd0dbe4ff8a0513f60d0c30e80231406120c50289fb0686187401183eb14050da62af8454803738d402b86708027004c00d85df149e114a1b3cba3176e0cfc1bb414f98f6206c4528103019a053a157c21f045a1c02147ca01087a0144157828e829f053c3014105893604121afcc8f0a4a0c3c30f859885b3012c16c824c86bb31ec40d88a5020607143014105840e0834105860d095d024e6d38d411aae28040498dbb1b7a195c08288910a12150414f40ef9aae0a8c33080ee86b736bc00a820485cf1494173830e86b31cdc32c8742863b143420e427f98f61db418e41db8182076a0c8c8990abe179c0c84211977231ec6a08d491abe02cc094885f04fe206c5e78bcd042217f43c841ad90e2206c13f81ad10bd09fe6a08d491abe229440d848b03e109f66a48d571abe09f20d6c211019a06b2123cc7b0a4a040c00a8599048e09fa1a9c4e70bde040c00a82470a810c865d18320861f2e8c4fc8bb7061d09f663d8ba3103603bc066827d035a1d742e8427f8eba09fa19fcba308950b3e5e78bcd0eba17f428442cd859a0b3a19ccc7b0cae1a7c0828458865b1a842a842a58a6a0a92194c855056b38d415a43259b3615342dc432193f22edc359827c863b102c45a4311977211441858bcf179a1d742fe8490861f1acc13f430b8b820314343809a85ff15d423042ab868e130a0dec791103506e650089f9001e00f2087c1bb036e06f40dc810e854b15343b485531c5215d471c8e51054909b61348e2903ae09b415542818faa393c235854d0ed2154c71482811c720f42179c015009a024a178c5250a690a3614681ee85a30b4415f42ed9cae11aa15ec487037e0af2173c80f0b310ad63ea805705690b7e4678518853f1ffc6a4812b1abe154c40d856502620a7a15ac56505690b4634e88e4858f063c10b42a583ae0a9215ec18f05790ae61228daf0aa6092c15c42c39b5e035c102423181e21a7411842b98aca1dbc22740938a96190c2a98092856b075c72782a5854a0af214fc1d70ede0a7c15e42ab9c9e085c152c46b031d0a7e31d818e852f3714187428b98921fb2140c3710ad509b61b88e3e84d31c6c2b542658e3638fa125cdb51b9509166d9854e848336cc6e5400b801614f20edc00b0a75075e742852c837f3a14298418f9d0a0c72047c08f09ad0616280840482ef09944fe414991da27f209bc24b140504d626989fc80ff0b440eb401d803a01fa070c75301c103ce1f380f282330a2c4fc410d8a9227fa04dc185057e0d7a030c06113f502261de810c810708041164007940a02ec0c78a0703b6001c399894f043e)) (q (ReplayFast.packedGroup 6 0x1442248641128a24f42d889fd188203941318c2d0cde196c19f89f9176e01cc328827f08a21acc1d88d4903e237441e98551114a02cc3aa800513fa1ddc1168201051e164a002c00506460a3c2c9823701050016502894f1aae38843aa8051115a009425d8e5713fe12c425b8a7f090635046c98d9b000a106c20f854d10ea154c3b7826903ae085c0c7846b1c9e09941478e290b261da40428535101a08e4292400593f2161c27e85e902ba0014450861500c21c443624025940201f45018899140a1e046c880250932253c5d1834718f6076c0608d41004e01f45018899140a1e0401280c5004a00dc02782f70125013e0128a0500fa0bdc027402785ee0ee414885f9116e1a4c3408675013e38840c4847d13f22edc03986b307c2150c06387eb0a12355c2a383db01d60eec6e88cb9106202a41508593004e395c14783f9023227f461f833f061503ae44c8781129e184c22e87fa818f160450140c5919e038c2c18361075502b6414800d0575024e1a48335018e03242c9403785ee27fc4fc8587018a1d4c05680930f6e01f450180250932281444c8781129e17e401b818908fa06740f783310646068c22a816b0b5a13c2062c0930f6e1ed44ff89f90b0e0094502805100fa280c44c8781129e27f419780c507ba24e419b858306c20c1418188d501d9031603e8d911a822e8c1a38c7b03b60304028807307c2150c5db89f90d66310424689fd0cb609fc1d883db1972031404b80931aae35246af80250f6e1ed44ff8a0505ee395c32d8a031ba21264710849d11321e046c8894f1a8217e401b818908fa1e4440d8d9b10ea1dbc07584bd105222e430187d50a4a0a92076c5a302f903ae501866d045a0c8c1d5409380fa009450282f7009d01f6012862a80c3203419588d3064d013e5018781129e18642188189021611f201bca0310ee0da2012ca01140a22dc4a789ff00a235045d1834718f6076c0608037191e019c2058543004a369c17b83b9009e27f4620865b023e32e407582d10d66161c4188c830762325c2a08d4907a61544095806106ce1f1c45281310bf60eb40548a0308621204710847d09d61e0444c87a1021e0b8448a842f063e0f0402d8c2d01f20c3c72b832880c327f424d82f705fa07a438184cb0f3a0eec4a288ad1279013e01283b905ee35045d1834718f6076c060803700ce150c50288b7129e015c71a89ff00a225c46e885f1073e32e441883b100c2047c07586b30bf60eb40548a031b2210c42408e210f020f6c3d087cd063e043c02d8737001a30b407c8bb70136013a030cd4117460d1c63d81db018200dc0338543140a009465c883107620bdc6e8840b191e015c71a8c3f0556320c64b85411a920f4c2a8812b00c232e46e882f700ae38842fd80fd14063644027406186420cfc3e388a502621dbc18a85650bf6280c6c88e2100c1013e72b8092804b35045d1834718f6076c060803700ce150c2058c8f140a015c71a89ff00a2013c5018d91093a01f44fc8bb700e61acc2088c971ba20ec41ed802513fe281445b894f043a28144ff804f140601f44fc88b70c5e161c3a980ad0f02253c076402593fa310432d8cb9067e15043018d49012e22942a68d9b0b7221d472b876f004a0c547108c2d0aca1f542df8e4f0a6a05ea076c2f7075a02a4218840308261e840c8878e80fb013c501849d1b2235045d1834718f6076c060803700ce150c2058c8f13fe03f472b8d5700fa32e412e883107621ecc1ed80ed140a22dc4a7821c81db31041688c83192e15041a98d490a9a357c6e885b91b36206c08180150cf101f650289ff01fa355c72b804f1406127444c8d911a822e8c1a38c7b03b6030401b80670a86102c64788b700a227f4155862f190637442088c9707621ecc1ed8cb90a820d4c03e8d490a9a2ee46af85b90b0e00346cd85dd037901f663d8ba30556320c64b8d57081615041a9827d0649013e17585fa805b17c4324802d00fa0c1a01bca05116e253c02b8e3513fe01446a08ba3068e31ec0ed80c1009e27e45db80730d66161c3a783e10a8603b45018d910f02008c616809b01ea0bdc1dc8d5708160eb424d80a9116a10c42408e2107621ecc0c487cd0f420c7c1ed805b006e03ac0878dd101f2395c65c8092806f0ee417b8da70136015c71a8d4113fa30fc4b886650c6e37442f8803704f200cc0218cb90f06152c2858553091203ca07cc1750806065a079c56501e501866a082a31a9203bc0988d571b4e015c71a876f01e61f546dd8dbd0cae0ce472788910a12149415e805900c103d60768a0313fe013c4fc80090e9e161c2b988dd140a1e042c388b7129e0bdc1d684310efa1ea43cc831e81e7355c02b8e3506a603bc321818c81db0bac2fd404f940a015c71a89ff00a235045d1834718f6076c06080ed0cb632e41728163140636440118c2d057e320c328883107620f6c079804f055a17c472b89711aae310423c85b71ba2388408c404f81e60bdc0b18d9117460d1c63d81db1a8201440768cb905ca030450289ff1406008c61682bf0ca220c41d883db190622643c0865b009e1d3c2c383c3116e253c02b8e3501fa395c6ab8dd107b23884063811908a211e46208665034a21343da8761098e0bf4385849b0fca229c44282830bf208242ab877d0312061422d40939a82355c3d983530125) (ReplayFast.packedGroup 6 0x253c25d89ff000a120c2a2801b1ba208744fe89f904ba2ee46a08d5719722e8c1a38c7b01823104168865110621ecc0ed82e50762320c32d80571c6a395c335865911f230b42cc8479093e1144108814f00fa031402884830a8a0094502894f097627fc002821d13fa006c4fc825d0cd623e42cc80490cda19646168dd10f6e31046ab80571c6a23d46c98ba30cb632e46a0834718f60304168865110621ecc641847908a208445dc814f1b3600640ed82e50762127c03e876f062a159425d8e5703ae085c0c7846b1c9e38843ea40c5991e180c1238d9d00321dbc18a8565018900c64a1843b04b200c43a281530512132a062c1d7042e063c2358e4f1c421f52024c21d13fa27e412e8945127a0964335815303a6026a00dcba3068e31ec0ed8d41004a32e417280c1140a253c25d89ff000a08744fe8c4105a2194441883b11aae1ecc2058c830092323c64b8541065a35246af8051096e12c42c3801b127a024c40d812900fa1edc01d8dd10012196c02b8e351cae031405b8c2d08f2180c2928d9d00321dbc18a856503ae085c0c7846b1c9e38843ea40c597460d1c63d81db19720b9406089fd18820b4432888310762355c3d9840b1906323c64b8541065a35246af881b025201f450280570976395c6c98d9b00321dbc18a856503ae085c0c7846b1c9e38843ea40b984be221404d40b793fe086444c85870a021cdc35b872909f60c74421836c81370f0c05b401b97460d1c63d81db1a82009465c82e5018228144a784bb13fe001410e89fd18820b4432888310762355c3d9840b190601246478c970a820cb46a48dd10012161c028865b00ae38d472b84b1096e1964336866f185a11e430188a5016601f404d8093125a1ebc2928d9d00321dbc18a85650036350465c8c7b17460d1c1688c83191e325c2a08d4900a2196c23c8603114a14946ce856f13fe161c3598a050106364c44c8219093a0c8c2ab80b90c221da43898579111e2edc41b87a28037211c727846b07fa085c400801b1c4238a204dcd41140a009425d89ff000a355c65c8ba3068e31ec060894f043a27f462082d10ca220c43d9840b190601246478c970a823524028865b0cb230b423c860301662294337866d1ba2002471a808517460d1c63d81db19720b9406089fd18820b4432888310762355c3d9840b1906325c2a0832d00fa281402b84bb1cae364c6cd80190ede0c542b281d7042e063c2358e4f1c421f52042c1f30b0e1e0444c8219055e0c8c2ab856f017217ac389837f10a6270442840838a6a20f2024ca05004a12ec4ff80051aae350463d894f043a27f45d1834718820b446418cb900a2196c2c38359185a11e42288d491abe076c17280c10ca220c41d887b3065a374402b8e351cae12c425b80490f6a1edc049882b10361b240948d9300fa366c00c876f062a15940eb8217031e11ac7278e210fa901265d1834718f6076c6a0802519720b940608a05129e12ec4ff8005043a27f462082d10ca220c41d88d570f66320c028865b0b0e0d64616847908a20cb43b68dd100ae38d472b8483128a24f42d8866b0cde23d46c9835300fa01245db814f1b3600643b783150aca075c10b818f08d6393c71087d48093094c4fe83c304be0974029804902a6082c324880d011602da039c9ff0cca0dcc3fa803b106500661b28874800b00944ff84bb018a1d541f283e3000a0ac4028843d02b2031c21e80510cb600146ab8dd10f6e1ed41588ba3068e31ec0ed8d41004a32e417284bb13fe12c425b8483140a253c06086b30b0e024c03985470cca1d4c01a837910420aec0568615185a323c033805b176e16a42d287bb0136201c418842b0032170430180ef0f6635240598525065a36740418d930f020ee414887d905ba0b2a039c051004a12dc258800513fe161c049865b1aae37443db87b5197231ec6a08c4101ca01cc19f84511a92357c40d80851b2603ac6ce85250152180a075cd4100a2009400287b50f6e374425b84b113fe161c04980851b2612745028c7b01ca01cc65c865b18820cfc2288d491aae2e8c1a380c105a2194413f87b31abe206c09481db05ca0ec41968bb70d66388420584bb1cae21d43b780eb0cb224b441a8c2d0d92107c6478579004d03ae0028dd11a82014401287b50f6e12dc25889ff0b0e024c0428d9318f603940398cb90cb6310419f84511a92355c5d1834701820b44328827f0f66357c40d812903b60b941d8832d176e056424c84bb140a253c4a18829191e095c24e88750ede2264359865b1aae102c65c89ff1a822e8c478804f08fa15e442183851859031e4fc81b90786039412e8053099605cc1e6819f036903164fe8665097d02a6364882a8127120c6b58d6d0206005439d807f0f820492042cc7b01ca01cc65c865b18820cfc2288ba3068e0304168865104fe025c6ab8d491abe076c17283b10f660cb45db89ff0b0e1acc21e8e210976395c502881b1b36020c3a781ff0ec216542fa8c2d0c0e10ac0f8882f0c62149443a85350ede009a041c1590cb6355c24c8cb904ae180c292853504961dbc027407d86ca1532027c159087a38843aa84bb1cae015c1f883f5004e36ec6de865706f609441c1803703da0b644734037828205ba013c54d0ed2154c136400597460d1c63d81db1a82009465c82e5097627fc502894f0182))) (q (q (ReplayFast.packedGroup 6 0x281412e82750e66253c0af88b700361d0c335876b00a6097409a815f1406097c241827507861aec17587330f5a1cac3a886fb004600943d686fb0ea21aec395815f04ea0f0c3998a03071a0e4c006808b012a0cac03a8734804b040441f8471005a0032011c25d038e014c1758477088e00b42478227072e0e8c36b401f8a4227e200dc21b0b1220fc3d78048801b22dc4a787330092026c3d789090aaa2444487811104dd001650089ff001a28144a780250976006c015801b177227e45d1834718f6076c6a0802519720b9425d8e57001a369c0028a03140a36440608051116e01cc6ab89fd1882196c1688c830ca220c41d887b307b6007c71a8057004630b423c876d08a20d4c0a78d9b1ba2388415c402b823e27f4013c8b70439007e04e88bb065e192200dc025097629fc0028a05129e161c01e858717460d1c63d81db1a82009465c82e50976395c00683b9096212dc53f8005140628146c8894f0182014445b8d57004e38d402b821d18820b44641865110620ec43d983db005600146c88ba3068e31ec0ed8d41004a32e417280c1097628144a78a03001a29fc45b8027043a3104168865110620ec41ed88991aae1ecc64180571c6a006c028865b0b0e395c1dc84b1096e1d3c1ac8c2d08f21db42288353006a1ed46e88761105620a42ca82010aae24b4308810f0062126c17e870b00a6028412e827b050602940bb889d0996083c00f4031976e053c6cd8030806b281401280051406161c1ac874f0976253c0068a7f116e08741dc84b1096e086444c80510c261ab429b893d03e61414129896d0cd6043c0d7803300a615a42e3847d08ae27040a1867b0332135437b85f48057323c205849b021e325c015854106a635246af80590562374401a833f06ba366c01840599a82102c63d8ba3068e31041688c83191e325c2a08d491abe0304328883103b60b941d883db02561ecc1a983b90056196c3598e571b4e2264502894f0c12184c29b893d185a094c456866b08f206bc381804d10120d740198bb7061e04cc08185090302114a01ec9fd0cca06941d9821d140622643c088cf1182038c0bc877f02ca218a01ac3b9093600ac17e80530c3e07740aa84a10d0a037416284290acd007e00f81ec8063369c71082b8804f28140028a030f02003445b83b9087a125c148828f02b2027c2c9858311a20fea006c9ff000a280c502894f004a22dc25b84b1097600f40128a05129e12ec45b8059000a280c0128dd10b0e2e8c1a38c7b03b6350465c82e5140a253c25d88b71aae395c00d84b1096e12746c880c100a200d462082d11906194441883b10f660f6c00680051b222e8c1a38c7b03b635040128cb905ca03045028051116e12ec01a8c4105a2194441883b107b6253c5018d570f66320c32d8dd10b0e395c00d83b9096212dc24e843d092e0a44072833f0eda11441a98d491abe009c45b8a03113215cc01887b5082e208c2e7886b10b20ffc3054027991e004c301840b02b20d746cd8e2110ea1dbc03082b111c211fc30d841f00fe08d401386010a6a03ec29285e70a11018643a876f17460d1c0ed8d4105ca030462082d10ca220c41d883db1aae395c3048c2d05ce20bc29a8026801b38d402b8009043e102c24d8031191e004c64b854106a635242a68d5f00c20ac4032889900a605543df800d00fe056c2ee88af03b21d8a032c33f06ba366c43a876f062a15940eb8217031e11ac7278e210fa9018649e85b10109016610e89fc807b01644fc894f00360ee4029803d00ca07a40aa81d3051201fc1644059843a27f201ec21f13f20ee44a786c911ea1d84157881f045a082415882530e4e0b041338289069a225a01ac94f13fe161c501821911321e0401a80730ea619944a182bb12d625dc397800d06fe18542f685a10dbe1152018c0a913fd0016500802513fe12ec50288b7129e016401889f9004a12ec5028005116e014408f805300e6054424d842705fa097406481770079016610e89fc8063280401289ff0976281445b894f015600944ff85870d6628144a78005116e12ec00d8ba3068e31ec0ed8d4119720b9472b84b1096e0d946d384830182014432d80311c6a08746ab8c4105a2320c328883107621ecc02c8d41140a009425d89ff0062355c65c8ba3068e31ec0608005116e253c10e8c4105a2194441887b303b60b941d88c8300ae38d4028865b1cae12c425b83651b4e120c32c8c2d08f211446a4832d1abe102c2a2849b00c2180c1ae835f016604c46ce88551b5e3744710828080b324f44a1803b10520ac44b68c8f1ba2102c2a28093192e150424f8d490256357c40d81310ede0c5402c82fd017101665db833f0c06149402c884705fe15ec12d8527185a02dc6c940ab843a27f2030c3b905c6043c00e84830a8a28146ab8d5f0cd622dc4a7821d00ae38d42c38e5706ca369c3a78105101a018424d84830a8a19ac45b82e304a622b427f88fb1116293c11080370bea0d3c48b86f90dea062a030c945106a024c6e886cf103617d4094813111161dbc0258e21044a0a041aa8daf0636191a018c00505c6125c3408291087a014419783b909060a3c14982a904ee11fc18c80ab062e018200dc66f0f6e24f2002ca01140a22dc01284bb13fe120c502894f00a208744fe8545003627e412e8049056200c40288025140a) (ReplayFast.packedGroup 6 0x215c12987af1ba224a43db82b1045a01ec0388a0500ae3884006849d14020ee465c804500be27f40038c7b04c619444188073000627ec127865b185a08246ab8c4103c20be446281c90512186c3a2807f176e0dd42be8d91002e167c05a803d003e20a4301407b93f601bc5038a7f10ae094c3d7820912520ac4023407994021d1403d87dc80e300340018e35117211f421882f90c09011e5028a01077201144fe8007001a000c0f082f9093607242b18289013211fc30d8357008e036c0048785122e0122037ca010562000c4098a06809b281445b800d12220132031c661040a02d401e405d93fa001c63d8c41005212ac5db802a80b7164c2c1847c809b270423e4045940a22dc026404383da166402280d31b22010a02cc2f70759004e0f0849b002501464fc83c301aa07e2026c7cf13fd010e102803c802b07841f980d31b22040c00a888a805f22642194029991e1792013c2950af900365028a07001a27fc02889fb12a2009a006ca0300a227ec4ff800d1402000c45b83af022d00365008a0300520d946d38d93197227f40038c7b00be01446158003017e2edc07882db0ca220c4620857d00c6120c17583a906c6071401883d70602374401780571c6a355c05a800d0ede0c547108070805301440018a03011a120c17583a90656010c0f088b713fe27ec1be8029018602bc19d8344805327f400380510006280c046848305d60ea41958063043627ec32c81530276034439b81f700b20aec014826709bd00be0f0800314060ea450182e313fa10f44ff821b1406120c001808d00a227ec32c804d00de016c21682bb04ce178424c8159005e0f8c02e406f93fa001c0018a03011a120c4ff805103ee050c1a1402980f200a40a281470305014650080031406281c1758085096e12c40418043077e018c502894f116e014401fc9fd009606ec01f8007090602340fa81e102862034272807f122e01bc09184290396061c0d74051810627f40018a03140e0bac003824f00a1021650380751405020e50289ff129e009a027c0030562013a031ca03011a120c17583a900990086031802080a3014400140818c962812021c043000501f617d808080eb0b8c2fd40738ca20b6c16a40718faa01962b280210046018e0c7821680c331044fe800704d5017e62089fd000e31ec14e4059814e01c2026c04d065501564fd873709c1014650183a900c5013e08b8a00809b036409b4049886211f2003c0070005011e30d847f0e49010e50183a9026d001e00389fe80331ff46a08018806f003401b403d83c621d42a9876f0aca1f540108023031e085a01bc6611b4e00da00fcd41003d00ee2f9828c806f00dc0908da71b22280c321824106b6013201bcd91012e19846c88a030c8609041618042806b21d42da824a8063005c2e0402d85ae1d2408180150b5e19e200fc5770295006e00d879b003d00966d7824b0ede20bc3ea8269004a008c163402b881e0adc09c40259c9e06fa011ce4f05d9008672b81d6803f0fa4122401b87d2153200cc0f707dd00460db813e8007000c0f08a06801b369c1b28642801727ec30e83428007000c5034009829a00da002c22104460d3a001ca01000628143c08005139627fc3668733113215844a78055001222dc2ed812d13f203f40064009940a1e044e588990ac2253c10f8055116e236c06788270e09000e4ff8a05000a000c00489f90786002c1568a0305d612ec1d08665129e25c445b894702360062004c003000a281445b894f13fe059c070811b11ed000e0058a03000a281400189ff13fa27e412e8733002202c425d82ad05d61d5c1e281c305661f9402f83e708ed000e002800b140628144ff84bb05d60cdc0968249129e22dc156801b13fe27f40018107140a1ccc00880bb00120f144a788b71142227c44a87bd072e0f1c25983cf02fe236c3bb8817045a1e9c49885550b8a1e8c137815b0c1e0854257401b8cfa176c24d847480331a34266400b93fe00140058a05001b02ec4fe894f004d002e00280210046001400f89f9004a32e45d18005001a323c00f8bb713f21acc32d86590cca30b46208473140a253c5018d931a82102c5d18347000a0034647800b003e2edc4fc86b30462108c2a18659185a03a41d883db0cca310432d81a1012e01f46a4866f1ba2161c3998e57114a366c00c876f062a002402b88b70036355c2e2802b1aae280c00c876f1b2618ac24c81590cd212dc2588257046608fc12182f1009d00ae71a856503ae085c0c7846b1c9e211c04185250206005433c4025940a000c45b81070076205a011c9fd07be1f3a010c9fb054e0d0c32c89550dc61c043da8590803f28140298005129e0094002800d003e2ee42058ba3068e323c0058d4119720b9412e8a0300a6196c72b8d930cd619643328149185a098c6208e3508f2108c02b8021008e355c6e883b11a92025c6af83db00fa008c6cd80190ede0c542b281d7042e063c2358e4f1c421f52012c0250d821b0c3d78700804b253c39984ef09ba162c2c480cb08721ebc25e843b0b0a1a5c11d40239746206c45282cf08e5007e0018009020e2814399894f116e006c0ef866d116e253c2c38733021a13c42e6826f0de21bbc2aa87af039e07cc3bb88e91222191200dc12d0b0e1ccc37186e70dd21e9c13781570eee06ca006c01f13ba)) (q (ReplayFast.packedGroup 6 0x1b2c015828b1772009c44c85570866064c33d4013801e27ec0058a05116e28041d7865900d601140018641140e0bac0f389fd13f2163c0468483129e0ee440a82d30962004c02a40158e960aea009c04513fa001c0f086591402000c0a1827104aa01fc15d802d0c36099c02582830cf1003e0058a05140e280445b8201008a27f4001863f0036004c25e8dd100921dbc00780231b21003e0058a07008a27f410080030046002c0068a05140e32e4009803b1aae011402f89fd000e31ec0178651106202d401a801f022603fc71080570f02253c38082b1003637442a9800f010e196c301858f116e12f44b68691095a01346208015001a355c05a80351402000c31f8007049e28143c081f91a82226c3308037040a209c06b80cd0082049c04080790a1210c40f2813d00d900565db857d185a00540b08165113228143c088d5138a19ec21940158afa0d04616400f9ba22804001863f1aae0804003800d13f202fc1e18053001e00540fc8e351a82364444d80650cc202d43ea876f006a00dc102882701ae0334020812702121422009c01b001628145008003008a27f431f80070cb6281c65c8d5700ae38841008c7b00be310432c866b185a098c32880731062004c005800d140a281c65c804500be27f40038c7b0cb2098c328883100e630b400d865b1aae015c45b8e21040231040218bb70afa00c43ff80210c06006400e849d1ba2280400189fd0c7e00343c080231b22007c01e8e35087a0a442c9879f0b06234200eca051aae00345038cb9008a017c4fe800718f61964131865110621ffc00c81e10006093c5008781129e22dc17b83b905a6126c6e88025003e36442158075003a200c258803e804b38842a9800d140a281c17b8da71402000c02289fd0c7e22dc1008035004a1dbc71a8049087a0cbc2f88046802727e45dc857d0062004c0078e350065004e4fc83c3000602fc4fe825d01ca23e471a8012806727e44fe8201000e00340018dd1002a154c6a08d9100ca00cc38e400f801e0cbc0e44033816a1b2401b40238936280416983b9000e078431f824f045601d41ba83ed03921924258807f0ce5008600580ff0ec228145038cb9008a27f432d800718f619641318c2d1882010c5db857d0062017c32888310036000c6ab8a0100ae22dc7108dd10aa600841158d911a8200ca010c00b140a2804001804513fa18fc1278a07116e08040e480211b22000c02289fd000e023450082010c920ee442d82890c3612dc258806e80432814500800b04021924001804513fa18fc50383331c42006c6e885531972196c0038c7b0cb2098c6168c4100862edc2be803100be19444188d5700ae22dc05a885b096e12c4010804513fa001c5028a010016080432480030c7e072414483b90c3615b407f87610b1e093c0068a07116e209c047804e804301443b782690042008c3ea8e35087a011a037c04f001901466a08036809f078403f81fa808728145038cb9008a017c4fe800718f6196413180730cd6006c5008d5700ae3884021804513fa2814500805300160f0c00180bf0b1e00344a780ff0ec201dc1da85b30d5a01f406f808880870f0c00180bf1972011402f89fd000e31ec32888310052097407288f91c6a004a019c0b50cc215b42c78003008a27f4003824f001a07941978e3500ca1f543b78037006a209c1178205011e142411e81fa802b08ac47940138ffe09740018007049e00346e885531a82019433087d5002a1dbc01b849d0026126c050839b0085006e001804513fa001c127865b001600345028a07197228043c0894f116e03fc63d805f1882006c01d86590cd630b4131802900e600c43b0857d004e2ee45db8077017e0f0c2b883b50b66369c35683bb009e01f425b84b11b22039c1808dbd03a220ec425401b800601144fe8007049e002c0068a05140e28044a788b701fe044c037876103c200cc02289fd000e000c1278cb91aae31ec02f800d0cb2098c328807310621ffc00d8d410cc100ce38088410a7e00cc15889f903f60974029805080df000c02289fd000e093c0068a071aae018402f8067197220c413980910ffe006c6a08660807701144fe865b0016003465c80ff0226001c63d8c41005e00a401887610a7e2ee401d402f81fe3104131802b17722edc2c7802f0159006e00a801a80d7281c00582eb01fe1d845008113000614fc0f589f8807715f461686bf083900ce3b0820d040e14fc0354017985627ec2be802717721cdc2ab8017057500be2e688990aae10ca016c701056207641ef8942802f30ac4fd857d176e1734017400b845a002c380894f1409002e02289fd00061ebc50080170c7e002c5024017940e01bc42b87af045a005c0418a7f096212dc1298a0107720ac4104804513fa001c00182f903920a2416080330c3601fc65c805f18f6310403c8bb7005619444188073093607844b6896712522b3c0068a05009a0c243c0861d080205a422b8287005218044e288b9014600ec2678085140a2b3c0068457122e01144fe86010f0204bc02b804d1c42355c6e8849d067a228c1a8872d0bc600b43a58d410576018c10d807a810b011c0054083940e215c12987af04120ac402289fd000601e44fc407b809e3642024c00d140a388402b855304d2008401187d51c6a22e40248604802f01bc50384b1096e) (q (ReplayFast.packedGroup 4 0x1fcc129800313fa001c127813d03ca07f40b8815313fa181c1c3828305ee0ee41698059040612c408781b0800b388400587b50fe6094c6ab8057008a27f4000832f1c6a001c001822b1b2205c40f2806100be245c48a8dd11972003c006800b043e1ed43f988ef07720c3417d891704a601144fe8007000204f40b881e50006093c24d81530d4e181c00482d30d5207b405e8445000a08340d8803909020042007c0670936054c303800910620174355877b05de02446a08062800301144fe800b0002000c31f85168017002c07f8201022601144fe800718f6017c620800d00062814710804d116e015c3c08a011aae281c65c800f13f630ac32c837d035237444b680131b22006432880731062006c05a801d118a163c00b802102c2059400a800d1c6a22e4147805a802b00544e2801f000628044628d57001a1d2c2ad82f51a82018a00fc2bb0e5a01a4449847b007a13b400f88870c42180a00ac19b07aa070400a845e8043002c001804513fa2814500800d116e003c4fd837d1ba219640098d91000e044c07f8c2b188201340d4896d003231ec00d88c51aae32e402f8651106201cc02b8e2103be075439c855b05ea35040318e35051e01c200ac72d00290076005800f13f6196408980ff0ec20d0200dccb918f600a43b083408033) (ReplayFast.packedGroup 1 0xa0713fe000425d800305ee19dc5004001940e280400089fb0016232c08a811d0425000650280450002002c465800d000a11f4218821f0f6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040880040060000000000020000000000000100880100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040880040060000000000020000000000000100880100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040880040060000000000020000000000000100880100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 91, 100, 157, 205, 206, 218, 231, 235, 242, 250] 0x4040880040060000000000020000000000000100880100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
