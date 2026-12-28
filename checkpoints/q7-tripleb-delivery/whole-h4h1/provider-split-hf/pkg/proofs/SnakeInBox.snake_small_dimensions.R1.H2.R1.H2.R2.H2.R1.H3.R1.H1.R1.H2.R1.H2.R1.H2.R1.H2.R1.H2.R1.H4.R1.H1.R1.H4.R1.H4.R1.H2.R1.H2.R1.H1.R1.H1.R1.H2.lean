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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189c50244c193f61cdc32c84c0898b1dd43e944c193f614044aa867e897f27f40ac842f075d12d64fe86330d3512b61b1835f05b512ae0d689fc8953234446982be852b0a54425887705cd1276087811105b5125653186f2890b208c41382be85fb0bfc17e82b8890308d45298230852b280c4238295109511f617682e9057111de7608ed0878f0f1c6824475878e340a239c3c71a0111c61e38cfe88df0f1c67e433b8676306a236c33b183111a619d8c1688cf0cec60a444d8676304a19fc33f1819112619f8c0a888f0cfc6044445867e301a21dc33f18090d1e1a38bee88730d1c5f64427868e2faa212c34717d110561a38be68827002c5ef440f87562e22204c3ab170d101e1d58b8488030eac5c143f986922d9a1c3c38716ad0fde1c38b54871f0e3c5a443b1871e2d1a1a1cb3907620d0c59543f587622c9a1f9c9f70f290fc64fb852287d727e405083cb02010f664ea89a087af0be415c43d5940210b41e9c29105810f4608289f8879f345c68c8293852628021e3ccf9000233ea1dfc819103a284a1d7c1a913f900b64fc8101005a041a1c9c97113fa014c500438391aa235c15f437b96be2d84047c563011e280a1a3cbe306022f9219fcc011806056e31c815b13f90cf65f88a4d17e50cee607830918210cce2c689fe81e32f3c5e68a47174503be5db80ef1771002e0058bc9176e2ee40b4800b074a0eac5e480f116f22e245cd800b07560d245e480f117962ebc5d88ba3172e2e1c1df8b7682d32e345228b8e81e32ee45db8b6f14722dc2005c3c701e20eac5c583a516fa0e4c5b6838716ba05a419d833d067e0d1c199800b1d9e3b34576400b80162bea199c33316110d1e1bd8b12867f0d1c590433d867e2cc219dc33b168105a61c18b4e81e30eac1d28349070e0e3c5cf8ba1171a2e3c5c48b7916f62dbc5b88b6916ae2d240788343067a2ca45958b25163205a458b40f196722ccc59a80f1075d0f1e1d583a506922ecc5da8ba3076a2e6c5c48b7b077f2d9c5af8a3116c10ed65d18b8d14822e3a1d8c3b1162a0bbc58b43b1867a2c621d7c5cf13f10eae5bf830517010e961a4839316d50d261d283ab06920d0c19e8b3b167a2cd45948b2b164a2c640b38b1687570e3c5a543a5870e2d621c9c393071e0e0c5a64393870e2d6a1c7cb4300062d121c3cb5105e22d4a1c1c33b06922cfa19dc33f06762cba19fc347067e2c7a1a3c37b068e2c421bdc37b07063b347658aea8707002c57c437b86662c1a1a4c33b06862cb219dc33f06762c7219fc347067e2c3a1a3c34706923b2c7648ae88693002c57b434786662c121a1c33b067a2c6a19dc33f06762c3219fc33f06863b247638ae68687002c57a433f86662c0a19ec33b16160cf419f8ec51d862b8a19fc00b15e10cf61998afe86770cec19e8ec71d8a2b9219ec00b15e50cee580833393ea2bf2005c9f115dd00260048a9100150cc60048a8f00150c860048a8d00150c460048a8b00150c3e0048a850015001e0048a67001500160028a23000d0c260028a21000d0c160028a1f000d000e0028a1d000d00060008a1b00050c060008a1900050bc60008a1700050bbe0008a1500050b9e4fb89f3141d0b6e4fa89f114190afe4f989f714150ae64f889f514110a9e4f6800a854b278c00542a39312002a150c98700150a7e459800a853b22c4005429b8f4e001a14cc7a5000d0a5e3d18006852b1e84003427b8f3e001a13ac79d000d09ce3cd800684e31dbc001426f8eda000a136c76b000509ae3b0800a84cb192400342618c8e001a12dc645000d095630680028487182400142298c0e000a111c6050005087e2bf8006842b15f400341f18af6001a0f7c54b000507b62a1800283a714fc00341d18a7a001a0d3c539000d069629b8006831b14d400341878a66001a0c2c531000d060e297800682db13b4001416b89d6000a0b4c4e90005059e273800282cb001c272800482c7001c271800482c3001c270800482bf001c26f800482bb001c26e80048297000c26c8000828f000c26b8000828b000c26a8000827f000c26980008273000c2688000826b000c267800082670024264800a82631314004412f89820022096c4bf001104ae2568008825312ac004412788920022091c4470011044e1ec800881ff0a9c00240fd854a001207bc2a3000903d6150800481e70a7c00240e7853a0012071c29b0009038614c800481b70a5c00240d9852a001206ac2750001033e1398000816f09c400040b584de0002059c26d000102c61358000815f05b400240ad82d60012055c169000902a60b38004814f059400240a582c20012049c15f000901f60ae800480f304d400040778262000203ac12d000101ce095800080e302dc002406f816a0012036c0b3000901ae058800480d302b4002406781560012032c0a90009018e053800480c30294002405f80f2000202ec0770001016e03a800080ab01cc000404580da001201dc06b000900de03480048067019c002403180c60012017c061000900b602e80048057016c002402980620002013c02f000100960168000804700ac0004021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e00080150005003600080110005) (q (ReplayFast.packedGroup 6 0x1c8a010c9ff0e6e00820c8c19113f51b9615582b305711b8e4eb86d10c811b8606480c705711b7e39985610b790eb61d683988dbb27f40be8153075d146628085188db727f40a681b703651b4e4fc825d009a0402354cc530d523152269c4d31409041e08389f8858b280416082c5050600ec16d46c992e21b1e4a18acf12751a6634c8b36880f101c5e046818d023a5235dc6811d251ae62038bc286f70dec5b146038c062dca35bc17902f60f5a35ac96712851ace050825d04551ac650187811136211a357c781109d1a9e73789731ce106a617882ed03511a96651870b19491a8e6dd88791b791a7623e83a907391a6e35681db05ce001416d465d99be099c66e4655996232cc6518ca5192e299464745c59112284a2c9c395147e0e7a277c7530e391326398871e886f10dc50041b1836227f220cc2670e9a1d3c4fe89f9087a014c1d7441385be0e6a204c87510e2284a1fcc82514050ed621a817508310eae3db84f90fa50e9632a865d057d099e4ff83a504ce1d5c4fe43a58eb627e21bfc5730bb10d260a18596834b06940e887d0868f0dfc43c8a02858f0b1c500433f8cda19bc15f433d85de13ba19dc6690cc20afa0a1c143099227ea085c9f907a228dc08540ef86c20d7450840ed9ad60b746b6400b867a1a6c19d833f070e2ffc1a3840907f2002c1a483a507562f7c5e68be1171a0ed40768b8f179e164c5b040ed96ce2dec0778b8f171a2f3c5e68b6f16e203b42e289f881df2e245bb8b87173a2ebc0778bc487f30fe45cb841301e22eaa204c41301e210245d78bc700162f8234dc67118510cf661e8c3b0d3630ac19e8c2c8d370e1c5fd844908da10e63388c26870f10e434d8407178e0e1c2048bb08d372f742038bc1176e2ee45ed8bcf14922f32203c387175a2eac1da838f86862e4a1c3c34307f22e621a1c4070d361a741c3838f0d320d0a34ec37b16c91a6e3018b748d33280434d869913f22cd428d8b328d3727f459a805916651a66599805716691a46675800719d91a3669280051a4d1a2e5008d33056234d2344cdf5079a37da341ce6512ae399a340ca051d2226f4747467d9d620cc4759440f9d72002475d440987f22e742078603074a2de21fcc4090cfa0dec1fc467d8c062dda338cc1d13fe19c460f460396de028c5b841ad979a2f3c30185fd05cd06a6042807a812727f40d48093035919e64dd86bf135119de14482ab04ed19d644b8893142519ce14d82e68cb720b42ab854e8c9b160c2c282be896b12d415f41d383a60b9a325c845140519262e3864781320b6a322c1510b95190e6dd8dbd06ca223c501464193422b544d443d785ea0f5a31fc06100ca07e231ec93d1572251231dc9bd140918e64ea88c9134118be1a780e106a918ae46088c3057d189e34089fa8c2f28041e5804f0581185632d89fe8c2317a4173460f83ba077c15c460d937222e44d5460b8e76094c4fd4609946607f2303c9fb02ea18164fd8141036e065a300c23b028207fa2ffc487047e07ea2fdc1df00f517e611d81dd027607fa2fbc3e907ce0ae22fac41b083a28422f9ca0105960f322f8c81710420b9a2f2ca0310962b1c42645cf908e280a2e6c8df1409172e11d82328b8f08ac11880a50b6f08f416d45b58bfe180450945b3922a2444487891305ce17e42fd8a128b53391448b8e468b4f253c3da893c8b2f07e451781fc80af015c5004287850e0dbc1a844e5893613922cac5570b7104164fe8a010a5e10d427482c10352036c01cc09305b500864ff86530dae1c7a00fc03913f60084011801e80633a5c2538e98804727fc39b8596803f165401c80330046007c01889fb12aa27f450082c50886232428689fe806327f42ca80330046007c29740218042007c0188595021227e451a81048ac710b42b145a393fe1d3c36887228b431cdc38f459f910621fc173459b8f6a235449e459793fe193c2c387530e4116561dc8a008b1b293c0d745819232246c509457f89b626822bec8cd11960afa2bdc7b50fa515e61628a008aef3164637457599460904652456b8bd615962f6851e8ac70a441664109821227e22a9c84f140507b60f68243057d1536329854b8c3a184a2a4c6331201151e4ea84a91209151673c83111cf5150e30e82be86cb36ec1b28dbc8a7f3914723891f12420b9a29ec10b13f1122e2458a0511721884173851d0efa239a29dc9f9146a041229cc39914ee0e5229bcd8f1b4514d6701830f1c09149e74d85268a6722dc502453185ee0e52297ca01086a0b12294c8350729138e2718ea48a4f138c75145259222243c50943cd879a2802291c91d1425147e4e889cd1425145e28b85de8a3b0a5c14d87d08a331cdc2c385ba8a2f2a642f0425b93f61cdc12d45138b2a16842ef425b8cb2096a287c7851409096e4fd868104b619fa286c6591285142e1dc8a0089ff160c2a744ed940210d416344eb8d82184a274c9fd086a12aa273c6a50d4e284a272c1e108f1138e74f83211d41138636c86d7057d136e41984da89bf1b5436982be83df07bc15f44cf93fe1cdc32784ce89bb19444a344db90620afa0d9c1b313f913662dc8aa30b6d135e44c88a11406135616f839c89a71e044dc88de89a327fc32c8724852b0a5450144cf8da21c92266ca01059229ac16242c985922802257c321095d132e1e18a008993) (ReplayFast.packedGroup 6 0x1cae3a5872b0e3d1f360db81bb09591f2e0a9870a83230f941f182b8831f063c52a81908f9306dc0dd82da8f8b027c3dec0810b951eee12985a28f7326e445f89a28f67163c2f147b1856a0adc15c4271918a231c15f426d84e209b448047af9b92372c1b28daf1b22366a3d6ce251c6d11c670b8deb08e11eae6e08dd48f2f0fdc6d8476b9b2e36c23b0cd971b551d766b88d868eb735146ad468b9a8a358232ec65d0d151d5e6548cbc8e8732a4661473b8cfa324a396cc7f19251c9e63f8c988ce319c46374415882a312a365cc3118951a6e20a8c448d2330c4622468d88de1d846eb446f888a1d746e1444587ee1d6c6d643f787ee1d5c6cc43f7879e1d0c6c443cf879e1a446b943cf879e1a346ae43cf879e0fdc222846f1a1d0f3e1e78d4687ef1a641fb873b19a91a66341872d197d1a0e340872719551a0633e8699192919f633e8683190119f6338867d18e119c6226867118b5113620a844d188d105621d8415186513264ff8175030213244fd46778d56075434d464393fe198c3a985910e3913ae32f88bd060218cc30f84ea89ff20cc2aa82f10d9615bc27f454d8602231c36b854c8a5b261429644bd93be1e5a210c4bd08410d0e1a1876a87630d0c5de83b10cee2f5221dc3430876190c5df45458a8a1a023b1c7630d011d9e2a287668f531d8c3b347a79c8639523d2ce411ca91e8e7218e528f433904729479f9c3e38ca3cece1f1c611e6e6f084748f3336e46e747959b6e373a3c9cdb91b991e466db8dcc8f1b363c6d2478b9ace35f23c3cd691afd1e162348d50878f33241e3477b99960f1a3b9cca119691dc66508cb68edf31dc645400b8016319a3b6c00b18c91dae5de843a86871dac1a18b948ed72e445d4440f9d52103a236cea7081d11267548eac88733a9c75640c18182313a1fac0c11899002e060800b18a10e1e1fa8c3481831dac21c846d089203041c38bfc8ed70fd461c476987ea30da207ceab081d138e74e84e28d033a3434047679d161a0235dce890d751d9674386ba8a8b398c2a247639cc21512301ce5f0c051a2672e86028bf739642fd44759be611d2239cdf108e514d66f785350d1237f229ac5351c151d866df875d9b521d6e6ca87579b0a1d0e6b786919ab21a361e78d4288d3345423444679a26119a223cd11088d1a2e6868444879f11bc345868d1a160f3c68d468d8d1a34a2345c68b1a6d0f1e66d83c6884b3364212440199ae100232eccd307ed11be39d846f0d22334432e8ce08d231a44677473b99761cb6653872799221a6663e868398da19f662b86719886113620a8c2e88772f4c1d844158cee19c4226843b17ea2f4420a46718ce2308233bcbbb0c872e445d2437b964a0dea23bcb2306f5103e23b840f0cfa3ada207c40f1d7d11de23b86430cfa3ad2321c40f1d7915162a28e770d0639b22a2c5451d01180e3018e750d0639aa301c5451cfd17ee2fd8e730d0639a22fdc5451cf911d623a86891c0111d629a8e0e88e711cc3448dfe88e714d4706447188e21a246fd44718a6a3822234c46908e20f3c69144718d1a34c2234c68b1a7d119e2338469079e3482234c68d1a5d119e3458d3c888f111c23383cf1a3d119e3468d2c888f1a2c69d4445888a111c1e78d1c888f1a3469544458d1634e21e3c3c7088a197467444458d2233da212c475084a197467344258d2233d2200c4730802197467244018d2233ca1fbc47107ee197467143f78d2233c21fac3f508d203045fc844687eb19c461243b18762119c222842517ed0ec63388c2286f71004301837b07ee0ec41fa869889971ee426583948b8b0bc404d85fa826f0c040be8153026d156e6dd8dbd0c8617122a7c2f10ab6153a198c33113d110fe4a1843f140102ee000867680f70bc405d809b00f5196e178865a8b070bc42c1865a8c1308ec0a086090c01152e180854a8b970bc42fd45b5829a172a2d9c90f122216d42d945958b12165229dc2f109fd144e28989f8898f099c3ae4431979e17bc5e64009886200241e084b9098d06562dd8a9f0b81064e4fd819314960652084c53b02111c8639089fe81730c1405c469f8d3e27f2350c6a113f90c9e1938a028e4b00043b8472391c22812261c33109851c7e39189fe8e231c7c4ff470f9092280a13bc00104ed150600185408e1b0c3c45a470b860204da192c32514050ca61948a0286570cac501432f865e280a1edc30f07b50cb61968a028dff0bc403d403585de00d20d7c1af13f905be184816e88970c4422541ab835627f20ccc19913f51bf60c989fa831f063c4fd4613832a27ea0cbc19713f509a61808612800f001c13442c38586280237dc8e314091bde4728a048cff19fc4fd46f391ce2812378c33113d10b2e1658a0085830b0450046ef801227ba374c72513fd1ae646e8a048207040c4fc4101820227e22efc5df13f1178e178854e8bc3178c4fc45d98bb227e22eec5e113f1176e2ed89f88a0f17744fc44278e4227fa203c71d13fd0e3e00484c682d328144b189bd0b990106020850713f5030621380c117ae03c45e68bcf17b217bc5dc8bbd174e0e3c5c68333171d030635c840717722edc0b48407176e1ae4060838f17522e44200860306f60fdc1d8869907ea2c8c5138b2482d32e8c5d38169071d03065c680c1171d167e6dd859f1b791b9e4ff871f156e))) (q (ReplayFast.packedGroup 6 0x285e50082c714d215e228bc51713f11f7e1ef87de83b304f40cd41d783ae07645084a15893e38b2507c0a106a5283639a895f0de1282e04781f89413157c1734a07820228f408149f582861ae24f9c6d113b226b21a9c35514d20d4a4f8c35905060b6a43cc78f10f127be4ff86530b4127b6029852e939f273c50249eb81420d524c8c9fd132227a650089fd009610d42bc804509d1279e024810893cb28144dc88b9139d049e11c812693c702844fc49e18e6615842dc44378af20b2421b82931201277e36289bf135926264c489fc939f1c8c55486f293931b444eb89ac938704ec11d8596937b1e3c392422f846628d411749a593fa06bc51481b0932f04f412781f69323014c082498b84ce1d344c541278226049c50848e1940a0afc13888e0931702841154989808e261e12e83ae930b22e44ea89ac930322e44c049838142040a137c08b065507be1e88063020105b60b6826f03dd26064ea84db13590a6633289fc834f1f6c0d3829905cd25fe4eb89a083b722644508a0305be0e7a0eacc5318aa07540ed82da92fb0f2c4bdc0a1069d18462f3861091e707dc05381fa80b30164500432594060c9453a832691d7120c193414f93fa053c0db81ae916b0c24173441389aa29c42094783912a227c5094763940626fc3c1470f940622d4387438788ee31044fe89fb185a224c1c38c4918b91a9e35387628f3723ac3cd447191e623ac23845fb8d4e17ea29ac8eb0a691da623b87688cbb214c32e444790a6111a233c85308cd1e16429878487eb11dc1fa497988ee0e1a20ac37b08ee1052060c47701810fde1bd885308ee0fdc6d5473b88ee0dec39d468188ee0dec340444586f6214c23b8444879f0dec23b8853079e361a34dc37b08ee1a6a34cc47706f61a62341c37b08ee1a0c65e467188ee0dec338444d88ee0dec226443b88ee0dec21d40f188ee0dec078467d88ee0dec33e8c988edf002c3b7479788ee214c1bd87968f531a9c3d445458d4e15123b3c6a70ecd180e35386028d131a9c344479f91e61e7a3cec8f30f3911ce475847288eb23ac6f1847492ef23cc70d449f91e63872215c5890b160afa1e2c89f0de1098e24f842b078a098c25c838e92eb055c385497385720f5c147834e92c31ccc4b0464393fe190c3a98665057e163c20344ef89de27fa4b7ca03057e25743ba85ce8cd31614334880892d315d465849618ea61994394495d905620b415f4371926e1c421b4c36906e228424adc6d113b22682209c3a908251c765e785ef17990d0e5018d9306ca0d0a2d1c9ff0da227fc2d1874f15661c724a6c8b90fda1bda4a0c77f05cd1cfe39f867e92730dec23b844d0aee19c43548c4089e71424279833c9257021c11e81fe924b27fc21386e90b221382491cd571af624766af891b9a82352226ac3a909a924666bb8d410eb523a627187650a4e23a2423c39f108e0aa4061476d87720b7c1a743ab929e2512005c4770eda246461f88ff0756002a48cc3f5001523fe4498c2a91e738444678e1288ef2fc40a18bf286f70dec282847691d7379c4508de491d33abc20743ab870e030213dc4f9075609ec3ea48e78d5230b2472c8910c95238e4eb88c9135909d613a890891c31ddc2e648df85220ee41ac48dd809e00f601e803491b3177c0c285d891af023c2b0832c91ab17a427e8839153a16ea469c5eb0bda284a3c1ca030f0615842e748b5953e154a2b4c9f90bce15a42ef48b38ada14ea26ec95509b90cc64a9833091631f5413d87d2915f0a2c13b427584ea2402456c2ad11570ee42c940ad815a0b6a453c5730e09229616982da876338e472541cd98a6073462a43439b3636bc6e240f1868603c41d8489d8242001a44dcd491abd224e62981bf18a9223e6dd83751b7922362518291069e2a0c1ad48899c5238e2441c9f90142040243fc43908d921f663d8c8290f30a4c1ac486f91aa21ba43bc955127908562a982150b9d21c650288bf0f02253c41e486f8eea1c92436c2af05520ae2433cd931b35216662986ab18a9214e683850f1a1104963c088e8823f047c09282da909f09a415f484d9b663722425c3c313f1212602887e0851b0a3413b4347868e0b6a384c70905cd211e1cd8a6f072d21166418c96907f15542f1483d8b9a098437944f589ea0cf2283c5e11542141a41dc94f0f02069e3e981a70fb520e627e85e90b7d20de502894f116e1fda41aca030f02272c2e7482f8a02258c3e948298ade178a408c7371021207625181590d6507460e881a70b751fde50287ed0fed205e1098219075d030e06180c5057120561178a4f0461204e3f181b09023193c394480f8db2194c40284e0901b199c203480b880e2acc38f480989ee0cf203ac7c50c1e0ae403a81f68c17182c38f4807847605343f346638cc6197c15f46578b661fb427d81948ca7195c32982be900b13e419e48038572183c3ff4801827a055438547c585f2030c3e247ff827a05c438547fd847a026411747fb8ca6152a3fcc55f0bce16f23fbca050de61bdc3be862305cd1fd645d88bd057d1fce39887f18cb21ca20e0c1c1038e12b23f7c2b90c1e04da3f6c913122a0b9a3f5c17513f618542d047e984ce1c7a3f3c233147608d22c6c9fd0b1a12aa3f2c65912a2251a3f1c25704be28423f0c03d018a05cc01a47df851e09da3eec267080d) (q (ReplayFast.packedGroup 6 0x1b841ca4b47877a14c21e7cb2f15822c246ab83ce91d300c43b388e8864b18ec5a18324968b254432c893c968726e40468a029683187c539450991921b2227ac50909e91d0e3a18400967f23243714b3d9376298259dc19108f12ce64a788bf12792cde037803b143d0f261e4838e966b22fc1d54655993a19524f6c9ed14012cce46489a88387255428641c18382070c077484b8b7a2a542e042498666161c4258538848f092412382da96630ac41998395077a161c4fc466b8cd605dc4fe4b2f98d2078c6354969991e326c4b44b2d8236040a595c75312492ca61de89f8964f285471e4b258cca1b22591ca0512261bca590c60916392c7e3ab865c963b16dc16d808b03fd0d5e1ab8a3b06b12c6e63d85751906287258cc24f12550e6e1ce8a7107352c5e1e180bf07312c561e18b13817e0e72183c30707292c4624d86b2961f280421a82ad05812c36450839e889b2c244fc8bb70e3a1132585c5b7046910ee21d8b09971a0ccc5c74ad9990a325c56c4b078a6a358a582ca03113215843254b038f6a1edc15f4b0185722bfe04f834e95fb28144a786f295f71b0436182be887710ec078871d17712be633682689597241c5658908916b050c2e6488b86de222c45a497b894625ea57bc291094625f257ac9ff0e661b9a579c9ff0d8a1b9a578c0a114e92bbe2008cad198115062a082e695db28fc7144a75869e29d41a84aeb868628fa035c32700d60cba266c79f099a11dc429837b08de376a200c79f080111a63cf84688cbb1e7c32e44258f3e10923bdc79f0ef50f1e3cf83c6879f1e7c1e748b5916a0b6a13fc27f04ed11fe064804d006911ee23d847f15392ba60ac83fa80bf016c02f834e95cf015c28883ae95cb0d64033834e894b125c25289a895c7226428085b89247359449147298b0e1ccc394487d99621954352887c95b315d4656490392022b644814adb9ad635b407688a4930b26e44c24a87828622e42694295852a280a504c42d07f50a56504829490e7280c4398a8695ab231c2a54ad1847e08e4508453d812a14f20f6c1ed0b71054611d8151045d28ae50082cb14560b1a4b5c94b12d6251a566cd6b0be235b2564ca01087a2b1e02982c091c718d413446bf8d7e238a562c43d14012a4e17d89a08b7f16fc54987f8958702841de834e8f3f333c1298ccc81831e7c0608a5b189103060608c6094b7314c62a8c4114b630fa560cd8305f63602221c443140120262c58808956f09c442746b9940a18943c086b915b2173255ac63b13720caa559ca0105060d6407b82c89563161c4fc497585a62802227c63b089e26a21f0c1dd07c225d2556c9ff155319945104aa5811a093c0fb8a5d03e900ae0158198954722e44bb40ff81b2038419640f581fe03d41964281850209da05ec17b01791c8e5028723158a1bda550c9fd02ea0eba2c7c58f0b220afa54fca0100a60f0c1604a9d837a06e45084a9b917e13844d64a998aae178a54bc2db0b6e022c036c06d1472018405c402d93f20ef40164a91878621b429c4a8f8e9e161c2ef47f18e9e161c3f84a8d867e1d3c2c3872880b337146e386a31b4e1d8202bc05900ae27e2545c63712e22402544c393075d2a1e3bf870e8a2b14541604a858a2a15e2541c95d0e4916fe2af85e70b7d250650289b90fda25344f28621128129f67258602946707f451981fe8387070c0e584ac94f7328c1238ca494f3280c1968a33065d29de24484c294cb26e44bb47738e9e101a3b8c7730ee2328c6528c9b14ca323a539ca05137617320f8c5bb03e216e2152c5cd054a1bea52bc00d00220f5c14483b9069d25de4d18ac11355204e19987108f3b35ac40f8d6c893f27f41b0835d0f9a204a23ac475093d111e23a879c8803100422343f587ea31823cfc0c118c5127e24f879e92c3127c717468d899a37046ed446988e2214c1bd84770d19119e233885308d2354a3a2c4671a9d14d62338d4c899b14d44bb44739bbe11ca221c971088627f2129c2530e8a27ea21bc4cd086d04164f481048e4b051c39244dd92e2232426e494d929a281246ec58712c121be44c8a56817b02f446e40b3816602c418683588f671ed4437472b8e5627fa2acc6c30ab21eca400c171100129b64dc88b91345172e172809f010a172a529c2ab14a519a63db86689017202c4ff46cb8ed21b2a170c2e106b529ae16f88de94d327544d54a678f02253c3e94a6393b2269a1efc3df07c20ae2530c6c51345295e2b08a5694bf17dc13b4a578f02272c4284a5387be22ba526cddd08e5292645f89b91355291e30f82688cd314443344a4592261e2448244f189e20cf21d0c3c3074120be3c0882e8f371e6c3ce451b889a19c42bb8893187d016602c851b13f914f64fc8107145614f2030c06100ca07ea520cdc5147f25dc6ec8534947b006c00985b7012a205208cc1190bde27e251cc06b00e207ea036c06900da07ea366c6cf0d9a0afa51bcbcf179a046438e89f8944f01a45134a318e9e27e2392c62b0ef21c923d5c7ab08e128be5088429037a12aa3e1c7c31ad928a62d48e391c4638a2513c06d03f1288e4ff87470e5e1c7a510c9ff080e2a9437442b18562280250fc0f705b5287664b8cac8e7f27ec280873e833700fc0dd819a8b6f08ec2db4a1b85d6120c23c4419940a18842e6415782ae106250cc7ed1211) (ReplayFast.packedGroup 6 0xf3a3a0c9530e820f1235dc835150221ba293c5450bf600c435d84490a4e103a0ebc1d705b52e6e3a5871e9733163c3b94b978afa1b1a445c2b111152e561848ada9727234c42541a5834a27e25c8c6a5191d2d1e5a3865c833306640a185cc971f06b45b34a07940e27e25b8cb7113f12c4e1de8b1293d70ef44f54b8784ba0402503c0a104ba281a5b9c9611c792d1e5c287568d7b1af45b9453393fa3104449868080eb01d422185330d8d01d603a89ff0cca27f421e8a0095ff2bfc05f8a3096030ac44558a0095ff0ccc2034ae58aea32b233bc443117e1b1c3328676958b18ac4a24ab38f6e1b32532c03f0331270e3708b4692673314212488b8a1614c2401ce45122e391a3f0c37511151dfe19f87018d9a1d3c5104677958a27f22acc33f0c56250a2a7c045143d118662e8b5488b30f5c5804451917e2992191c67718a90bfe17f8afe840335d45ac407580ea110c4ff87011409069612e83ea82631a442bb4075888604c4221807505622974502419d8562087a098c9fb0cd614cc363412b83ca079c15c40759402069410f844300ea2974502407588862e1c567893300ea050c269407594020ee40d289ff064628b417b89fb0fc21ed419f849b15660bc433686650f6e118425884290262093c03a8a01085228b4098824f033a06dc0dc81bb08b22acc16d808715ca0da41448355057201940f287ff08a2080203ac199007e16dc3bf814d0db605bc12e825713f204ac2c789c304ba27e4178824f0d9a088452b856d1006153c2ac845100e9270e16487030512028c15c88030ab211444e14b878a661b1a3bfc2db091a0da403785e584ae001a22dc06500e20d4a22cc45b08b22dd43ff82b8864727f459288b71409087e17b88aa834b27fc5c385e5088628143808443140a29741588a01145a1e044a788b711320bdc24d89b90efe1bcc2e688b5122a2cc419181a505ce157c10f432391321b7c17b89b903c228041dc8ab3073e0c8c047855f0fda000c27e85b717220652191cb8f0645087e10f88509723094c0ff4b8f84a6212a5c6c1dd1717054c3594ac38da228820fcc1f9149607ea459c577190917964ff84430bca2814380c8c90d8e19bc5368a5d0f6a13822f2cb8713fe0bdc0f0849b0a66110c2588131140210a450083b90d8e19bc3368899140a29743da8b030856155c38085e501462a6427045e5902a0d5411c8ad101de0dac2f24703902a18bc2db47018b12155c36788b3153227e4381870115862e261498900970f27fc4fe86650a661b225c2c5770e592e0e16f8b81895a12323cecd6b1ada1e7440d8a1296ff36ec6de888f11152df62fd88918d76149a445c891111512d64fe833b09692dee6ba8b591b35080e1018205069d2de66b582d31ad9246648c8b5891cb26e447246eb8f022bf2191c84b0d621bac19146ab98a631540ea83050d552aa64ff874d15510c8e241832303ed191e6d78a40891b0d641aa82830c8d10064dc89ac85773304200407f80fe1bfa095c2bb06b204ac246446183ca079c2308b7505712dde4fd81bb0066064a5bac28904ed12360898a1082571234095835894bb22dc1d546998d32197228bc0a30a2d0276063809d0201262e27e87d48f3f099c3a6898b14ba028411640599b3a36bc02c879f1b892dce31a8a46906f28144e588368d7f26fc35f4b718142281a5b7c58f15752db6125800696d715bc2ac4abb8ea613bc55d842696d31edc2704b679a820f3a4efc8c913aa277a3aec75b0eb91dd63ba89bc94c326fc5304b6589be22ca1bdc37b088a369c35187aa96c7201c3244b61812a0b6a383c9d70e0d13ee27d85e903291fc636887f096bf27fc57d8af48c971e043254b5b8d9e2d6a3f2c8b70fc92b0661f8ac113f92d7631785c68ef3173c3bc842a96b715c454c4ac18d362b02384c5870e1129f63d08a1514f92d3e30188e8906b158441a4b2f91321e043e947658a8a1aec3b24b09911e0b6c6dd836f1b791c2e0f2870a930b20944c24ac18aee239c23849199aae352c6af89188ddf22a43774a7d9c7a38a44b7ce4f1c7229f447449398aae22ca472c7810b9d188e502815d02c2188c4a6477f940a1dfc591429590e60a5243fc55f11c91ece1ba82da8d5b129c24d860c8d571aac35682e687c304f41f042479946091c65244f1867e13c415f470b827a1c2a3c7c89912dd010e412878f0f65007e00f80428e0f2d3c15f427584ea1c1a429c7ab06f61e7e1b28d908ecb00c4293887e8a371d9429344cd85ee22b223bc2530e2111c65978b090a3511be5608b2f16121332234cac116122cbc234437b95822c24597879f08e2214c1bd847708de37523cbcb2f161224e23aecac10eb91e36560878c8a6f2b0429b4415961210521fbcac116122cbc3cf83f68e772c24597873a8d032c245978680888b2b045978b090f3e111234dcb090d351a665848b2f0d311a0e5848b2f0d0519c65848b2f0ce103c658480f08aef2cbc2bb467d965e2c2433e476f965e1dba005cb2f001631dc64644e395822cbc584879f0f2d00c601884e28a4f00c42934b599582362a5abcb2f18e92d565978c7296a72b046c64b51867e251a41ac89910692d3e2be86351201010e02180349487161c30885c28e1327e41e18394872f0e5c521839e8e0f1c1c3844b4d812a040a545c9dd15152d2e199871e9693)))) (q (q (ReplayFast.packedGroup 6 0x1fd60ba87398f9206d210fc0bd057100d65028781043e22ac17d89b917b200d446789cf134626ac36c88ed0fc900d645582f505f22f0410f8a0513720b7c17d83b90f021ee445f81e300691ae639c889689f7097c1e440ed84021fd45bc80ed048e2c7a20cc25d0db905f60ad890282772264417407985262a7a03bc9cb0d7100de1568435083227e41e58053178604ec05a84fb140a2ed44fc83cb00a610d4050825d034a040c0be86e100ee01e411a81b5006e16da35cca0512c61ae25e5c3b900a6028412e86e10219106609d88cf0a1e2f2c39b858708312f2e27d813b1796233c2878a051372273c30688ed092a1b6436b87e4979704ec2068ae0883310642808194975f1b144df849480db16dc03682da82770ee45e58ae513f2014c0d2825d013a02840818737066604ea4c2c9f9130a2eba09dc9f9019210d40298bc304ba226428085bb153e261408d80b105b604ec3704bdd89462f725e5cbdf0db21b5c2878bca97bf19645ef4be18f3a0802104c209042e07f25efc7371775176e2ee8aa70bb52f761488ae897b71cdc4da4bd9940a258c30e88c709a52f5e37081ee94c71b445314bd597820ae402884be936b10ac38841c5838a0b6a44bc89713692f4e370839c97a3030c1ce44198a02226450289b912c6273c20c87d1053618424dac9b50de12f2e44c8bbe815302a40fa4a81950204025e4c7370b0e1c8222dc45b05b52f1e12e84be978305fc5e0468f82b61a3c1d74b49829a08da400c1e510012b964fc805304ba2d2209dc13b0fdd207e40f8a128a07281431089150df50eb61e08398842b036407382c680db021c0364035855a28144b1875f0832050c09b87ef0186014401a83ad0a5e140c10a8ae4892703cc2db43c989260f222ecc05700a617620f9c1f30fcd11b64e5846c978b12645744a1d9906287415d437f8e9e0dfa254c4a913792b3e4fc8093159d2f0e06c80e7059914f64fc810f0a792ef606c80e705852d264fc83cb16e117164fc8053093606940508a570dc105f64fc817f02fa0ae437085c48b7f0f0c5a444fb85ee12ec27d82ad0e12196439b850f072e228401087110db22efa27dc9f9177a0ab425d87090e6e13ec50289510b7d2f060be82b8977f14044aa8b030fa516fe1dc8941073e22842df4bbd855a12ec10f404380861e225a8c6c50e622eea3f2cb030fc92b8617d88aa8c3f253c45b8b50892b269c57089a28467272c30f8a470ac21ccc0ad849504652eee3888aa70dd12ed645c86e2976732b42124b978f6e2abe19f8b969217242c5578906976313f42f485ba9123162c4484baf82360b6a5d5c82d10560cfc5d54ba9905a20ac19f8ba8975b1b444eb8b329757266c49d4ba993361b1a569cad316092e9e6bc878c8d4b2c7c35287f090a70fdc4294b9585522dd2265cb0309960c043704b8b95b60c14566430385520c0a03fc07f0571103e2158af4806300c42074a1b83c2286a358c08f0d61069e10a81a70aa5075e1b781d688e73714239495992b2243c3794b6580b211ca2dec72f0b790e8605f83a096bb1d146b14193807e064a0f5cb95159901ee0f5807a96b7149450989590df5213e331884e87c332e415d417982f20f82272c48305c613925a9c47703ed2b962f887d08feb352c6a0888488db0afc3fa861f0b9907a624d81e917150c4e30c826886170c2c1898354887310e423649e184ba02841de8b5c85ff126c17f45cf8aae173a448c89909ee27823d6c0f10d210dd66bc8b5686d7120c04681fa83af0dd41b581d68bf738ac71c8e510d121514018840f112217ec7268e210f592a0e6a08884915f31ec641872715c9221e6da8dc8910b1a2c5ac8d570eb5149e72585268fe331ec3408575163d15062c48b5a86470c8c6294531877214c2181c303115d0a7e0a3813516c90a76442829d110e0a7c2a04785827e052c54144678e6e1fc21e3c3c708cd1dee3bd878488930f1c3c240318062112221cc03108711e365a9878c97332d4c6d04b5796a6367a1fac3f516ad03060608b56884b331c2124b5598be2d525b7cb9913fd1c0638089fe95772dbc4ff470986661c22472c8e51405027604e89f8951f2aec4ff49f7951e27e241ac36309460b7c1dc809905220d6a392c13f0e490fb646783ec8d7b22f435e4757906a280a290c05713ee14821f8c05707e10fce14983f280b301641a1465d8eae19725cfc57d173d279e4fc811113cd079e2418aa48103079c04081f693bb050c3af48a7817e28c438f41a98dc206a4548481993ba18d4453470d903216cc3868524969b16cc3f6855f10952b6613e8276959f12741e844f18856061427845c581360402048c0850b8901fe048807e941705cc0b882b88d071a0c32e40b9811602e24c2c9f902322d3246cc22b00ca08ca3ecccad0e851ece3d98ad88353026c0d445b9974a094c5258a0b0b711e2627089848ebf28144a787810b9918c63ec8acf0fa114b6296875e8ad327e42b989dd0ad2177c46c87ed1596242c31887890c212e963048483152d2e860b582be973f2c0c3ba82be973b15dc39347578e7615d43ab47658d1217ec3b24a25916e2812309c197144a184a1c3c38716a922361dc888c97231ba4553871096b335dc5ac4ac5929e19b43378b0315892a0613386e892a71d3451047b3972232b2143c2870f6521be4fe8c411126) (q (ReplayFast.packedGroup 6 0x13841308057115a395c15683a910c6050c4fe84350966105c25581c9039e09ac1d984c7142109ae082839b01a224aa0c3c9fb12aa20cc41889ff067e140439b862700d627f411d8e5714020ab456b88250a5a12e42598417030e1b5c5dd881313f2055c02983c30209061e4fe833f0e6e08ec4aa8e57086a0ab417d82bf16062f6c21582611332263c3908057030e251c1e2826b095612fc34782a3054e07240e783f10bae19342e885d5114222543c1832114220ecc21b8b0f00720a4c2c089048a5b01ac4fd8955106620c44ff833f0a021cdc3138e5714020ab417d87090e220084390899909c22c0c135894704c20a9c0c383f10c9a0ee458644c795a2121c1a443f1898e14b41f843a593f60e944aa861a84ab09545d0422d874e0e8c54e406780e2019c116423b84ce097449289f882df08ec0db816e8a4708f42914bfb8976126450d4ac38a1e22d21a3cdbd111e0d1a54ac0e1058d218e25c83c1073d13d63db84f50fd9217e42f88630bb922c671488b0951705d44fd45858b0a09842e4884a92df1b144dd89a88d0f1a1c34248b19c6a16a44b7481b855a28023b9c9ff067e1b4419987728c9b0afc581864d09ee22c430885ba8e0f280415687068faf012c255406b90ca01aa2a7c50f0fad00e602b89f90c220b9c2ef884b060a099c0478ae70956024c01c854f042a0cb239fcac313fd1c1e21a8a9e8c37186c39f406b906620c44ff833f0da201ac4fd8bdb09821874502415793f20f0c02981ee80d7395c03589ff0e0e1b444198831067e28844fe817514020ab40ab8a00901312cc261470793fe1b44419883112a5148e04581f4850309e41404297952a1f5a015c7c905b600ac255426f9406121c1c0826e84c31edc19f880880d7232454589fd104a280c4198ad705f620c472b8bfb04c204e44ff833f0da22dbc4fc8297097629c42058417166618ec404858b04ba015c38882530e66280454f83c3020a07bc1c6806a852f20c44ff826110660cfc5fd8ad705f627fc368813916de27e44648a8b13fa395c51088090b1613dc12e87470ea2015c38887eb0e7a280454589fd1cae0ab421a83c30d1e2c34480890513da04144938967060a01bc3ea898b1036148a130c8c915ae136c31a89051cae20c441987071262137c1348261124e2fec545882514060bec14b84bb1666236c502429793fe280415689fd0e0228845ca89f904ce1fac02983c3161a2ff4037c06f052e1f6a5fec9fd0a5e0414182898b85ce17c44c54bfb9cae1edc497870697f3280c24182eb064d2fde0f08ad103f92f4e4ff873315f62eea49fc3c317a500de2c681b1009600da139c273127d2f5e3478a3994aa06aa039c363065501ae045806b065602c40388a390dc201cc0fa4b1587522c520abc9fd04ce1d3c0ab89f90786014c0828b5317ad18060f186c50c012fd645f8b4494c701ac2a7832e94bf298c56e895a8107297c15c407b810601ea5f9c62513761bda5f8c29305810f5650083b907a92fbe04581f890ef196443b4bed8c76120c4d442fd8022003417e849b069d170650083cd0be628b41644195832a17042dd808f11420c9a5f5c94f0c7923364ff858715e9199e33389fe826330fc4fe89fb18561aa409848818cb227ea2a4c8cd12e2152243dc87b1102284a4dec777137904564fc8115076e041a4bec29312f92d4e500842d05160b02117c50f065101f62db82db0b2e01f41174b4981422052539c23b169126962878a78808b097429e4039808a00e2052c9fd05b61f2405289a4859f0b3c56846e580a21632114c14304522d4a0c9c19305b508de0ac825d046d0dce3128a7283af0dcc0eb421f8dca087a5f4c1b7029a06c2406c175101a27f2563ca0107962b1a56fc9fd02ea10d45cf487d8c66213a14dc9fd086a014c20c427395be24f2037c27305362412031c06f00c60d5231bcc8312d2327443e422b82b618dc1154be78032004c04b84ad06a90e56199839492f70f5c4bd4be593f20ae4370804f03dd1bae3758a048f670ac459c467d88761da46248461190a19f43d9857692a7198c4a948e98d1223a25f1c4bb0c812e1e370809087430ea41d04a4391ee38d237fc9fb037600fc0cc415f82be13f45214683991e1a0a04dc9f901362e1a309c61313f5174e44c85948acf159c2f141d585b2112a0e6c0850dfd07166298c5503aa27ec35489fd039a0712080c0a30ba604025efc14d0d6525fe368897e97871b444d0427b84f60b9a5cfc1bb00961632198c73d13660cc2549c2eb15252e561568248915f0ef41cd457788761da462484610d2215dc4578c7b0d0215d43a1472596061c9415f4035855a00d203bc0771409194e3298b50914b26e4452481f9036207a408c7531021229613889a285bb0b744524b79890a2e7a543c57901b60b024f2c91512091a3e133868e939f078c4f7494185ea2e52467c5370f21225e0f088149043054c37047e585262412247ca050c3a22f42e641d183c2123c11f8230806b28143c08963006a1cdc44c85010fa207444fc8053079627b4410894103e20ccc0d241d1940a258c3c08035113214043e887370b0e07c40e88940806f053416d4035806a225c5ec8a050f02183453689e511da1b643f24035940a258c5ec8035006e0bec4ae82ef0f8a10345028b75150e1fba44bc4bb006920be2db82d515a1) (ReplayFast.packedGroup 6 0x16f2146c63b13762d0c4cb427d895a0d5a11dc8bf17d5088e165802f058100b64fc80a10059017602a805d03f1085e45f8b3c842b15442b3418f831e27ea104ca05117226ec3fb41c9917229a20dfc4a7117226b20cac9ff004219642708bda83170a1407e41878886250a036c06d140504c65608130825304a41ae87e281fb28041648a2d059501b624181e114060234193832b11e603cc03640e3965627fa037c33315e5002603789f9106200243348082815b18a430c884e810727fc3a984e1155901be0048825140620cc56b82fb1062020c05689ff106220cc004833b131e2634556806f0f6e09843498947129e2812037c00913fe263426d8a0512e201ba056c8c9066602b4500833b140a253c4b889470f6e2d7c72b89ff055a1edc58184e113522fb425d81e107ce2fec1cb86330a92213c146831f045102b64ff86e106022c0c4b8861f140902564ff86c515e901ae4b8806a810700244b88e57001220cc04187b7160624d4502883115ae28044ff84e107860ab429484bb00de26a2041c009106220cc19d88c9128e253c502406f906213844198ad70c6621f446d8865121901ae319887d11b62422034c3c317c900e67258e83169d00ae1568b148013232472b89fd030e05d45008435055a209456b82fb001227e412e805308320f0c5e38be91542056c03c84370e0e04144808905060a055c04a8927125e1b8408180b100d22cdc19688a100de262c48a8a04801327fc00486c5106620c419f87331775002672b8a01030e2b7c4fe8175106620c44ff833f086a209417d85870012097c11d87dd04a6078c36b84e116060bbc27b826100ae163416b894f140900264ff858713fa061c72b8175106620c419f8a01086a0ab44128a0315ae0bec00481e30dae138458184f704c2015c573858d097e056c0158487091228144a78a4504fa2a741d98b0f020a0a4c18284f5120900ae02b8e5715be0cfc4fe8435055a00ac129824f124a16142e4808f032a07e410a85b6805727f472b8175086a2fa456f82ad14062a5c00d83b90209002650288251b2635040358c4113fa061c44983f5007230b44bc8c4908c232244b48c8f1636109429a800b0ee21dec72b8c7b140606fc1d483e11a9235943c3853712462d5c5d183a311420e9c56b89ff17da161c4198831067e11dc500843502ea2fa438e857515be0ab46e882fb0106209450181bf07460e9c56b89ff17da061c2c3883310620cfc23b89fd1cae280421a817517d200e415681430a4600ac15182230b1a2a840de820900122a74568837d095e03f407140838316085c02b805304c22edc26d8ab70d320c040ad88850362366c6da879901060b6c54b888f011607843078dc91d0632e45268e21079e11d450a876b095a37141948a3f016a38a40568e3f0f4e072210bce57067e062c4a78a0317da27f421a817517d22b7c156858d15421b740ad8af9156e2c0c27b87d50fa6143c10b82d3054a0b1c15c80e10641085e50182db152e022c10b832900120a9a16bc435055a280c16b8a030c12121c11f85ff152e07f4042821506fa04f415c8a79054a22843ea42d7845a0b5c259833c85af0ab45018a9d045a0ecc297811305ae0cba19ec41d14ed0cbe2a78a7884fb0ab44fe84b907822c3c586829313ca2ff2041c89318f615d41d48ba31cae200c0418cb9079d020e156876b1b96293423a833d001e09e4529827d1c6a020c3d08e831c42285471e84ad065e072219ec60f057202142ff822d09420022197cdbb14810c860428328854f0e0454e42a585a609f416340e381c60b1a151c08503be07da0dfc82514062b5c4ff8bed030e161c4198831067e11dc4fe8e57140210d40ba8be915be0ab417d82a50116021416d82a3140a088c72b82fb14020ab443189fd030e05d4419883113fe0cfc21a88251406062c153833f1406395c0ad8153156e0ae4130827904fa015c0df832e854f2a840d88057037a06e413084db06020ae413c8ad9065e1034201837d06ee130c50842a594062fb42c3847713fa395c0ba8be9064e0cac502850f01e6253c2db82db03ea0c141c28143116a288437d82a513661d2c3ac8b5b0fda228c44a870c854727f472b817517d2163410a832f14c62a52111c00513fe161c72b8a01055a27f44128a0310662b5c17d883100ae014c028826109b60c0430c82230572184413c827d14a6217c041890511b626a20dfc0f709d9062e4fe843505de014455b815b1541062656885f5153a112a01cc833106227fc19f803909c21cdc5dd4039837e28040c38833106227fc4128ad705f627f472b8175086a1edc27c8591067e0cf402b858d036e06240c581b9037a13cc09c895515be0ab45018b5100720ab41518a0280731cdc5e489cf0c9a17442ea85d70b0a2c74450808f000a03fc01c84ec837f395c500818713fa05d4419883113fe0cfc21a82a70f6e13e42c8833d00ae16340df833f09f2255439b86850c422812153c833106227fc19f84e10e6e2eea151c3a9154a0234431848709122fb450881e307662c7407f8b0e830f27fc12d818684d7281445f8bec84b727ec4aa850104b5073e19f82bf1606163c40240ad850220d40568bdc8393281471088b0830f27ec4aa8833106227fc19f89fd1cae2804156882514060bec26087370a0208ec3138187162a27e45dd8b5103c6))) (q (q (ReplayFast.packedGroup 6 0x19a4041492594020f0c408492394021c1c15683c300a6036c29742ab94020a2415582c08d5327f461f86a9116115ee31b8932895f253c3bb857a83fb1ed425740a793f6050405381fc922b18ec2418bac82fb12b45c084a702f92436009801b152d235646a8196826304c439641b5836a11022e9c5010e6e04ec2e98b028883126c48643c988820f22489c099005208c2486c2e31701240e0da89fc82fb12341ab8a3b05260a0c0be8b0a81ab0a2406a83568e7b1cbc39e8a1291df19944b8894685cf281444c87810ff22ec441e82e691972d0450247998f3236ea400c3e510011e1e3c38d571ac50cee19d8b7885fb0f2c050828905f91a4621d8690821f037c085410d821e025c08648bb93fa05644c348b1989211823a1c743140902b609c814502961b5c05648af90da2c52453c283140113ee25b84fa914b0ab4032c8c91649017e64d8cb0804b2804148849700be0092014c06500e20d52012c3e5032200a401282c09037206c502432593720c923ebc2ad0fad223e19f8b03167117de2fb84e484fb0b7c13e487d940227f456f82ad0f2e0b6a35ecc7b0aea1a620a4c1490365170e2b085c2846719b445b86bd046521ee02b82b105220ee421e82c090bf1cf41e24577988227f44fd8c2d0aed213e308855c83b70ab40ed48498da226a2414c63b16860c9a413c51f142626bc4d64823940a26e4375481b828627d456e86fa8a1b110c21a850c8efb281445b87ed05ce1df457e445185be0bdc17d845114050826253849b135106d60a681b70361065e10485e70ab902ae02581bb0369029e05380ab032d1576399855c902328041458ac88fff1ffc4fe46e78dce27ea33fc143027a19fa402c915116e24123ffc43d075d18b60a987fe862718b418947f789ee2cba0fdc1fb03fe18ec4ee47d7856229723eac6d70db21384581861f026a110c28a47b3960608ea2f6ca011aae2b6c3c545df93f217b445185de8e871bcc55586fa8e771cec2ba87428d7b19b435e406793fa06c403387c88a0f141c4fc46ef93b61d644b686ee8f4f110c544479990f636f22bbc8930aed1e5e07b80fc8f0b0ee45c1444f8886070a067c4a7089d00a606780290571131644c84c48abb1574425404793f2011c5964775906620a20e0c1c1006d1c2e4fe81bb0fad076e1dc81da8dcf140433f45f3960613722d0c7b707f313dc533430794020b6c16e82850be508ae2218a16811327e44cf82fb09760ab41e189ff072a0c1c06380c90bee08ac3f583b513f602241fc86e102aa1c2a044c99f05f612ec1e182ad072a0ed404489fa845727e411589fc87f3014c1e182ad16a50ed64ff86590b4108ae17d84bb13fe0f0c1568395133e1b9c39b89fb03c2022425d82fb0ce2031c06485f7133626544cf849708f22fb41fc8af6811308ac1568435153e12ec33880c7019217dc1568a05076a255c029817505f60e5c45083cb1336265414982890dc204ac044870b02b624144818915122624bc12e8bfc845727f40f08089897619c406380c90bee0bec4ca899f155a25c40508267093613941158a03140a240c412897c80e7280c04480728ca71e9c2fd44ed8ca627fa0bfc4a312e501364fe817f009a13b23a0c9fd0f9a06c2386c91715f9147617184ad06b509963a9826707d5074e13287d10a3a074a378c99114010fc646583f0836327f40d88a2d0365194632888c912e2250a33ec8bf0cf9167e2cf800306411b764da89fe8d7309c459e469389b627ca342c82b1149007e15b801e8cfb26ec1794679808e042a1b9c96306e519c615685308c5718ec22989a88a832f3c2a08bcc8c5328041e582911591189e4788e348c4319ac2218ab9098d0dce1b98a048c3727545348abd1341186651f83651b890e8625d82ad074102e604c80b88c2b22fc33c4401904a22fc20045eb85220f2c1ad406393f2126c050825d0c5e040c03182da89a7050c26945db913227144af873d0de1175e0ad8b1087070e0c43b45d58d8a1ccc3f44459894611621d0c2eb074116f60a5814502862adc502438f89720e3a2c2c55510950a5e14b87da87770ccc2c38b2907350e3e1dd838e8b03126c246457f92ba29822b3c4db0c710f5640d83d4826310ec09844718f2e11c44fd45518dce1c4438f89fd04ce014c1d7861502ee27ea2a7c5870abe22642f385498a021cdc2e1441f915a2802035c62b00d50fd61fa8c53018225e46168c2b14b23152121c957083d08ce3608232806f00dc4fe4229848608a22a0c5ef130914b65ea89fc8a531b44546406980d227e2291c6710cf9057e4a989fe82bb05740af40ed81da280227ccbdb13fd12a60a384a8881f103c4ff44f58666229a1d2c6c511b909860a583a4826b04d413044f397e62812276cbc713f9131e5cf89fc808b01144fc44c397d227f225fc2ad0f6512be45d89bc8663227c198448785f622ba225cb5113fd10de2c3881086ff0dfc4fc4425979227fa20cc95914090fc6411877487c320944ef42f393522b5c4d1407b85e601ea1e0c2b117e104061338100870b259435c43818bb627e21a3c2af10910ace5dd89fe817b0acc05e433d936e1d02181c3e306050cee4138540865f209c5b54321868e36ea16bc13f029627542bf42d389460d42164c9ff0d8a1ccc5dd42a79192281459c8a5d137219bc37588ed11de1e1454d42a58bd6) (ReplayFast.packedGroup 6 0x19464ba87da8c3727e45db871d0d35133e23088ff01e1122e26d861a86bf0ee400b828304f907061b1835f03810fbe5c288ff0e590fb61f78a0084872554464893d0f6e166c32889fd1402090c1f681a4884318ec245894c87df0a0c08443ed93fe161c0ca42439192255449e87b70b3627fc2708333076904b64fc825d1305035614480fc816f27fc49189fd0e9a133a05acae5068e0ee416f83a913fe22fc15c886d000202dc05a80d5129e0d8c1af87cd025a1b5c33688f5006e1d4c4b2869c825b1f341af8363129e2b944ff88bf025a19bc47a80370c862aec0f18609095a088a096c325129e2b944ff88bf09c2190c10488470362240c01b840d02b22e04286842907da00fc1f786fd084204b412148f5888610d44a148c7837606dc3c2412592c604921b6c9b9004e27221b3c7c906ce0db454e45518aa228c438f42cf859e0b642db482f9266254a167c2cf105d229639d896890fb323c2ba8c971765101e33284068f1f1e3c50140f181e211845aa8a5b0f5920a615e8c4916aa1aa461687ac8eaf280c3c089cb15a61d5a16ac76f05a90e4e393873b0ee225a41c941b5836a27f2413c8b9104d105615e84148f4f35ec5ab478d9af62e623c3cd7b0f191d163a287868f2f1d146b245358a6a1e1a3b4c5351ac90aee65782ba87eb0fd4643400b87ea002a060c0c1190d1cee0608c888e4f0304005447188e21c9a396c4710e591b2e2388c84887710ec36544b588761da2078c0f10d9504e64fe8139029605144b884b4887f10fc4be407f8dc201fa291c5230e7505565288a0107a60554436465f8d82197a1f4c40d07d116f609c85bc8067126c01941ab92e206aa36ac665132d192e3258a028d930ab449a44e989d227f2342c01912191a064b887a68c5b26e4414457b938e28321b9c373140914c60a38684818f129c5a44091818e0242225c44b13fd12a609f84a889f720b436a40fb84ce028c07d85e0815b231c0564313917a0c4a1f8c1dd0c59007e064801e87a31ed41f84135827e04d2130c14504c10f1e36186c116050b563b882d4872724cc1e342d58af60f1a15ec0f10ed1017e647857500bd074626d895a831f00d4545412f82f205fa044c8b9041100ce2538b32804f00cc0138089140100ce4ff8033004e27e44de899b105a20ac19f8ba908860e4c36481ab13fa054c4fe89f9077a0274500886d158e0a245f286e111ea0f42019c99f105a20ac13389ff067e1a84203402f805e0b6a012c0251115009e4ff89bd133e2094416882b05f6009c019895c824f0a0c3cb848c80b705c40a981b2806719bc350866913fa07843ee8b6f10fa223c5024027827227fc3508681137a266c4cf8825105a20ac17d833f08ee0784093812f04ce1d3c3a9802713fa05d449e8bab1402255c22183b9006612fc50240339226012c50b89b5006616f40c7402783c2209424d8027060204e44ff89bd133e20b441582fb14020ee402d886d114a027c17f89fd0e060af4263405b94020cfc35085310976101c277826700b504be19f8406824f0ac44e781e1104a009c4cf89ff105620b419f89bd0d4211dc09c82fb1116114c25d84b70962101c27782670e9e27f450083b91752110c489804b142e26d416c82d50b7a2fda02dc3b9155e27f40f08443098e244a013c99f13fe1a84415882d067e27144e781e1137a1a044cd882505f61f7450083b912ca1d3c277887d1752110c27d8027097e2812013c443140225943ee849b08ee0c0409c8913098e012c1118027142e26d414482b900662be42de805b00aa063c1a981d1046208a409781269227201c500849b0c921604453879690fb201c24d8a010772244c156817513d219242c0828310f9273e4ff882b105a0cfc09c8bd2938b13bc4fe4681933e20b441589ff0d4227ba232c68108c926f64fd882b105a267c4ff86a113dd02461768090813727e41e1809a83570e4c22189fd035629543d349b593fa099c0ad8bd6932f1d3439f46338c661532352c08d090607944cb4683960621da232c6a50d050e661ce84650731026e4fc8053013526661588b151401264617b84bb115923d650082c1058a0a24049817305711a8650085870d41147600e851c8d430ccc0d289fd0d420ccc25d86708d43232459241a593f2014c0d2469f93fa1a8434f805704c91bde47a86f6931f12ec5d7444b8cb2112a4c6c9fd087a056445d825d00a628e2325c9cb0c95104e1dc84128953052c26d84a8875b0ab425c83ac8a2327e428887530a0d168e4ff85870b45262e28081f0817308f41b180b888f32c3428c41a7907a069a168c9f914021c1c02981a505121b82084ca0105a20b2a03fc3d700fd00be017803b02110f7624184bb07ba11e23adcb591aae1d6a4c3c25f079122ee4fe8053087a22ea32fc65f0e51261606489f8849327fc12487330e2125f649e82b107a524e64198a5e901327fc011803513f91b5636a8938856b0ad45c387b086fb0df41bb8a9c84a3122412883a71011106650289b9083113a602984e892e702342ff466193fe198436b84ee92cb0ccc203494b92ce252c4a3410793f20ef4083495994720eba4a9c7871a8214d228ec0170506147249ac2b117d51046436893e87d30fa420889c281b7110c4b883930b1a0b044fe857901b61f223f3c7e70b6e24be16882ce87a728041dc83d2924f)) (q (ReplayFast.packedGroup 6 0x1ccc2b086b306760bdc4fc83bd0b0a011c42542c3929e280452e84430e16024c16d88a70ca20b0a359c9fb05ee27e41de869504ce015c11980a1025a126c36d835a8d531ccc02b850a8d3f0cbc5bc46678d421c421c8c00d13f627e41de82670e660f8444c85850a16220c44887190cda05dc1c886df008e1a6a324c3090841189634f8b3e8c3f056421e815682332814031894f0c3e2a9c08c8a0305be1a5413380571376022450083b9059205dc0b5866d0db6260446387850366000c0a981970752211a311ca3708410d6e500828905520d6c59b80fc8c3f1ccc5008a051376018c4fc83bd0232280c16f869500ae187c0b5866d130205dc5018a011376018c13389f9077a0b7c05088830112283c52b88210e81187e25f8582821f253c4dd862313f2028409686db01120d5408784ad00061df2031c9fb0c4a1302023c9f901421b6c02380628ba30ab40f84583872a1c42285c9f901421924388415593f20ef404e8155001e282a119c9f9077a07a437088828233099c399856102322a9c2e485d108ae212c0b38a051396187c4e5803303c208cc17b8583004e0afc35d87250a1621e230fc2171666160c17d882b12ba2c0430f833f11f2199a0c2c86d1155046644c8119030a27e41de826700ae1614096810f106d1a7e01386be823327e41de826700ae0ccc441409793f2025c08c810285f31e5c17c44579132115a34dc95d175d05260db81488cff20b45d741cf93f618940e7455d8142126c44b4155940205543ff4185830a060c22b410f8bfa1572069c0d3021d19e628e87c88ce322e44b743b78db602dc50382db008e212a08bc9f9012e045c1db81028ccf22f45234653917a1fea324c9f906660ef454045b5894e16d43244299888610b414c440f89d6103a1b6c8b906da2ed20f9c30f03e517c63208027135907ce61f89fd176e2e8c38e869b03e500be0f7802e8b9f323c2ba8b4680ab01544ff45cb923a1e9a2e3c5751439170e64b85a38aea2bba2c9cc7b0d3916164fc83bd16e1142604688ea8a0712b416f835a89cf2b445b644dd9606299a26cc66d127913163998584853310f414c893a891f280415686f088ff35243b444578e66170a227c2bf067e238a21dc4bb0ce110de6a5868a815f258471e8652815302bc05443238e5a2e1451b832288632d8458541818302199c4fe4425913223920f9c9f9176e10c40f940599b4e0162210cadb1401105e50082ad0c510fb6418895a87d70bd43c343cb8b0e1fac4fe8753086e20344fd43bb8b0e1cbc5cd43af88a6115c2c943858e360e1428489fc870b0ccc2c381a514010df60ca86a918590d6614884a307962bc21a0c23d17dd0c3e61f882885f31e9c17acd571abd0b1e1638a6f05850b964fc83c313cd0b4612789fb10ee27fa027c9f9009e0faa0e6c09f05ca0732132ca03105a173a117c49b05ee0d52112c7c5057107ce45988e70d95073e4fd89630dcd00460a281470db213e2007ca010022003c4368924822327e408886788347068c4ff41c3888625c404982c48347068c17b82df14060bec59f81cf05f20bd40f982ad03860bbc23f84e10a0a22642578a0483e70b7c50182fb039e1b5c36c8b03054d070e15c8b8d0d5a28120d1c2f705be280c12e81cf03c62cfc46482f905ea014c1e58bc1141627ec0f881f3100e23240d183410582110c0e141a38d6628f40d182c483e72f2c5c68341089e0b020f8c2b110ed073e50282df14060bdc17d8a6c832b10ec2308b5514b61a420b4c9ff0cca2a3a0abc95913f904de4fe83af0b1a097c1be87c8816f088411281b280ab1a84579402d93f20f0c0ab400d805a280c16f8243081a105c2058a71096612e40ca826500aa090c25d84b9096629c42058417081a00b40ca826504ce27f450182df13fe28041dc8955119202341d480b715ca1f140e0832d0656143c31d8169091e050c09b81e30db200340a981f30f95003600687ef00020aac02b81ce826f280c1d482df011a28041328267038227f43e283b9119204dc0628a010826280a09bca05065a0cac55a850f02d2033c179814306b20a243f7405580aa0e3445089ff0e6e140413389fd1406280432c89550382069455382b309b200845d881f10db2023c210822f177d01564ff87370a02280413389fd14060b7c32c895511920eec1da802103c61b640e08b0314f2252c4a3896d026e143c13389fd05be28041dc895511922814281805514020ee4000801105121f54168405580aa0bbc02884e10a5e041418285f10989015646489550a06281416f82d105721d2c2e58055156a2c8c379861112220c3a0abc9f9140227f40ab86f0826f19fc09b430f8f061462006c00d17a107060e089fc816f099c4fe8a0113fe196420b840b157e1d3c18780b713f2168a187caff13f2014c567426593fa28044ff8659084a27e414d82d0832b13743da87b713fe138432c84f90c662812016c24313fe280432c840b119229c425984b9097600d4371838513fa25c426e87b50f6e13845f184a713a227344ea85c70ea627e40508a570f3e00b40ad830f09ce1a7c1998194805b27fc3a989f90142099c50083b9032a0ccc132802d07d9171e12189ff140200d44fe84dd0f6a1edc270865914410fb6027860f0b8e08c41f68ad08487090c32c89fe8d3b2e742ba8aee898b140414b84c51349) (ReplayFast.packedGroup 6 0x252014c0990052205204bc8c10b4d02563d780731b6501d66d387950f2236cc1b28d91019901ce17a878c808f12dc1e44005800a27ec5008731119207c4362804714060b7c1dc86590719011e46486590e621b14333881314c219fc0d2882b09d900ee04c836306a5001650086c50e6600140bb809700e500163998a010d8a011c00288dd00e5001601d8095000a0b7c50083b9120606d45c084a70ce22812039c9f900a6142a023c00500760254500866512060ee40da82df1702129c3388a0480771ccc50086c5009601cc5008015009602540dd82f90006001416f8047174612d4393873306ca224c6ab86c51cae369c33686590cca19bc3108c2d070e310403a81b30d221cec71a815b02a622cc3b888c90caa374401d8587033202d45008005002a199403a8047012a06ec02581b302a600ec310800302b6126c502858711921b145628555098a179c3f68a19120e2654149809d0a7502d6741857f1b2602d42c38003129e065a05ace231a821dec3c585370f221e6c3d088e91c9e38f450a8a4d1b9236cc1ba8b0702361d3c4eb822712fe052413a870480e7142c1d288c900e50276051876c8077012c1dc89f9034a04b404e86e1007621b406a409584ba2ac42ea4073898e110c363404794022b941648a01000a2b941d286c50e66025c2c387e9120623241d482df077219b43378073140a280400282df0d8a1ccc57280970cb20e942c387e907720ea40dd804b0366054c423803f0c4223244dd894f0fae2b14023839d17a20bc428780d11282118c05a4073836a1e141b4857f019e01ca03ac3b9087a0a440eb400594021b1450189bf006623242f8809507720e4439983a50b0e15842ea809712060cf444c815d0466280404a8a03113215843998005026a1b1404b8587074a0e441dc8625137e00cc33686590d361e3c4ae865b0ec6028c0f08075098e1c0a119c6c70886259c263856b091a115c3f08b050f9e1f1c13940959406189436289f9034a014c12e83330e660254388866d0cde05dc119869a87e70ea416f88c7037606dc067807306d10f1619984d4876f0bdc17d87b887230bdc17d8bae871b00342c1438387721352136c13507050526051856d06a614a43e687410956056c221826c800b1b140a480050e66161c38f436986be0b6a1b3c58106d20d9a0a4c9f9077a015c36280050e662d2c0a4434386862bb21c5c17714410d6e652824119450cb600e801b084105960b1816515990be6009801508410b0e362867c84ef275c338418d9a822a0c345878c80b3016451f4183831a060c3e8425585c612b41a9424580021dca10bc8d90e71070e10b80570b0e0ccc0e1421782321ccc362871e83df19b42bf4007848a001a0ebc4c704f906667228e47033214fa0e7cb9d0b45070e4fc83bd0291066648f8921109d06060c08175039d059e3ad8d9a80f701ec45741559892133a0a4c9f904ba220a049cc8f012504ce12a8546823722cc43e4119800a1b1208bc0050e2a1b0c3608b0304e6253c502409b93f21b8404d82b8821f19b42b3410b8e6626dc1e24101940a1e0423640ef912a1492016ca01055a00b2074c3330e2100be4fc844303562a1c2bc814d005d039e080883e81a72d742e540cd9a920be2049c8b30b85018e4598b9c800b1a543998057023228140028aa70b92018c04b80931406034c50287330232001403180970126280c34a826700ae172455384bb172212c425b849b02d619b450080cd118e005a066ca010772280c16f84ab088610a43eb8ac5098a0ea426a80cd0196120c195835d01de04cc27340d38cfa19c425380d3118e2802069c671094e00344dd88b714060b7c13380630db6253c25581b30886102c0a98a5d0d8e2b1450082b105e213141dc8b81075213545e8803f01a20a2402380b50a1e09da04bc1770565024e0028aa70b92115c28281670ac222642a48a050e66212c08c869504ce015c04b82f7116e018c36d89cb00661e0444c8561129e1ccc5c884b1096e19b4500869f0772011c46381bb0126192a04bc8b70afe19b4164409383ae1602023c4ab0332110c07480d10fae0e7200bc9bb1301001650281190d2a099c399805713f20ef400282170cfa0bec031839114061614285871902ee043a002c9f9077a281408c869504ce015c17b84bb096e1aa432c866d13f605dc0238a01000a155419f8ac516061ddc221870b012612ac00b88a1071a07bc1614017940612b4047832b11ae11ec5de8116800b015c1338695140a0bdc354865913f605dc02381190976034c11987510e8e05ac290852b097a055445b87190e66212c00281b7012606cc221815b022224244eb400584ce27e41de87190e6619644fd817701a6212c04b875102aa22dc00b88a1071a0e2c2bd810b020216cc08d81c312160b6c5628005028e20fc43283f2802f099c4fc83bd0e321ccc0bb80d31096025c5008a03002e06ec3e687c901ce29e43eb84431779005e13389f9077a1c64399817701a6212c04b8a010956110c3eb80e7002e0eda08bc11705b5044648789110b661e0c2bd40e79402280c16d84ad050629e407380fc81a7280450189f9077a027406980bf02221354457810b0fae052406b849d088612b45de832c84670bdc4fc83bd04660284096849b0db60d6a023c6a90cb227ec0bb866d02d61c6402b82670d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c46418c9706b62bba081c63f144e040a25ec22b171203f2255c0c1059d0c265dc8c7b1a8235246af818d00e61fc42478201179e2f3418485fd159906b64428201091e06b43f8448f9a8235246af848e8943143c0478841065112761e186e10a7100864ff864f004200442f9448f950608043118464891b31ec5d1875d048e05941848a7b171d04c66ab8d5f026106b61848165035905860b081ea88f70f0c148897a88c331ec5418201065a0594230447183c611a4236c44514ad05860b081ac848f31ec3ae832d05f21084123846c888f30fc22389fc88df0dd42e5832d05f2091c5774163987e27f45d189fb185a1a440b14415974627e45db841487e71e4c520879b07e504c663d8ba3040203b40b28131035a28dc324446d946e0f3a234c66503c6183c51082670ea6261402744618d56173a22bcba30c3502be23480ae889f246c1f544478eba0cb417c81650d56091c2238b668897185c1eb4447979e2f3451b85fd03d5058e5c288e702c50b4e2ba8bb2851f2174147870e850f128c05083bd02a20b4c53a82870e1d1116253849b0c8110a62ab877487e738a41f94425890612641758b3a82c72e8c0b18b848073393c01c441d909a293423a87610f5636bc520840e882b1c741e7415f8da2297c418815e881f38ac1b485a90721057e49c815e87b322e41ec43238aea323c63d8ba30b9e2c7c0b1c8590e5a0c8c0b181ac856b1cdc327850112c6288427c854d0c3a1a1a147c4a305be0ef405082b50a720e5c370828f0fbe0c3417043f386d20e461b883908223168c0e788e702210fa63d285fa86fb12d41be43bb9c9e38a471c803986be00e21b3cda706ca0d9a1c7c01713fd06f63c982010f361e846cd8275110e06f21b3c791077506f60188a4d071d06e61288030801f28044fc800f013506de0dd81b7037a06e41b343e7964e393c344879314821e6c71483711c72149a1e2c3c503290f2672b8688878f24dc498890087771e6c1dd42e593f202fc172414f887a053a1d2c3650f26221c22383a4872309d41c843c591fe22c20cbc0f111fe065a1c7cb27071d0eee42683a486ab38a41aa43a58f42293413a8b27072300c41c7ce4f0d1209421c6c4451b8e11ba1b9cdc50d190dc64b087a286d3258471f435f942a1e8a1aaca151c7d0cbe6da8dca85eb36cc3ca42cf8e4e1dc2005c00b0ee10a4e3b7877084eb3a0c3d442579d061d9a128ce830a35093604785e2846728bc4fe406b8296051403542278afa113a0f9c55113fd05260a489fe80df1284037405b80b627f20f8c509140507be30f89fc83af109450141cd925e0b3a0dac01d06bd004600889fe83671d4c32f419987ce0fa20b8c1f313f105760ef81cc823b0eec4ff41178daa27fa088c07708e103ee20e825081a304fc2984077832a1b2a003c1b9049a095c08e8006802f2814002815d058601dc00b8733129e0f443ab8a0102e227e4197833f01a1005e00b82b1000a05741618a0305d6280458a89f90b0e1bbc1d48733116e253c07d87b70f6a034457d833f07761c7c2b781170a12143c3a181110a4a228c2ee401782ba22dc4a784d9000a24f43378016832f1054230418192e219944a141778cb20aca017c9f904ba0f0c029802e82e30974175807b162a05c40a986810fad005e362801682d322dc4a48967128901de0b4807713f505a60ae88b7140227ec32c89510e6200141618a0305d607c458a80d113f105760028a0113220b0a086ca530a59042e2a589b50dd1041615482af01350406028861e81f7227c2bd40ef876e280a037c25f071d0016002844b00de2b94500400581f6280c0778a0105be0014456806e81df03bc5028005097619c447b840501f6280c4fd8175117226ec362806f0e46050c30983f3140103ee5028781117226ec07786c50be223dc4a7874281df042c2258a01140a03bc50186c50216001403783b9055a0f144dd808913f605d40b485d5025903be5008a0502160e440378005115a26444c7867f105603bc2c8894f020103be002839100de22b44c7882b132219fc5028781117210647108cb91a8230b44bc87270d8a042c07d873b0ee211241b688a5126614d44dd85f113a227346e889fb1126369c39581490cea31042bd855b01de1b1450289bb021600141c8806f115a263c41589910cfe052404489fb02ea04b419f87dc81df364429b87910f3603bc04987ad176e02fc08240ef9c6a16a47418d411a9203346d98dc9149a29f451f8dc51b5e03bc6cd4105855a0ee40ba825d00a6043408240ef81de355c39a8d5f17c1052633184ee821701bc5728a0081f723341c340ef8e220dc433781ee81ab179c07d406f80de161c50288b90d8a1ccc39588cd0e3e1d6406a814912c613cc08580ef11a905265018a0513761b1404485870e661fa4002818113f604b450040d58b0e28144dd88b90d8a22643c085db0be21b7c20c856480df28144dd88b900de01dc50182df06e61ddc4fc825d077a001439981810d8a02242078be7091d01be4fd89f901420ef40028733140a06044dd86c5011201bc50289bb0d8a02244fc80a1077a22441c8835501aa19fc298894f020101be50182df17ce18bc3e48a0113f209743998005034a01bc274412d85be0ee456f89031701035601386ba81a30acc1e38272816b1b0c581409d93f207a42e240959b4e) (q (ReplayFast.packedGroup 6 0x253c368874f0ae61eec02e848309320bac1ee8a1b07c60f940d489f90b0e1eec34286090e9e15cc368867705621ed43db809f0f6e1ed415881a913f2161c3dd86090e9e15cc3688677022e27f40ac838b032e07cc3bf8a97053e0a1402384a0813f045c4fe8159071607cc3bf84c7053e16bc2d68513060e18c202ec5df0c121a1459a863d127a13644fe866f0c421a4c0ac8a97135e07cc142805d052e0b7415082c70e7a22a42ec405d93f215cc3a78777067e0bc414f886d0942011e28980f70b81004e5008047013e27f4053809d13fe28140e989ff1a82137c023809f13fa32e42ba8c8f18f62e8c25a8c41078a320c64b8aef1a92029c060805f12661e5c04e871d140a253c45b81990a122c7c5418095176e12ac3bd853507d601d42c3849b07720bdc01488931b4e38d41b281b5118e017472b8d570026364c0ae875d1b3a2d946d784751ba229040d64013940a137c02380a70772027c24d89fd118e017472b8cb9129e22dc0cc8dd10025074e501802711321e044dc855306e6157c1988587116e253c57e81a708322c8c43887ed0f6a1edc17384fd03062a6c39781d3053a147a0d6cb7307d2214c1fb8c2c80bb27f424d8175086a01742c6419993fa126c17b82fd03d227843708adf11162514310893c813f27fc50280a7116e253c0cc82fd05ee22dc4a7809f11de280c1b98557099506664fc81038cd2020c3da88ee814f27fc50280a7140622641e885a10f1103e632c85a710ee2da41da40a793aa27fc0238a0509be0ee424d809f13fa261c0538d9308020f4436b86d901f2223a053c4df008e28144ff809f13fa32e445b80a71ba2261c24d83b90026395c07cc0fb00ba0d2a009cd57008e323c63d8a0513fe027c4fe8ba3096a31041e28c83192e15d422b89f90e3a2edc1f787d91a82030402f887d019a12ac3bd85351a921e5c1f5849b0026137c449836507720bac45b85a91c6a173c15d8d9b110e293471083e70ed60d343ae8c2d03d617442f38478814f261c1dc82eb13aa2c440f480910aba014c0ad886d097a07341d38396813f139445b894f00ca23bc0cc87b50f6e020c4fc40619a8235246af8c7b174606b2023cd41174612d463d84ab018227fc030806513fa31041e286370ef6320c26f8893140a355c72b836d1406364c1b2804713f22edc22b871d08ce15dc5ce84c5185a35240668535160e14cc1f58dd1014e369c4268a4d19720aec6cd8daf1c42027a053c9ff008e27e43a786d10d42281419888b70dde15cc2ef8a2303aa1494336866f09b6209c4b384ec808f27fc030806513fa137c502836d1406014c053804705fa126c12e81a9118e016a023c06513fa0754337866d0d421eec368836d14060ee417584830ae6136c0fe888f05e209340fc81f7027a21b4548839f138603e41d38289008e073407e40a79772137c4ff806100ca27f465c8a051aae0db46c98d41174612d463d80c118820f1431b8933160e224c64186d10d420ed46168691173a11bc2c984ab0ef614d429b805314060d941dc8e57090616a471a8dd1093609740508a731c42147424785411b3611944438a4d07ce1dac3ae82f908422e94525810280c3281426f89ff022e27f41b6837108ce280c1d884f10da20f2c35087bb07720ab417584e50906100c22e84e7014e0954256806113e113c63a786d10d420cc445b86ef0ae610ec2ef8965023a149449884ed921621ac2b443b1940a27fc1b68a03033213921b8c9ff140a0db45018117076227f20aec89905f207ac2768ba4813f16a471a8b271c9e1e4c520879b06e213c202ec483009601442fb815d013e017428e85b6832f065c4fe43739406009c0eb40af9b3636bc197847308ea1d841b980ae87f3226446088c3057e06be58183f8832f06ec02581ae82e327e438e8bb71746320c0cb8170822330b403b8c7b022215da278c7651c52006a26fc9fb140a137c25d851889bf28144fd850113fe1cdc26f89ff09e228144fd89ff0982187412d82eb04f62802278ca01140a27ec260861d0cb222fc2788a0513f627e4260861d04b6196439b89630a02076c25780110c9913c62d38011111d137e501813b113216545ec8b0284f7196445f873712c614042e883c30e122c343888011131616ec25784e1160613c413d43b193f2024405083bd0bee0324369401b9c6a16a41d840138026006a10ac4df09b6085228cc9ff17ea196426087b50f6e00442a1450b8c3a1b7200dc01b0ffa293c5b1450997462edc22b83ee886710cc03745058db220cc4d0435b87a20cfc139434380ae04d20b2c6d70cda1c4201cc039068638e2076cd571a820d6c6a48d5f177231ec5d180ed02c228dc396416198f62e8c0ca8c83192e350450082bb04021cb40b2816083ab1d3c39f41cb83960752080c7e9020113ce28c85ef01710f4e500843d00a20abc1e9429f90660a7a276c2530ff1083624d820c869b323c3ae841517be10821a5ca01055a0ee421a8b0f142e0d341a581cd10290fde46483f689cf28040258b770a5d10a62c3866f067e138421444d58b0e255432c88770b361edc27083b4899f31ec1008a83065a07142e7420d840e0834105867903610fde39b89550ba2196443b859b16d2160a15dcd570576226c076438d871a0fdc6c8836506e50d6e63d8bb906b507b60f683b4898b31ec5ce82d286b7) (ReplayFast.packedGroup 6 0xcec366857109b609340fc823f04720734105823301fa06c41d180ff0f91038664785cf048e367402e8a4d08ea1e843c48d93013e2dcc72786890a8a00c45be801b1c4238a2056c94311ea06ac0178a9f02a60a2437040a7830227f44fc825d128a24f40d5866b02a60414056408b89be15d46a08a05002612ec4ff800f1aae32e45d184b518f603044a7818113fa31041e2863712662c1c25584490a6a320c44985a91c6a395c25884b70b0e1bbc6e8808b191e325c5778d49089e357c053893d0b4e1ad43db8051040201cc19882430f1213846168d93023a1a446cd87990b9e01743ae8a4d0ed638841f340db8122282c05640d993fe176c44c85870a021cdc2a78ae30cae07b44218124815b0f0c06d40a7974612d463d84ab1a82004c65c8449018228144a784bb13fe003c0c089fd18820f1431b89330a6a355c58385751906022c6478c9715de113c6a48dd10dde161c26f88930b5238d472b84b1096e1964336866f185a1a442e78a83031a011c0538051125a2c0c3ae8d9d00ba293423a87a1015a350465c8c7b174612d41e28c83191e325c5778d4909be224c34885cf15061d746ce856f13fe161c38e8a05013e364c44c85db0d4612142ab8a991072290438984e3169a2edc2eb8aca815b2dcc72786890a8a00c45be801b1c4238a2053ca05002612ec4ff894f030227f426f866f0cda1bbc2c384b1096e29fc24189450c42029c23184db07e207f4270833f05e215bc126886d03f201c40e685b7071203f406c80e10651029e0b485870f0222642ed835b090a155c2b78a99054a1c4c2048b931382214204fc76b0c31022e00989ff0b0e28144a784bb030227f425b8a7f0906137c3a785730da20db43dd81d5071619b433784db03fa1dfc12681f90bfe082c10381b1037608b4038408593fe19945f58aa90b4e2aca041c9ff0e6e196408584f880bb0d944434051890635ac6b6832d05f21f0c0e687c10b71011e1b28792804b05040b7400f808e004c25d89ff140a137c02e89ff097619dc3db87b50562126425884b714fe120c4a78801001e161c041808b0a1e0c0c40089ff09c212ec33b84b114fe120c4a78587010600944a187dd03de014415c88fd05e2021455b8229057d022e04584290f6e1ed42708677056219ac336892d158a131c26d856f049a07e403881cd0b6e0e240c5408b93fe161c40084e108c612ec53f8483128611dc3ee81ef009601445d2828111e20ae440d82a2801f05644fc800f0786263412e805302e6045c543821680bb01944fe404789be28144a78013097618f44c689fd13fe27e426c893d0cde161c4008945053212c453f84db004a0a5c02389ff0662264c4d7811d07720a440fe86ef067e207c178886d0595011e4788afc804b26344fc89fd02b22004337866b0906143c3bb8303067e138417887750572023c250805103f208f409b4013940200945018899140a1e040098499129e27fc02e8013140a137c4ff8025008d017617b89b9116e237c41e86eb00ba022c3da87b71406009c47b8a9a811722643c0894f107619cc14b405d90fe280a023ca0311321e0445f833106e626e401385570aa621d4023898d0cca01743da87b71606138454d80ad1442274c14a874909fa0efc318405d94061e044a781a6808f280c01388990f0226e42a98873117e253c4fc80470f6a1edc54d885510b620f414a861103060e02023c9f90b0e280c1b98557129e2cbc27b85ad02ca2de2012ca010026126450d83e507c627fc50282eb07ba19dc45f894f09be0094009849913fe286c1f183e5035227e404587b50f6e138404f8047002612644ff8a1b07c60f940d4808b0f6e1ed427089f9014e137c502801309320bac1ee89ff14360f8c1f281a901161e043db87b509c227e42c386770906253c041810102b2143c24c8a1b07c60bac24182f10eea15bc419824d084a282c25081f900ba0c9a080cb03067e15643ee847703de01440c882a311fa16f2053c9fd0cca1d4c4b2888a808f350463d84df140a004c24c88bf05d60f744ff8a1b07c60f940d48171174612d40608655008e21f40458d57160e1edc3da84e109561dec29a8c8f192e27e46e88587176e19dc2418575129e224c65c84d501062bbc6168c411a92113c030841500e6367405389b9085222d43ee8477054607bc0288424814f1384175849907ba395c7108a1b0906364c3b5832f149a029c24c8a1b07c60bac24182f10ade20cc1268425141607e402884c7047e07bc2c6807104be08b2053c33f0ab21f7423b864503de012c0288321100606441f382a30c4e206a04fc9fd0cca1d4c4b2888a804b0ee41488459004a18f449e89fd0cd6231c372408b89be28140098499117e0bac1ee89ff14360f8c1f281a913f2161c33b8483129e2cd431e893d13fa19ac310808b129e126445f82eb07ba18f44fe8159127a19bc26c84db0cd6286c1f183e5035227e433b84830a1e1e043bb84e1067e0bc43ba856f049a109425081f900ba2fe2045c297013e226445080710116021421280510b1a053c3e482dd050a0b1a04fc94f093222fc17583dd0c7a24f433784d914360f8c1f281a913f21f4c04f89fd0b0e0bc436c8775084a16b4080409f89520afa038c1f90656124c193405d80a201c41d38136808f126445f82eb07ba286c1f183e5035227e42c386770906))) (q (ReplayFast.packedGroup 6 0xa6c2748397093a1f34116828909220b82042c9f913fe021400788c90217075449c83ed067d02164ff8085001e01ac04289ff13f21d4c2c3866514020f540ed80570e42249c28385a5095d02164ff800f05862e8c0088c2d032a12d439d8bb713f21c7403b8655089a27ec4fe8893023635046478c410a46003c4ff810b0046364c0668a031c6a35243cb82cf0ef614d41f584331ba231ec35e857501f62a0c65c8d9b079e027c0428009010618e41a5812586861382085ca01002227e44ff800f021627ec4fe82ad05222b7c1dc81590866161c07d83d501fa015c3f3813501061f5408787dc8217008c501410182f202443d8406b93aa22e44a788ef010614143db8b0309c201ac59940b79406226441280af0f0226e41328100802710b4156826302f203ec24e828b05d202dc5158397063a0c7c00941039172253c081410593fa0f0c501817504ba0d043784101929e1ee452486d710ae2c0c3fb87248047275445c89b9104a26aa010c135021d004650089ff0022008c15683bd0a020084199858b09ae12bc080402180220082080c4e1056901a621683c3055a014c491881102b201a43fa402d917e193c28087550e921c5c17982b5135e12bc3da896b0f05008e008802313f100464ff89fd140200d45018011005a1b4407fc00d172a0ed2070c9ff04b6003413d402d940227f4383828900a600d450183b9086a0ab412e809105362f2c4038bc10dc20b1401684d709e500464fe89ff140200d450189f90b0e0b7c1dc82ad0e6e140432c800d076a0594008842703b611e458184af0b92203a06dc2df077227f4148815906ae09f424f83fd0049021602e8047149a11d42d4808481b31b4445f83ed01ab1cdc32c850b0981032656e89a6816f0ba452940b5868a112a057ca0313721aba056c215057d026e5268aeb0135029e526809b88ea02165b9839080732c9c01c4083906207f2039c3750379015644c897709f606bc4ae400f801e2802028c5871725003e4ff800f00a20f8400289fd0e660152038c105005d01464ff8a05001e014404189f9078601c41568a0305d612ec2758665129e25c445b8947016a01ca041c051001e281445b894f13fe23740d980b511dd014603882ad140612ec00789fd086a020c4fe800f010a003c0288a04810b00144ff408393f227fc0298733172a001436284c90e3e092445d89d50d1e01e41e3405193fe01441644073872a2bd2038c9ff001e01c4502800513fa253c02d4071801e01c40078051140901c636287330d421c42028c66f0cda1b144dd8980806f19642d38082802707340fc400f940227fc01b8a05129e004c25d805100e2003c5018a0506d901c604e89fd00b722dc0c04051802612ec502894f00b6161c0098cb9097600dc1dc84b1096e29fc0078a03113228143c08d91129e137c45b808b1aae014471a818100e2003c5028a0306d901c624d81b700e21ed41b9845309c226e413285f1011e223c2ac88f904522be2038cd410aea31ec5d184b518820f146418c8f192e2bbc6a48d5f018218dc49984ab089214d429b8075160e11bc1dc802911261c7472b8da7113228144a7813b10760eac49e8c2d0886188433586910b1a27845bf8703099e015c5db8415015e0cb40f580d516c5016e4fe8181117d0146502800f14061e0401b88b7077210f424b829107a6056417f819113721c341fd403793fe003c5018013140a253c25d88b701160f443c4400f9402004c4ff84bb140a22dc4a78051006e27e400984bb140a003c45b84df013a014c04281a50936231c17e825d0192016c04d4051830227f201bca01002627fc25d8a05116e253c039801313fe161c38e8a05129e003c45b84bb01162e8c25a8c7b0956350465c84491cae12c425b83651b4e120c06084df112601c471a81811aae31041e28c830c6e24cc29a8b0700a235045028013097627fc0388d5719722e8c25a8c7b0182003c45b894f030231041e2863712662c1c25584490a6a320c2d48e3509be224c72b84b1096e0d946d384830cb230b4348869d1a92113c6af85750682126c01b85cf099e0d340c680951b3a2d946d78dd11c420f9a028c93d1286169c38082b112da323c6e885750682014464b8aef174e352403a8d5f040202545268475014e0bf406d40a7976e115c2e7875d00b22dcc1f487ab10a61d8461680d91b2501ce0c089fc806f0ee417181b7036a120c1a08a051aae357c33588b7129e06042d48e350b0e395c1b28da70e9e08340fc80730936120c1a0866b116e0b8c2218621006e11045d28a4f04420094305834f122e1be437a87e480e7251456280511ba21b3c100860b00e602545d28a4d0096388405b83e7045e36bc18d886680e3003c171849711be0a4421e84df10020ee424183d308b20aa41818223063202cc18b8070811719bc3db893c801f280450288b7002612ec4ff8483140a253c26f818113fa0d0404589f904ba029c15880ad09be004c502894f097627fc00784830682022c0538dd10f6e1ed40c089fd13f209745dc8d411aae32e45d184b518f6030462083c50c6e24cc58384ab089214d464188930b5238d472b866b0cb2240c61684210d222e9c34e830900c2011c07084df09060d040098a05129e12ec4ff818113fa022c4fc825d0cd6029c3da866d08560cfc3db82b100a60f0c25884b714fe) (q (ReplayFast.packedGroup 6 0x32e444986210d22355c5778b850b9e2c1c6a4844f0576025403a804d00b22bac20a875d12ba292412e802e809b374452684751c42024a017c32d0b69007e4fe8011001e281445f89ff129e022c00f804d0666161c2c480770106043c2ac84bf005d01366a08ba3096a31ec25580c113fa31041e286370ef6320c43e8535140a003c4ff8011117e007c17989b91b2614dc05b8c8f192e15d46e8894f011632e41da8aef13f630b46a480cd11261a4402385cf110a366c02e8a4d08ea013404f8567021e355c18984770eba18245c5407793f62fd43da80d4809b395c71080928093357c6ab401f93fe281400888bf129e022c36b84e109b607f2009c4450615004650280111406003c4ff8b3f003d004600789ff003e00444dd8bac8023280400f89ff0da200443a68aac8023003c00f89ff176a00444ff89fb055a004c00f8915020900e671080388027003c00f89ff04ee27e44ff810313fe003c00f8b3f009216a471a83650026369c5d184b5002230b40ca873b176e27e438e80770caa32e449989fb089a04446a08d490f2e27f44498c410fe2063442682cf0ef614d422787911ba2293423a87a1110a003c5758b731c9e095c01882510c06006c7108e28809327fc00f86d100921d345564049802227ec02482df02020132024c04913f227fc00f874f0da22ab202ac9b9117e015433681d4810b26cc4af885e809328040098011009227ea00fc01313fe007c00289fd001e26ec36288b909d6125457a816d00ff253c477401f9402004c0088c2d13f6021400f80b5023602ac25984b913fe003c04288b9055a02841de843504ba014c403807f010a097440381a3016a02ac00889fb0026007c15683bd13f605d4202897109ce05f203fca03113226e43c0826513da0aac0e680c7046a2f8c30681530dae20ac5e582bf058a0bbc03f411b9ba22e8c61f8691001e16a471a8195096a229463d8c8310fa15d46478c9719722bbc6a08d490f2e1cec167877b0a6a0fac03a89ff0206355c5dc80ed0646111c04a8059149a2dcc23a87a51c9e095c01882510c06006c7108e2881b735046c980cd1c420d9a05ac0ab097227fc00889fb0026021445c82ad13fa2b7c14d8175086a09740d189e1098613a424880b503460ef413e822d051224fa05aca03113226e43c084450d5a099436b882b057e13dc26e40ab801e00444fd8013010a007c2d48e351a8215d46478ba3185a065463d8c83192e32e45778d49096a229443e879713fe1cec167877b0a6a0fac03a80b5015630fc3488d571abe118404a8dd1149a11d43d0810317720c8c223805916e6393c12b843904a2180c00d8e211c5102ae15683bd02ea10d412e81a300a6201c49182ab0b7e054c0558430816b0ef415689fd053610d40d180530b7e0aaa00fcaf706b205e414882fb0d6e0f5c501801f13721e041434085940227e44ff81030109024e71483690b520e42042cd410aea323c5d18011185a065463d8c83192e2edc4fc871d0e5a1f646a48013096a229443e8797010a32e458f8885012a1cec167877b0a6a0fac03a8dd1149a11d44fd800f10de016404989fd09460a440248159140626e43c088b9081a1c3450440939c6a16a43d08b731c9e095c01882510c06006c7108e28810b02144fc89ff020502160098ba3002230b40ca8c7b190615d46478c97176e27e438e872d0fb235046a489fb001e27f462088930d3222140498a0113f202145018781001e26e44ff82ad07720a444648afd11ee18342f8882b0fa9024e2d48575191e2e8c0ca8c7b1906325c5db89f90e3a1cb43ec8d49096a229443e8797012a1cec167877b0a6a0fac03a8dd1149a11d471a87a113fa224c6208cb9082a01645b98e4f04ae10e41288603003638847144025829a0092042c01113f6004c500804981f627f4217817515be036a009c9ff001e0b0c00789ff0026012452f801113f6057c430886510d220c449c89d90da229c404288b90c56024c52f8825020a2802049c6d113f227dc2c3874f0bce17a41bf8a210fda05ac0994085801e27fc024815f13fa297c49c8085082d01364fe842f02ea05640bc804d023602444c483df05720a042db408590621b444fc874f067e2882024c9ff001e01240358ba3096a004461681950e760b3c6a080131972112445289330a6a003c4ff80490046364c29b8a0313aa19c42ba8c8f18f6320c64b8aef019a35242d48e35096627ec6e889fd1882224c34885cf110a366c0498009010618e40928084812738841d24049802629c400889fb02f2024c0508a01085a01245018899104a02bc44680b4812727fc04989f90205012614884a302a202841de84b3097229c416f85030bd601241ae83610ac60b640e68a1104b21202049c9ff001e024c36289bb116e0bca049cc41191e2e8c00889fb13fa224c0098cb9185a20744fc871d176e19746a081950d22024c6a48885096a229449987970e760b3c224853507d606344ff800f18f615d44378d9d140229c46e883b9100602dc148836500ba388452680231b261dac1f9800901061f5431c411b8142128c11b40139402003c4ff811b002601aa042c4330695004e0ed8085002227ec4ff800f026e0b0c0094137940626e43c0882502f2099414783f91355046e008808513f6003c0118a0314020b7c4fe843304ba05d405083bd055a) (ReplayFast.packedGroup 6 0xd3c051865b03c6078406888fb0ab100b65008a0300120d640048a0305be280414883b9001e00b40048a0306ca369c65c8ba3096a31ec060800f03c628144ff8021002605c432a89331a82364c4fc8587117e03e45db871d185a113408880cd0956112429a8d57160e35241f582f51abe28044a78e571ba2323c0f08575106a05846cd841d00b621ba010c009001e2804148842d055a008430b81dd08f500864ff800f03c627e40108753155900860048021140227e440489fb13fe0ee421682ad05220b2c502800f13fa0f4c0c7802f09f6015421d8245025500be4fe83b903be07742518159025e0f5c46f820f01ee019a010c0091402280c1ac89ff140a27e40818009140627e44fe8a01001e27fc1e989fd05be10b414883b903c6077c0ee8357004201bc0bf84b3041e0f2c0e0402d8946086c1a7402189460ab414883b905be1db4535839f041e0c340864009801e0784004401f93f6007c2e9401393f6007c32c809709f100265008009022e00244ff8a05001e078c4fe801300420f0c029802f13fa00b401080530012003c21a8175102d00be45c89d9129e020c59989390116223c19f822709b218d447a88db07822412016c9ff001227ec06c8a04804327fc50280091172042c4fc401393fa00244ff8a0514be24e4418801300a600844fe84170025008645f894f067e10fa009c009140a27fc52f88311272003c0f189f90e9e0cfc510400980262e8c25a8c7b0956350465c84490182017c49985350aea003c0ee81df191e27fc50280851ba2078c45f80b70cca01ac55682f31aae1d4c3aa8749137226bc5838bb90f3a364c5d38375008e00844fd8c2d01da366c02e8a4d08ea00b40b18b1f0eba027c31c80091c42024a016c9f904ce280434b80690d8d0086556802d0769004e5008013174612d463d84ab1a8232e422480c100be24cc29a8575191e27f462083c51906325c5778d490f2e0fac00781dd03be37444ff8a0503c621b44fe805304ba22fc4a780b705e626e46c9802f03de38d42d489d5010618e42828d5700120cfc6af8a2111ea26d40ab8079100a05345c5859f004100be4fd80ff0cb2025c06a40219c4201ca009cd41197215d46478c7b13fa2e8c25a8c41078a320c64b8aef1a92030402f89330f2e2edc4fc871d08ae0fbc58f818d110a27fc2c384ab089214d41f58dd1140a003c0f183b5016e27ec616804710de367402e8a4d08ea078c45f82f31372364c2ba8c7b1a82323c437809f07b200247108092802303244d0400f802627fc0078011000a01944fe400f940200444ff806513fa003c0088013067a27fc362873300920f0c029825d005e070c4ea88c9026a008459986c7091603a44d881ab12ce25b4180815b04d21bb40288070809327f4009800f002227fc19e86c513f213fc46482f3136218e416b86ef10c221a419f86c70e52259c08c88d3070100be362873313f6098432c89550b3603a4215802f0fe620cc073402f8d8a27ec13087f3160604641364013802227fc0328013140100a62d480a68027281400788bf13fe004c03b89fd0092014c502801113fe004c01484511b4e003c3688d41174612d463d84ab018231041e286370ef6320c6e88e5706ca01344498cb9006e24cc61685350d22164c6a4879707d61e44017802906b20122017ce350b522ed46ab8d930b9621340538aeb00c200bc5dc40778dc6280a026c9ff13f6007c0704049801e27fc0088a05002600a44fc86d1009a119c38e8ba3176e15dc6a08d49096a31ec06089fd18820f1431b8c8308ae224c262879709561dec29a83eb00ea00be6a08d4913fa1b443a7838b0b0e1eec0248da71ba206d4304802f0cee20d426382da805f0d9472b8e350b522ed448a8d571b260d046af85cb08422134017404980aa280a017c201013500a600789ff00261b444fe8011140a22fc4a7808b07da24e40e882f30ab20cfc26c8443097e00a41e1805304ba0f0400f815702b609a446d86290a8d00a638089f8803f27ec30e84c0802727f4008800f140a22fc4ff894f0116007c1dc802f0092014c12e80a10346201c014800f002228144fe802f009235045d184b518f6030462083c50c6e320c43e801f103a355c58385a91c6a068c05083b909561dec29a8c8f192e15d46e888bf1cae024465c8aef089e036c2228013171a295c2084029940622644dc878101a211141328029171a295c2ac833f1796110c25f82c4806f27f44a788bf0a1a00da024c02f003e0ee46d38d41174612d463d84ab018227f462083c50c6e1dec641887d0a6a323c64b85751ba200440078a05117e27fc72b89f9176e115c38e858707de1f646a4879707d601d40268893009201dc4fe800f13fe0044502801f005e27e40268893174612d463d80c118820f1431b8c8310fa15d46478c97176e115c38e83ef0fb23504255877b0a6a35243cb83eb00ea161c6d38dd11cae0d9465c83b50b9e30b40c68885079e213402c8b6508ea388404940779406364444c89b90f02034422283b704ca0cfc0148d570fba201c2108201012a366c5268daf08ea32e41da8c2d06f60e34207404d8b0e0ed44fd402f803e369c6a08ba3096a31ec25580c113fa31041e286370ef6320c43e8535191e325c2ba8dd10022003c50288bf13fe253c0458e570db21b5c2708b03012e2fd44a289fb185a)))) (q (q (ReplayFast.packedGroup 6 0x27ec26381ef0cd6099c0524081940a02ac04b89ff000a22fc4a7808b01020b4412787b513f613840bb4081814e27f40408781137222fc500843d01460784002845308c602c2040c081015227ea059c09713fe19644aa859b0566267404584e081631d7c1a485b70e1a0a145e240ab814e094c04089fb0e6e27fa054c09713fe2804002819d17e9020650089fd087a126405181e1000a0d1c50288bf1372253c3c088b51256020404b88bf129e27f421e84c7009619ac21f40818e1a009416d828515d211540408190814f025c03289fe814b025c4ff86e9070a1c82051c09713fe005403289fc813f28144ff86d70db226744c98097129e022c470409b93fe275c36885f080cf019c1954097800a12ec2668a00812b193c277403d82f6031401e40938bde03aa048c1e303c21252042c1bb049e106c2fa87e315a2227203fc0b114f101e612781750c0e064a036ca03075201b200ec8bf003901ce55a80f30c5901ae1c18a0080cf03cc0f8401f80ce27e200ec9d71785006614681c8802f275c424401193fe00444fe874d0da22ab200ac01700090046002801500220ccc20940158da2275c1358005071e023403989f90da2007400c801513ae281445f8a93162a0ac42e886c907560b4403f40118da2004403989d700f2007c3a6806a803f0ac4002838f003e02344fc801d0032005450288bf166a2fd45f6807f888627ec0a08069014a07d200fc24f1102007a03cc00500e627e405f8382802301cc4fc86d113ae0ab400283a1162a0bec0088a0480e7001400b808d0e9e1b44039891511e601e415782a90c1d01e63688017011a24543a78073015201e4199838280f3202c01289fa805338d4014407785be22b203ac0fd0446287a039c253049e13444fd407193fe1d34035406f85be03ba035c40713fd01a63358b38802f005c4ff4039919e00e201bc375006d019e050811480c318bc22d403780422dec02e803680b7369c1b2864680b32c0c0094055804a0b6a017cb73140a38842d483ba80170fd4005402981a6226c0148b7b1b5e0cbc239802e809b018c2d14049929e2b144a14039909a00de3cd8a4d009900b65028e210b5200b2018ca051c4216a41af8355009100be520847516e61e94017803104a200dc514803880a310dc0b3404d964e0d7c024c02f006e06e2019ca4d013e2c9c016c8891c961e9401c802c80430d94010402d806600b40184047861e0af40aa40399ca20f2201bce4f079100ce72b8b7c805f395c13a402d9cae1a9a014c53705e900863c38792803f094c388401b8efe27fa009c8b700fd003e41888c51355001600781e1000900266d38365109900165028009000a27f44ff873315e616242c582710d7213ac0b6807e800b00244ff82c3000900260078a05001227fc500801300ca006c45c810313c611c200dc013022e002450183651b4e35046ab8a0113fe32e45d184b518f6030402f8933160e364c647801f06fa320c64b846f109a12ac22485350a6e1e446e88a4d08ea15d45778d49001e006c0168013140a00842d48e3502062ee40988038803f28044ff800f0036004c383828908d1006e4ff8013140a040c4fc40139a822e8c25a8c7b095603044fe8c41078a18dc3bd8c831aae28040108e3513fe37440048a05001e078c45c801b1cae253c04580131372007c1b685f11126323c43e81e10aea325c29a8b07197203443dc8aef089e20b44ae8d4900ea156419f831311f2288456a8267185a1a445c285cf057602540148059082a1d740d5814d1715004e4ff801b00122804502800f140600bc4fe81e303be0874109821b0432004c4638a57141606c2017c00914060d946c989ff0036395c6a08ba3096a31ec25580c113fa31041e286370ef6320c6ab8a01140a00842d48e351ba2369c00781e3191e21f40f08575192e14d45838cb900262bbc29b846f112601d442680a715d60aec0238b8500a61a4401b8c2c803728144ff802f06da281401085a91c6a35046ab8ba3096a31ec06089fd18820f1431b8c8313fe2804017803513f6224c6168691098a2c1c0048cb9039e35245ce8c8f170a0aec04a84ab0ef614d422780751ba2293423a87a10aea2c7c0c78435098e003c0f089b9010a369c0f187b9166600cc068882d13a2273419f8a2104ce130c0968b091b22366c6d78a4116e6393c12b803104a2180c00d8e2b0f561d84246875d177204743ce4047988227f44fc871d0a1100be00781e1140627f450089ff001e078c07f89fb185a05d40178435008e014c40b4047940a00842d48e350012280c1b28da71a82355c5d184b518f603044fe8c41078a18dc65c8933160e364c64188930d222e74237884d09561dec29a85370f22374452684750f42164c5db806115d62dcc727825700620944301801b1c4238a2017ca05004216a471a800914060d946d38d411aae2e8c25a8c7b018227f462083c50c6e28044ff8cb912662c1c6c98c83191e325c237884d09561dec29a85370f22374452684750f4215d4577800f03c2078c07f89fb185a224c34885cf12322bac5b98e4f04ae00c4128860300363884714402d855a0ef416f81e50976117c23589c3072e02cc05d402180122814007802d004228040f183b715ed008650289ff004200b400781e313f2161c0048a0105220ee44a788bf13720edc04585f1094a) (q (ReplayFast.packedGroup 6 0x280c4dc88250f0222640eb80af04ca00e4331885d001d006600c8004807300142d885990e41007e0028a03137216642ce8778801300144fc80bf003e280c2098008803f001450289b913f202fc29e83c305ca000c45c82ad0142013c00f810700ce037c06b80dd075a2c5c24384b3008e263c01c86ad0bf2078c16d823105062b4402f4067800a27e405f80a10016037c0834065800a0b6c08f80b880c72ad4044835280bf28042118108808b27fc36889d71192011202dc0050496071c0908066805f2904017403193fe1cdc3278720804f00c4013401980620062017c031005d003e018800e804700c4011405380621412026c0310f71012e018804a809300c4179404780622a8a022c0310c8100e601889a2806f27ec3e48064806327fc00184bb000a0bdc4568a0080070024001814b027e1ed44ae82a680370d1c1124003803600245028027000500a66d38b091099009e4dc802680370cfc00d8273129e281200eca01057221b414482c08037000c5cb89290f6e0024270864111da208a00bca05116e2c944ff4011991e171a004c009048627ea004c003140a253c4ff88bf01160014501808d00f60ea40048ab5065629e428785cd0022138417980cf13d627e400b86590035005e4a788bf000a280c046807b00120ea453c850f002227fc04584e1156a005c179832b019e27ac4fc801d002a232c32189fc803b31ec5db82bd0de626a45218575191e374465c8c2d01e222941c98933108a2bbc3a28d411c42369c6dd8d93019a16a401c401b8cf60aca008c9ff117e01ec5018005075202340048ab5002e15d44a78a790a1e1bcc45a8c8f1c42374465c807d049e364c0a58147000201243d986830c1e189c4fe802d070e30b400a805f12f231ec58c860912660e4c422880308422bbc6a0874508fe00dc44d8d568013280c4ff8dd1000a0ea44a788bf011632e4046807b1b26350403482b113321ed44fc8bb71aae13840088c8f0aea002403489ff129e22fc04587b50562007400d833f030e0cd419c8222803b01a40028a0313fe0b0c4a788bf01161ed427082f30c762a940a084ac8013369c1b2836300d600740a2864313fa31040168015008e017c63d8045108a24cc71088cf15de1e6c066889b00122934018805b16f635b417c84210f7e020c0128aa5122e18ec57e401d93fe0ccc50083b914060d942ba8c8f129e22fc04584e11ba200141d48cb9011a01ec6c982bf067e01240a48301030e27f4620802d01860054023805f051231ec0228845126638841118aef0106200c0668aa5007201e45f6401b93fe13840a28566802327fc4a788bf011601a43da84e1000a280c03d899913f235041d48053002e007463d805d002220cc00d401199720014501807b13322edc15e80c105261124500801113f227fc3a78d570f6a37446c98da706ca0d8c03584210bda0714199877309ea01c4405856d0b5627f46208c2d070e17843d6863710f6018c169804d005101a645f8069129e01cc5004069940600141d4823b13fa005459a844313fe22fc5a28069129e00141278a03011a01ec04184ad154a130c30280250912048c0944083940605042568ab5158629e2035c005056201aa040c27914f101f650288bf000a280c03d83a9018a01f40028347140101f64fe8beb05620e741dc8a0080f70b7c501407991f638d2039c93d0c42251202ac91700a901b612781bb14c9019e11c85e4806f00dc001406580f227ea02ecb4300e500f615b803c80a7275c30a404b91a20b5a022c63705aa20ba021ca2503f500ce174860e805b31044fe801518f60fd2013c6d9105a1252010c0210dae1b64464868300421b5c36c8a01006a17cc4fe4021800628144a889b9119200143208a6d01a20bec4168027057e00840454027940a194c30e86f68043003420f400b87ae2c4a001ca05012e001400189f9017e28041e182e5014607844ff88bf129e022c010894f117e001400189f9017e28041e182e501460784127800b1406009c4dc8781116a00b404b88bf1372026c4ff894f0116010c04e402d93fa1b241d783990d6207da010c9fb0cb217442cd8187075e0e6427083a91406009c4dc81bf0136008404b806513fd00864fe804500a62a1c03e4003940a025c00280a3010227ec12781e1129e2324001800b140626e43c088b51256009c4ff808b00ca27f45008823054e245c15887b5004a2a6c3c482db094e0bdc1dc81268017001412782eb03ce134c03640039a82355c65c80a318f6025c4ff806700ca31041fa8081070e18dc4998b070016112429a89fd13f6224c002824f185a1a844648e3503c228046e8800305f2008450280a5096e12c42298a01012e27fc03289fd0096028c002808113f6093c46481e11372253c3c086ff116a19ac2cb86c7097e073411540219406364c1d482eb06d61a940f3807b06ea07c41208a051c42050c5db850f129e16a404f86fb0f5a022c3f6804d113600845bd879b00ba29340198b270eba00b42e7805b0e9e020c40c80ac814b009c04b89ff140200140ce82a68103025c121406793fe029c0518097000a0204501848307520234175806703c228044ff824f174a079c50281430cee027c05289ff0ea62ab2052c9fd00960292053c9fb0e6e02ca052c4c703de19ac1338a208103280405389fd087a02ac040804b0166) (ReplayFast.packedGroup 5 0x460028dd10002280c0038a05002a27fc1a380231b4e1f147108cb918f600b401a83870c6e24cc16a804500221d146168adf02ea0ab46208d911126093c30280371612233c3cd800f07be38d400c829b176e35043d680cd0b9e00a40288a4d1b5e00ba00cc005068e1f1400382ad0002280c5028023001e0f5c2068184801f001414183b9068e0fc41eb801b06ae03cc13f4007800627fa000c9ff0006281445c8005002a27fc004858707522814015800100920d1c31d8aa5027a11f4316850f011a2ad402e82ad10c605044d989af137203ec0ba824f13aa012c029814913de2b7c16d8305003e001c1bc8a110bea2a744a783110dfa206c377811d00821fb43c183bf0fa100060028a050056003c21a82ad011a0ea44ff8009068e093c36b86010062006400082e909c2008c019800513fe281401180010b1e0ba41d48511095a0204032403380660ecc09a8a850a2a044c03f4033800a0ab41d4801905d2218c00a80fb049e078c4b98a9d13fe00042708175086a163402b813480330014015801b000a00544ff8347140a00c412781e312e603ec21a82ad011a0ea409e8019164228cc17d882510c603d40e6803307660ddc1ed839b01960012019c239031100c600281e3001e0ab404683a90012093c56f803f00620004418801908fa0ae40618bd10f7a024c2c383cd0a2d00c600286d70db2163c27086630a2216ac071402b800a05d421a82ad002a023412789ff036a01dc01581e3006218041dc828904fa088a018c01b027a0fc459083ff033500ae002843305be0ee400a8a05036a03ec21a808d075200ac2488a3b0412033c0318325154a0d7419b850f129e050413e881b00b6021448b81cb142100ae00283b9086a0ab4015813d0282006c3c28289044500ae00282df007600544ff8413066610cc03b83b901f605d421a82ad00120d1c1278aa5005600140ba89ff00122b7c04a806c80572c84307828914ae0d5c107831503822dd43a983ff101600da003c0070009007e0028a03011a0ea413780330bfd003e00280bd00560bb417482fb0c1e001400c821e8017078c236860e8013000c502800513f20024133825d13fa002c00280bf082600c4319801e801727ec05f841300161b1439984eb0071002e00289f9017e003c2098a031372002412787811172002c0ee813d008e023c072848703ad011e002892b13f228d41e182e50bf207fc16d8205050601841a882fb06de1c3a005c00513f202f40048a350786093c3e280bf0826280c15683d70016087c072828914ae080c10881fa80731c7c00fc58b1406257400f400f800a27e405f841313f2002412e89fd04ce))) (q (q (ReplayFast.packedGroup 3 0x152003c005002a001400884b308660d1c1dc800b0002280c4ff8035140a01144dc8175086a0ab400382fb07ae024409e83f102a6006400281bb007e05d412783f107fe076200cc3ff006e184c141819f03421f9c1664015940a000450189ff00460ee401a800b02ea10d4156824f0c0a00dc141835700e900460028a050002280c4ff8027055a001c570804d0dae0162005c005013200541a380011406281401188b90f0226e40058b19129e22d2003c005002a00045018a05068e093c003823d010e026401188b90016010a003c0070002280c502878113722b7c1568023117200444ab86f3122e009416d8403001d) (ReplayFast.packedGroup 2 0x844fd8027000227f400b80090ea6004c02c86d70cc204e40378b3100ae1f14205803d003900060018005000227ec4ff80351406003403b4003800627fa000c9ff000600140008a03140a1e044dc89ff006a05d412788b9000e255c37f8011140a22e40008a030046002c3c089b9055a255c1ff86f3001e)) (q (ReplayFast.packedGroup 1 0x27fc004800113fa005c0018a0308260ccc33089ff0012281400089fd002601643da86d90c85000e4ff8a05000227f401380590602001450289ff0772) (ReplayFast.packedGroup 0 0xa01000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080880040060000000000020000000000000100880100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080880040060000000000020000000000000100880100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080880040060000000000020000000000000100880100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 91, 100, 157, 205, 206, 218, 231, 235, 243, 250] 0x4080880040060000000000020000000000000100880100004a0000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
