import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3746684d)) (.fork (leaf 0xc217c2b81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbbd702de)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b617c2d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x19224444809) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba354668c5)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca1d432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1942a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcad8e240)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21642b819) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f841) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10e1d1)) (.fork (leaf 0x1021842e851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f2fc)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742d81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x112a23)) (.fork (leaf 0x14224447889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce19c23827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd259d338)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344668c9)) (.fork (leaf 0xbe15c2781f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x1422644a889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbfd782ee)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0x1b616c2581b) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10d1df)) (.fork (leaf 0xe21bc2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c631461883)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12622c41803) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da3ac568ab)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0xea1a432845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xea1cc32835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13625c49883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c437851) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba15426845)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e42c839) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x10817b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762bc5582b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5b036)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39462865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1b616c2984b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2fc578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xee15c1b817)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x121892)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045e8b1)) (.fork (leaf 0xf21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c578a7)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f80e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16228448889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb4d62234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be35c63897)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e43b839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d61b43584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e234466891)) (.fork (leaf 0x1be17c2781f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11e80c)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba16c2a84d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2444788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be3646b897)) (.fork (leaf 0xee1a433847) (leaf 0x105603262))) (.fork (.fork (leaf 0x103145) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3ac5686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd0d9a244)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2984b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da344668c5)) (.fork (leaf 0x10915d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2644a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb8d6a236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x133836))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4778b1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ae15c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10317b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc5588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61dc39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbcd722e2)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a31461845)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c668cb)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcbd9031e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21642b849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e841) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13583a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394568a5)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021842c821) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10813f) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf21d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4581300)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b6334658c3)) (.fork (leaf 0xc21742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1a224447889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11a804)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121ed)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x123816)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61b43582b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c234466891)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61cc29833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x122814)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a632c61883)) (.fork (leaf 0xf21642a819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de3ac578ab)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc7d8830e)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346584d)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc778df)) (.fork (leaf 0x1a626c49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb7d68236)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e638c698b3)) (.fork (leaf 0x1021f43d83d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1aa33462845)) (.fork (leaf 0x1b616c2981b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b819) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x20220438841) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1a432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc658523e)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x12e25449883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x108a0f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd55a3246)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b21642b855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043f879) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61bc3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233448851)) (.fork (leaf 0x1021842f859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce1a433827) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c244)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b61742d84b) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c69853)) (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1d432835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc9d8c240)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346288d)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5)) (.fork (leaf 0x1aa25449815) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea39471865)) (.fork (leaf 0xf61d439853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb9d6c236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x12581a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xc217c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x87)) (.fork (leaf 0x16e2644b893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61d439833) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbc5712e0)) (leaf 0x3603c0600b11582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3946a8c5)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b21842c857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043e879) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61ac2582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2b45288d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021842c851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10413f) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1f23a472869)) (.fork (leaf 0xf21d439865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc3d802fe)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742d81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16224447889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb355f2bc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x10d1a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10e1ed)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e634c59873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61b43584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233464851)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2344580d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1bc34867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcf597242)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19631c61883)) (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14622c41803) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2ec578ab)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xba1340e80d)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ea1d439865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758730c)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ba1742681d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a625c49883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c436851) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11b806)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda19426845)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d85d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d80a)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1111a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1b21e42c857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043c841) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21b435865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1322240c809)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f88e)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x1a22c448889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb5563234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c63857)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722c454889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd4da2246)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xb215c2a819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2c45688d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e234466851)) (.fork (leaf 0x10aa13) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11e88c)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb155b2b4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be3646b857)) (.fork (leaf 0xd219c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd159b244)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61742d853) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xda19422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1d432855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215429845) (leaf 0x120890)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374688cd)) (.fork (leaf 0x10c15d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb956b236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x104a07) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5602c)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394628a5)) (.fork (leaf 0xf61dc39833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0xb614c2581b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x11e23445883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da3ac668cb)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc39867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x121812)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2dc578a7)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de3b4758cb)) (.fork (leaf 0xf21d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4d82302)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d6334658c3)) (.fork (leaf 0xc21742681d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1a224446889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb4561234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e43b859) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123896)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xb215c2a849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234466851)) (.fork (leaf 0xfe17c2781f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19231c61847)) (.fork (leaf 0xc21742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023846f8d1)) (.fork (leaf 0xde1ac3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac6686d)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122894)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1722dc5a8b3)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0xf21d432835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x10815d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021c434831) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8569236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1121bd)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43685d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x134838))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec558a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61cc29833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2444688b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xce595242)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 29 1 2 (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19631461883)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220430841) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1b434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x1be27c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0xea1cc32855) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc6d8623e)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47a8bd)) (.fork (leaf 0x13625449883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021c437869) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e434839) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043f861) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021842e859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e23a473869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xba16c2681d) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10d18f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb255d2b8)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1dc33847) (leaf 0x106605262))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xea19422825) (leaf 0x130830))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1d42a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba15429845) (leaf 0xca58d240)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3746688d)) (.fork (leaf 0xc217c2b84f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x85)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba56d236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167216cc2d91ded0c1616c8ef485f70bec54843038dda1b64157430190d2221217fc59f15d2165a17ec5af0b3505ce2b6817285f70f7457a83de85f31d8c3b38a9e85eb06d417a42f79d3a13e474f42f58a5613c42a5857885e32a1c39e87470e610bbe77085c31dc50b6e0fd85a085b33bc40e28ef285af1ea43d3819485a71bcc4e142d1950e1cbc596872c859b29145278a9e8597132c57a84cc85872a4c0fd82c2858b2a2c37d87f68307060c54842c38b62167215ec81b0fe50ae64618194856f2a3c1598af906d10ad643489bc85670db454742b18b362a4a043c4c7099e021c27a819a855f06a43cb86bb0d690ab65188a1685571b643aa42a98836105c0cd42a59456277c53842a392e625d40ca42a1928a252454f429b91ee0a6a14fc93912662a7a0c1c183119e0a6e47d819c852f046408d819a85272904518859c850317642cb427f8b2e09d61d983b10325060e54888cb0306233a138c3a7074a064a136cf131e45075e0eb8d7084d3075c6b7426583ae35b212cc1d71ad504060808c88849b0404643424b82023212124c101190509160808c808393072463d4241839231e211fc1c918ed08f60e48c748473072463941cb83963172111c1cb18b508860e58c58843f072c62b421d8396315210dc1e117fd085e0f08bfc841f07845fd420d83c22fe2105c15d17b9076e0ed8bcc8413076c5e541dd83ba2efa0f1c1dd177907465d781e303a22e82103c1e3173907d654186e082df2a040b741ef8156124408541e9875a064a0f3ca8f0aaa0bb41b241df8ec21b0439a41d9834e19ec457867683af35940008d6683a72a3c02a836d009a043a01ac10b006a04420e7c08b010507364bb89790329072e62881a918a507266378c7102db05b4544415f98be2b5c630410198fa06c463f40ff81fe30a2005c00b187230a40af800b03aa078461c810117de2ffc608800b18763064611415f98062b3c602410198522f945638be68017079c08081e1180207545f981df17c6076c5e9815f039607340e781d30392002c7908f1f16c5002e0058b70839307245bf41d383ae2e220e7c1d3172d07360e78ba68397072c5db415f83b22f12080c1e103aa05740ed81dd182a305c6018c0517fe2fbc5f88be517be2f345df810103a207345cf8ba117362e3c0af8b8c82032ebc0808ba883cf306461341e383c62e2c0d28b8c83c707345c741e197ea06ac5fb41d582ba077c5f0415d83c2078c0ea81d1039a2ec45d98bab173e2e845cd8b8f02ba2e320f1c1dd178107860ed8bce83bf077c0ee81d91785077e0ed8bd083bb2ee40018bba83b72f1c0d38bc883b3072c0ea8bb48397073c0e58ba4839f074c0e78b9483a7075c0e98b8683af075c0ec8f1f1e3a2d820ecc00b16dd075e0e48b7c83ab072c0e88ba28397073c0e58b92839f074c0e78b8483a7074c0ea8f1d1e362d7a0eac00b16d9074e0e48b7a83a3072c0e68b908397073c0e58b82839f073c0e88f1b1e322d720e8c00b16d5073e0e48b78839b072c5c081cd039e3c5c78a8b58839f002c5b341cd83922dd20e5c1cb039a3c6478b8b5a839b002c5b441cb96ee07265408b72801729f45b2400980122c5400541c780122c4c00541c580122c4400541b580122c3c00541b380122c34005400780122bbc0054005800a2abc00341b1800a2ab400341ab800a2aac0034003800a2aa4003400180022a9c00141a980022a9400141a780022a8c00141a580022a84001419d950629fc54d419b950229f454c419594fe2a0c54b419394fa2a0454a4191801629ec004418f801629e4004418d94ca002a0c5ca63001506264ab800a830f2554005418592a6002a0c1c861000d0606414800a82ff1b94003417d8d2a001a0bdc673000505e6336800282cf19a400341658cce001a0b0c661000d057e324800282bb191c0014159800e1914002413f800e190c002413d800e18fc002413b800e18f40024139800618ec0004137800618e40004135800618dc0004133800618d4000412f800618cc000412d800618c4000412b801218bc0054129801218b40054125801218ac00541078012189400541058012188400541038012187c00540eb8c320022072c61700110386305800881bf15d400440dd8942002206cc3070009035e182800481830c0c00240bf8602001205ec2ff000902ee17e800481730bec00240b785f2001205ac2f5000902ce15a800081630acc00040af855a002204ec2a90011026e0c58004813306240024087830a0012040c183000901fe0c0800480fb05fc002407b82fa001203cc17b000901de0bc800480eb04fc000407382760002038c139000101be09b800080db0304002406b817e0012034c0bd0009019e05d800480cb02e40024063816e001202ec0b500090166059800480af02c40024053815e0012028c0790009013603b8004809701d4002404980e60012022c0710009010e0378004808301b4002403d80d6001201ac069000900ce0338004806300d4000402f80660002016c031000100ae0178000805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x92c0ee8c67047d08261e48c92840f081c124823d043e3192103c3c91921078e10683c3079a08240f1820707c90fa62d885c50b820fa21a8c351151115164328a8c84ff2a4c2ec827e86db069c052836c886b117421a4541834e19f433b4083834e022404143fd9516206c1fe43fb8baa0fea1e0c001078105060d4814b028114f60d380c5014a020a29dc3fd15150bf617e8a92867b27bc4f9833d09d90c5e0d483168a6f069c1b6434389ee0d0a0efc1df150d0ed654983b505010766351879103b114ce02b806b081514b62088ac5081514964948b21125d148605d80d70995147e549859d1612166a186c30d02250c0e4ba83028a331fcc54540c38356030a28bc59d152514462cb8a928a1f167c54945058e6e2a1a1ecc3d91521140e000883889ff071c30840f581ea2a1227dc7f5151513e63f88a8a89c3234454844df919a2a420b7c16d02dd0aee00082ba89bb233c54844db8366256226cc88d1519135e4458a8c89a706a40a043d787ae2a421edc3db15210f761ee8a9087c30f8454844a78366129a268c1a7010503be0778a8481f303e454240f181e22a12079c0f3150903de07b8a84806f069401b44c3836a15e20e0c1c1150d06ee0dd8a86836f06dc54341bd837a2a1a0dfc1bf150d13060d486b484a7094c544425584aa2a22128c2511511095e12b8a8886cf0d9c54744bf8e662a1a25ec735150d12e63978a86896f221454644ab838e29c2252c88915190dbe1b78a8e86cb0d945474009801229da251ca15152512863fb8a8a893f2864549449d942e2a4a24cc5991525124e0d38676891f1fcc54544878fde2a2a241c0090c35088627d84ff1539083e54386f313aa1cca023c047151a195c54341dd844207746238c3f187a048454241dd841e2a1460c8c1d03ba300c0658c04866f38b419b8e2e88ff2a2c3f88b330fe906e60dc8a8688fb0c7c1928192839717840b581ca81a3034c068819288e7249c5a2892c88e332fc3b48cc086d32a3c1b2836905c201340cd446d93de11ae4df8b4713710f961f28bac85df0bbc773446985de3b92107c20f18650f361e68bd887870f0c5f44467832e06640f44463951202ac14c824e88bf221c54644599d82159c761443984562b6411744359522118c54684339096234a218ce2d11fa38ba217c36b092a1ac4086442590e60c84494441f8eee07cc0ce8005800a066a20ecd4b06d63522202cd1f1a0633ea201ca8501e22b2c07743ff90361fba1fec6a10fdd0fee17684ec87f305a454443f59456289454f43ed91f223d454f43e99432229c54843e79512096c12b43918ca222121b5c81f15150bfe17f8a92842f055c1a3420b886623f454841e186d62a3a0eac70f0e2206520e5c565072107260d2864c82bf1c2c381819482bb22bc45581948203043c562811481ff106420a8a9c81fb376c1c58ddc81ab24ac5a489268017057c1f381010392076c63681cb042e082c005815d03aa07846268c3d189e300c60c80fd180630f45ea80d5150903f65ee8bf101fe300c61e80fd17c903fe5ff8bed17fa304c61180ff1869082e1058c0d1832308210bcc19042e308c61b800b189d0f9e1e48c9682bf32ac65483e71932057c64d43e783b631a4120824d04470f2464a41db84460f9c1078c3703b6085c61243e79896083c6188c29189230fc5688c3c841f076c60c8c2083bb074460441db83a2082c60741d1841e0f9c1f481db03ba0f940e843e9879a2f6a1f3c3c317d50f965d480611755001e6ab80071ab10f8e6c980051b290f7e6d088731b450f5672f84951cb90f4e75b83451d710bbe1778ee30b663b82177c2ef15250f3e78181c71e09086e78580091e19085e1058c1304360f0c0ea8bee8417085c1e783cd04150f3e1e18bec879b2f54542809717ad0f266458a8b0e2632321e2cd8705e63612127c24f15110f0e5f280ad17cd0f06173831f05750de654988ad06f10aae1558194877f2a441df8b4b11a10efe4648a9082ff1d540bf875886a72a242f0835315120d441ddc0a303350d4e544816306a507d63aa875902da05fc0fa43af952628545a58a1a83d30ea40f443a580da019c11443a393762cd44e0439f9526294c4b68a148727101c05b840c87230bb4271438f92ca259c0ca438d8e622a1a1c4ca8f09220e1602d836486fb1bf4545437b83ee07e40c94379945a257450e437790120a2c543437584ba053c11743738b720984115437182d2093a1b6c1f901050d8629a84c686bf13d427b819a86bb2a3c1b58ab906dd0d6e449889d03390d66548884b126e22b4516835791962a421aac5af0b410d4e12e825686a3093c12a807b069f097c0cd434d812a03c21a5c29b0812242c488819c8693273443389ba868f08a455e822c868b275c546434382a20b2a1a0c4f702a2132a19fc4f702a2133219ec2ed151d0bf61cc82fc80c3018454742db8bb20b6a03cc07903350ae646282b8807300e4542433b90ca065219cc8c310ca24a2177cee11dc60bbc5198a90866f2414480819c866b219c4bb89ba866721142e083d8866325c44b78194865f0da4547432d998a336a195cd0f04c6344218dc8d315210c662db822c862f1af435a43159d9606d476643139c5a10747174311833a2124469430f8732166a186cac3021d0c2e6ff8e14861339a40d98e6a860b3bb41824307960a)) (q (ReplayFast.packedGroup 6 0x10842148a9c8d272a4404a85c107ad1a46548845d05f505ae54485e102d60942347c1e30c460914238832c8d1b0a1c078468b812a025c1ab468990d61a1e49b89288d0b2a140798abd01ed1a0e047825f045d09b62e0826c8d032a2c24784a10d3a0b5a33ecdcf1b5e36e2120c0951509002e31182410d0232b433f867d00151a06104800a8cff079464c462398be055c630445988b22a3a0f1c1e31509184630886231521187e542861f151919f60ee81da8c17182c54840eb89c6139c07584f28a53155429446798d3e196c2ed467788e2326a33ac2ed0ce715542714671950e00ec29a8155037117b632285ed033519b60ca815f0cd919be24a894b082119b634f865b039119ae17284170a59048661f8121187919a654284f709ea0d7c14b80390af1199e22e84548ccb1a6c34f8194841f2a1c3b286f3041d198e02d8661807600da31dc9cd0c750b4e4ea82d28cbf0b1c32e4619832a057c36686188cbb0ba415d46578132066a26bc4d709b1193e1c0819a8a0b175c2d041df950e1d8436081df162e1412326c08b0a79192e2958a9c8c6f20f4281426d812a18da0e8cc1903a1078e136804703c519266dc8dce8a6732fc3bd8cc0808703d407885330086066a323c0f5008603c2322ca910122106c17d41e5997e079466046439c5a10b471746418bc20bb42038b0b082518660e686188c7f139c57c84ea8c7b023c1af463b93aa0d143178a868c7332fc3bb8cc08c6f055411346358b621682319c11307260a5a318c9a5093918be0aa84cc8c5b27544dd417d863605f41ab462b85d6138a314c323063a064a313c09f0185189665f876f1981188e6b982d51ae9188616381928c3f39442378e528c2335cc2cb8d7489e713cc308461d808e03ca26bcb1709ad186e26081948c33065435b84c08c2f389471c4615810a1342309c8450a05083e107838d96460e32105c20b033518462788a9c8c1f275437989ef137918366768d0288bf117c5a084a48623193c0e44165896e059426c41839522060c14d867f0621182e14d819d10921382303ca87000607cc3c14463951217840b58462819b033406781928be706542f481c88be3200437787fa8b8716bc2e145ef950e06ec56a81c08bdb2a44167841707c117ae54985d905fd13ee2438b2f09f517a638287010329179e0cb819286670ccc54845e58912032422a45df8df21bd40ca45db8ca207221a6c03b069914de1d680cd0a6d1746544825f0146094a2e7ca910cf628fc2e545cd8dea0c5a2e5ca91109616322e4c8430a05171e022804b01ed170e2e1849c869b2a14143834c8b770bac15d45b9840a080c0c945b3858e0aea2d6c09507b116ae2d785a08a6f02a404485368b4f2a4c51689630939169634c849288df11bc4a18a908b3f2a140238599126e03c404a8a908b3b25a44b581948b3721c44934599927e2a322cbc84d15190b2616382c90b1b2a4449b83568b0f2a2c37788010941160e54587050d4a121a2bdc72b0e2a1282152c4f30b9613b20e3c93d038e202c1524579950a03e455f80f28aef17840b484e28aeb382471145739bc237da2b8cdb51b9508366da8dd083af08340eb456d9a2a34a21e4c3c919fd126e6748cfe88f333a468243c5878a336a10ec21d196d107e64f8cb687bf087465843d3993e32c21e7c3cd07be345a1e6c3c907a634021e4c3c9079e33aa1e4c3c5079a33721e2c2450792331a122c21d048a32ca0e7c1a7002609c40e7421d8472087465043c38ede07ac20f431595161c1440d869d0fdd0a9e535878482ef0a9c0bb4207893611e20d1c56d034505c6303817083a307446168207078a311211cc1d104720f0c61742ef862a0bba1eac3d505dd15be74d8ea68ad73a6475345699cfa3a2a2b1ce4d04c9157e7148e3e8abb38ac71e45599c5238f22abcdff1c2d15466ec8dee8a93092c6e040079a6a001a2a3cd37000d11a66858d20883b3434691424d99c633d2005c00b19a509060058cd083a309040e88c0a8483301c60f421b9df6086a111cefb1dfd076e0ed8cba8413076c65c400b83b6002c65e41dd8412328a0edc41d0446093412081dd03b631aa20ec209194d0f961048ca484373bf410d42d99dde0b62177cedd05dd0f8e76c8468862b3ad418a43d59d660c52134ceaf04d1099672d826484b3396412c43099cae0c241ea8e6286130c24737424b9b02092a124cd7f049108fe6be823e83af35e40eb40079a8e001a11ecd450479087e6a1821e841b34fc10643df99fa0f4e67383cf99b20f3666183c9995e091610e8c9c8473310c103421d878a0f24122823918c6310410e43c98792323a1e2cc2b0787301c60d41e39736078a136cb9903c5086e136821b079e3c2210dc21b1e2109b613683c3079e3c1a1e1c21b1e1d0c5618a8ec907a63afa18ac3151da509a61348ec707a63af2134c3151da1099613283d51ccd09961848e7284b309641ea8e6484b30c24738424b849609641e28d9084b30f8c6cf424b87be36b2124c24904960f146c7424b87c63672124c3df1b5508fe11f8249078a3632124c3e31b3508fe1ef8da883af075c11f83c51b1508fe1f18d9883af0f7c6d3400783ae001c20e8d54800f001c6b1423d84d208f420e8d52847b001c6b0421f84ca087c20e8d50843f001c6af420d84b2083420e8d4e841b001c6ae42098412) (ReplayFast.packedGroup 6 0x95c04a8a8d0d1221ac17a83dc84af2a443448a8c842b0fdc54384fb0bbe0dac27c86950d4e2a2c27d836b00de085412b46a78dd201cc54480ab049d1a561bb814d044d148e099812d0a462a2a2e7ca85152209041f743f7832e052426983f885eb166449440438c022a2c02182f507ee173c16b8a91115a1a2454645cf950a1bd41fb82f50c02010c54888ad03522a2c2bf85890b262a342398689032a1a5427d836b0b9e1b94039837d09f21b8412787050dfd173e5448a91126e22b423f870b14621b842e7867b06ae1a9c543470b828a1bfc0cd8097017a03641ac84c88e0b02b42a046e5951e134c3708a89068e08ec08d87148d2b2a444568a87032e134c372834700f61c341438695012e28b42e546e5952224dc4568a310dc91c0602a830c8deb0bd42c485930dea2a2c27d806f0e151bd60a48a86812f025c5424695950e14d435a8695098d1b962e7867b06ae1a9e29a8597098d171e02a819a8a4720042ef84f889871e4c5188a1e87ef0bd43008043152221bc1fb442f884e066a1fbc8ad125224dc54643c78d762a2217ac60100862a4454586a50d460f1c2c88589035206544568a8d10ca24dc17a892e87e721045464145828a09741a343f180aa044a1e3c589078e0fe21ebc6ef150d0f1e33a8a8e870f053411342f59082219445682a30a062a3c47582f302631b545444043808614742c9813102d22a22098c14d09a5027642d850280e328bc50f404382621bd430085f50bf615fc2c485930b2201c42918a8d00e21c4c5438701013a0aa443981a915160e1c36f86a50d46065417a86a1150a0aa437586a30d4a1a9c20b89dd1086152417983f10b8e010c07b80470066012425b86e5126e130c25a83d685eb0fcc1e386a10dd61a9c2e3864701ee00cc02482f50dc90fce0a684c6870f1c4c543870105522a1408d80710e262a1c5428701013a0aa443981a915160fbc3828927092a0e1c0558a88870f0e1c20343f18b3210dc26c8a8f00aa0e2c1b3438783522a2c54283ef0e0a0fc443989290b32249c5428a8b070e00cc20188090dde123c1fc870a870f2a2c21784fb0f261bbc1c343ef9002053437f4387891e053437f409d855221cc54588b907de0fcc542838707ee0fbc35386a10dd61c641f783f702260444019809d0af11c6608980ff007a010417a438792522a3c2cc805506ce01241c38403050603fa2cdc9690b35158e42d85628e2f2a2412b8ac304a51c5602a842e8e031c040a284d300f608a2380ca8b0f261c0438585868e270fe40a584d28e1b05242e4c287044d166e43285c88ac7217427143e7924e166c2b1407195160f9c1fc870d032e01c454387090dc2089c404852b091d1c361fc814d09a51b865458793100211fa2eec9ef05a5158e43782d685a721a416943e787ce01cc03786e087cf2a2c35281a90d46065435086a70dbe1c340cb8071150e1c242958713082a106420b8a110f260f9c1148a8904ba2a3443285dd150a066c14b80490082158a2eec5dd10ca172417986f68e27161c2508809044d1c360a684d28dff0a3c113452b86d61bfa098c6f5151617d42fd857f0b12164c28a8535150e04c426984190a5604a41f3870b09f61a9c3508a850da21c3414a8a888e1b2a2c08086ef094220240a2870d0af114ae29580fe8e1b00cc154470b86d61bfe37f8a8887cf1e4c54483e704b60274115413180de1c2c29a8a870e020aa454588010f262a1429581308e1708a411380af0a5603fa382ca8b14260ae437c84f88e070654151885b10ca140a2e3c6a70b8d1c060ad8a888dff02ac12746fd8d4e1bac07c413181fe04c423f8a8b0d4e1a8407f86fd006615e4057809d1512080c2ec80ab04a91bf6080836b0b0d1bde54781e115720dba37ac09515091bb64ae8a53143d1bae08d8a848dd31aec54446e7950a20044028a87007e03ca372c101013a03fa370c3f909a51b7e35282b88dbb1b5c01a839303351b6e088830d013e01541af46d78232028408841f3997e33040f581f303351b5624881bb8156101a03fc1b900fe06ea369c227010208aa368c11d023e2a72367c0d9033517c640d85f08d9b01a403182248473048411c45058b621412311c36b04ad0f5e548862307ad1b2e54880950d261704311cb0307b1187e2da83d88ac70c3434284378b32125421b892e857b1a8415e41b1836206722a4c59d0b91116630f85628613187c18443e58c460f920ebc61103ad08fe308823e84931844124421d8c221522104c6230411077631181dc83c7078c311821c83b7188c0ed43c98c46078c1e443cd8c46078c1e643df83c6188c1ef43cf83c6188c1e78d28878b188c0f183c4848b188c0f182448473188c0f1823883a3188c0f181d0849b002c12643d588b20f52177c45905dd09a622c82688ad339d42b442598c3e0962132c61f1c9e0992364ce751cf11b1e73a8e7a8d872a14064845701e90b562cb82d51521177654e84f30a561332246c5dd0aa6123414e85ff09051b06542811b007e03e235dc16909a51ae60c981e905d6101a18aca8b062a206c38381950d32121a35bc19b06be0b3c26446b5837201140df43ff87fe2a2a28dc51b068a26f2359c32b1a391ac63f187e103391abe24a894b151e0bb420346ad80b6064a34fc0f7156203d234dc4df1682137234bc0c902211a5605e819a8853))) (q (q (ReplayFast.packedGroup 6 0x23c07d479d8ce615543cdc07d09d91e662aa84ee86ef0ddc38ec08f0e391e5e03482548f2b098412d8a9c8f1b027c08a478b851e12823c4ca8904ba058c38b41e1951e0dbc55c81e08f0f1ff440984a08f0b271c4f489c28f071e5c3cc819486b7376c1ad8ddc8eff2a3c2b2805f06c91df643485408e270d1438989ba83ab1a8c0ea477b81561224203424b9a760a3c69c41db8496076c3b88cb483b7076c6664771997e33045728cac8ed337cc6f8839d11622a423b3c59d0c351d8e2e28a2d07b91d8654782e108220304159475f844e02bc114438187022a3a3abc1f70d75167e04a8287044e13665738224806700f401981c0894b2a34252859f09b10bd622e82f48ea71154230845715391d4649b8599051602f41ec42df85be0aea188c86b06211d36434895b13de27344e1469d8332198a0e7c40b039d1a6634c869d0329018e03187230b0a030a3a5c4890069079664d841f150e332466581e5195a0f4a3a3c84102ba140a3a2c2f306c91d0e04a82268e830e744568a908de322e44a589268a2f2a4c2d88516883b10746838cfa8c2324dc45689308ad3004400b81e905ce12142034265819613e2022c4cb037e06e4022835e847f09942b4421f843e08fa104c2091999092e0ed8cce84930924308824b1b851ba61248dbe8acf09246de44ad8ace2a3a147c28f150912a6099812d10e21ba2116c4a9095a08b2313c0210c4d03de542811b081603da2a4c1370a91158e23e856303251a3645684c28b5b2a442e085ac8cf31bc433c4663818e198a329ca850ca2194c3468a868e7b27bc54782ed0ace138a199c8410665073e00681ce8e770c7c32e459b9186166a39bc397058e0f0234dc69b1521117e22f8a8c89f713ec545441f87ca107a39ac39708251cce04f81108e6321c443781948e5f28c424f472d8f261272395ca2d15251ca64258a3f11a91c9e4258a8c84b3392412c4721839a128a255c96d1525059e51e84aa82c3059c0b0875e8e37122c22a40cb81962a1222cc4590ad1015e38d805702aa2a1a389c86915191b2612283c5065a079465646a7852e03d208ac111157204522c2c05300b208aa184c6c91c8a0c22212c0210032123c1b58351013e2a221bbc06706ed0866353842480af1c9c38d8721043216142be858f15161bec02b871315111c9e390871b043216142be858f15161bec1bb47218afa163c391858f0afa018c390808f15091c8e033806d0455018e031806904551c863898a888e3f016c1594713804200641a780a301850dde545806d00ba0dda02bca8b00d2015c1bbc22b06ee1c4a38ec021003e00641a786268e372a242be858f004200641a7834715091c661a38a848e2b22c41cc8a908e27123c1b58254867721ac19d470b81820e940cd45179526126458385168e0b1a9435183308deb13dc0b1863e8d3f1a7c54246e993de057c4dc46e58182066a116c35f00cb089c032822c8d8f340c68c46b18b8202541184239950a306411c46a7926e2a3234ac1cd10de140a313c2970c4d0d3e12e834e8b4316d42d0468789c602e4275434d950a117454280cf0699147e54985d703f6147a325c8b711760652309ca8b032a0b5c35184868443047408f8221052d173e298864a8b6724dc4568689067206522cbc3990bb20d522b1c2e7072e16ca2a0c8ad0d0d14b654485e106e1148e14782bd857a2a2a0f8cd0f0d623442077c049009a03ba0f6c1ed03e22a72253c0a709a1102e06280c703250fde7248e9504b20fce3638e86842b0ce4494886b05ad036e0b4863e80872a142c8857f0c02010c06d821487df1a943518194878f2a44167818686fb025404b858c821b042c565810c8517166449b83dc84af2a2c3528522842b283c54582150d4a1a8c0e64215951a08542cc8937152202541ee421590d224a206dc5910b12010c54581a901b61b7c35286a3032a15fc10a8a8f0b26095c437850284af095c03780730dd1095e12b85550ac5095e179852c842b1a940d486a3032a2a1416a818707e5036e06d8a84828b103457b840a81b7053412b814501b60854021859307ee06a415c8a8b0afe16242c98591078e01cc28e837d0dc20a2c16b8a8907de02ac206428b89f2173c37f85970d160a2a1fbca87032e1ba21f7c563151a2194309425781b6180410a80430afe164c2c8814d151a2a2c0d482b9030e095c370893706720b5c374851506fa131c27c884b0d161bfa12bca87032e1ba20c3ca9107c22afc1ed41458352180410a82b9092a11cc54640db8352180410a82b9008617d42fd857f0b26164450286a701b612542398a8c81b7095c5188a2d029a0d1c34a8a8b04ae165c0d482b901b628c40a680950dfe11fa06dca31029a0d1c5118a2909f60dac23f86ef07fe207440983ef1512025c0a2826104b60a2c49683bf151e061c54f81b50da22a741fb84a701b62a340888339015a15040ca4695950e065c29a828709a6133435a807b0d291a9e2c9857f0b22010c5028257145a05342638515078d1a5605f819a87ef02ec1c1819a851724dc546425795220fdc55f83db051628bc16786e104ad0fde548809507b90a2e545870d150e0fbc23f4257950e065c29a814b0596134c03e819b0d6a0a2c23f42159516164c10a87930a460fdc5434215826604b454585890b2615fc10a80430c0215fc2c88a13150a) (ReplayFast.packedGroup 6 0x6f60df8ab1037907960f288368823379c41d4315852a13ca153c6a30e610a46372841083eb0b940cd41818922221a0bfc4cf15aa13220a0c5430b52118414884fe824f2a4c1d5851081d71e9454440758f6a1edc26e4045950e12b45468a891516225445988b508d625b402280eb00ea0c8c0fe84ad08d625dc4bc831481d72a1c5468a8b1166227425688b508d622844b6889501d601144598a8d151622d454485e1151e12b4235897912ee1a644b68a87113a055454485650dea0c5440d88570f520b5c24787dd0cb60a3c4de851b150a1d640bf81f5138e1ff434181810dc613d40a0819a81d72a242f087890156122454780d105da1b542968169052a174431f80eb06be049c1c18055061a111c15b4141854e181a022c8b3095a2a3454588b508d625dc4bc896d150e2254544804503fa07dc191869907fd01165468a8b150e225454485e1028215a45468a8b116622d4256846b12f225dc34c8a87113a055454485e1062a206c3d4848f0fba0a3c4de8345008915a63c480d08647178454786f501a302ac24485e1151e0bb42b487d701a2016c1918817061922d63838a8a916722d45438a8d152612b443488b2916b1c1c5454895895a21a444d86a30d4a225438388b2912b2a4c0e6846b13821fb41a28894916722444de8345106122860aa85430b7a131a44fc0cb090d227625689630e0e11aa44dc93710d224a217fca930baa0bfa44cca8509ee088431e48979a6208f244aca930ed212720d8c42d03611b9602e80510dc9224e6648836912326f45a889b88faf07a43eb48878766221a35dc0a1085a10220a4c1490d750c3e2da830e8fab0ecc3ea488f9bca20ea446c0cb0ef9222e0ff82010325222602c806d028910ae24a8445125d108e02384b683db38b4717883d0856108c0f64887814e101a442c32d19dd126e196849a87770aa41dd488380fa094a440ce2d1c5e190c0d848779b76373a0d8c91103610aae0af82aa90eb379441d8e0c846b08d411b8406902f0acc40b84088777104420682e10775087e696821e90e30cb46778d028d9f104402e86ce90df0b9c2034863869e08c2430c2e70575094654480ab15121e5414a82508c7b1a14542803f0c7a1a7a42fc36b0a562a2457380ab04a10f8e1f18192821b02ac086485d86d6121a32cc3ef12510c4632c831085e3194417885da90b324dc434893090af206c1ff8b39091d215623084fe90a725b452984c28ae715c42b9485190820272396ca9314621cb2427c869138509be687826f1a21002640e8008909b2a2c37d879309f118de42a863685030eac140484995161bec27c484583fa13e241fc39306a120f6321819b0ddb38b42138e2e82b7229c376414382b6050a0cec76f0eee06723abc1490ead09e668782791a210bfe1d582fe906706ac0ce476982aa1da2404c039106520164cf89a1153d0f8e13a83c0860b0f8c18245a38b4616a454e47e58b8a28fc26347698b8a28b426346c9900a1f94364468f900a1f9434745738ed215ca2abc7690aad0c2e3b4830a83c71f940f143c98fca20141e443cd8fca20141e643df8fca0f7a1e7c7e5100a0f3a1e2c7e5100a0f12122c7e5048907463f281d0865b2014196424d900a0932005c8050016338c67b42d990120b62182c809060920ee3b48dfa907320146704837900a337a26ac7691bf9011626584d5008920d62e285b10939135626a85d09067013c01b44999526143c575849889a7052c269483182aa16c4263482f852a048c399482d82b6134a415c32b19f10fe61fc852a90532a4c17f81ff04e9209e4e786fb1375209651680951521169e54988ad0b4d208e4b6846c90431c1c4de481f952628bc3964819892a252c20447ab829a1eaa40bc06b009a1b9240aca8d10d20e8a408c84b0f9d050e0a184d2901f2a4c456872e901b05543d5480b8662138a404cee90bc63baa202cd09080909f60b685e3133a18fa137c26f151109e613e82790335201666a81fd19ad1ace5448cfb1a0e1aca0fec1fd15111ff62678ad909951fe61a7843888df11bc546404b8096066a3fbc5d90fa51fd61f98e948fe72a4c2ec82fc853f0a7c18d47f18e0e11b22f3c1990bcd1fbe2b681d6881f103c564841084d7343c1358d108fd305543f447eb8b6218ba3f4c2870d051f9e3f28c290242091211cc2390fcb300c0658c048fc333bc68187a48fbf159c6e9462f8a6a18ba3eec86710da06523edc1550b3d1f662ec83990b6a0ac23ebc1930fab02a420347d38c020eac31a47d18f1e1e440ca47cf952224dc18d467990d619e20d8c427121606c23e6ca87007e00f40db47cb83360b3c04347c9950a046c3d941bb8bc206ea3e3c2ed0bc21b523e2c0ab0f811f0e10f8d191a590e5e1cb81928f83101c58184088497052c263414182d2050210fc24b043d075e12581d6847b092c11e45478496151a003c24b000d1efe2e08155098d0d5e5488a3106ad06c60d8819a8eb31c1c40d87588f7b0e5c16e82ba8f770bb41fd807d09c51ee613a82b08f672a1401f8578873b0e744588a90848f091c11d843880bb104402e8406855b2a4c45682ac8f6308041d980a701051ebe0a984f709991eb62188e188f5717041134781997e1e0466047a58656346207ecddb1bba03f432746ed945a1bb23d1c2150f4e0fba3d0c937151917c63c985f08f3f)) (q (ReplayFast.packedGroup 6 0x92a0e7ca85019616442c980a7010501fe54586010d422a140658a8f0b2215fc2c988730a2624bc2158a8d053e01fc5478325005e099a03fc07f0d461a943c981a907de092c2a488e708ed01fe23e81cf09a2185454880971462172c03f86eb07e111de517859d143d0a7e5478325005e099c5478873085616442c482ed080d099e05080a7053d02ce08c8838810f164c1ab841b053d01fe29a808680fb00bc2c98a8506ae179c54587930afe16242fa85fb08361064021840b0326069401d8809055201f4351847f01660a3c297852c80fb2a1454587930bd201f4295858709420a3c2bc807f0a5e1b4203ec16d00fa099c0bf4357814e073a14fc0430325099e3c981950b3a1afc30d415b82b62a2a0b9c6d9067500be0178173058e2a420b9c017002200541f18a8e82b717a41fe40df902620741f640dd87da0a7a059ca8b0f2611fc370828f00fd00be4a380b10b2200bc5478941151100be54580010c022a3449b88ad0f46251c05980b105aa16442bf85890b2617d42fd8a8f01ba18045458947016602c416a857f0b260b1c1608a85115a232c456815b0a6a2a3c24a80df14a624dc45684c3005e0d5c4ba891b129d037e2e4889d011e066c02a855506c90376339879d0aaa225437b84ed0c4e2a3405980b1115a03743bf8495119503760598a8d151e155444a8a85052e032c06f8937115a0b5400b82c709661c64270835711fa025c34f80dd08ea13cc23b828502e61b040b7826703351c6638c88d71511189e496849106ca015446d847f03360a3c050841307961384391426784ce189a4a7c67b0b65253636c861a928f16441e08a8e928705541b048fb91f62a4a478c8ad11e22a4a4a0c5d90da90c06546884b151a2734180493f856a24e65aa89ba926705b41274921803e006405082a90819247e14781fd09f1030e20d80a10232030a48cc5e1082509de2db8276879308e41f28cb511260f2248ac5e10a6e1d5c35c41bb85d606ea0efca870dde077a489c45d0e3524464e789ba921f025c045869a8c0f181c74e41bd837a2a1a486c0890b91242e614812107bd24261af862e84772a3c1b38b01056507ce0f98471150d042e11d823302151aa605686a902150e7e54988b9073d241e3a08417030d241615481868ce32a1c1438670879b30645428c2902420f32480c1fb1511035e2aa879d09da0dbc1b2804101ae018a393ca8d13ba1c9a47dc5d7056123de1af82e309d90a3614684388a63218403142238a6217e414682228b9305542e443af95260a8c1d748f1916222b445f464f8f4e16ca1c5c38b0c9d23b649b833b0a4923a61798364806f031c01b48e585ae127218ec3a906391566185855891bb125424580d491af0d3c1c187948ba71a740c9449790021b1425e44838ba6125c24148b3847222ca468c28f11a112fe3b284be91a70b8c0cd42ad95261e4c15646bd95261e4c518885c80c70d3c031819a875f294c1d7427b84f61af44c8898a85330a64544472f95261e4c39748d189b21bfa1c8ca8d10d60e42141ca9d0f2a0a0c115478b86d61e2a13bc277044903b607686d2919f010c23e48899112066a466c94b0d4211ca258c4b109d9135e26b8a8c84f713042e68157099909de13d82770335232e49b8869125d1eee2ea87ba9193017c14c88829183023c07c4063811e018a45fc1fb0bb20ac245ec1ff040211f245bc28f01e122d640087d109f11b1e67686c7043d22ce20f847111251ee62ec87b8914324dc19d842a913b054c1a3809b09991e3608c878c90c309744304895816a02ec0f0488788161b8a441c491021921860a9834690bb127c5ab849c8e670464399423d9a3208f22dece211b7616f242bcde909a9215654985d5056120f642588308e4f1c9c25b431d863a21823bac0fd03560d6a14dc29b0eea0fb21dbc31d076d16f66e7887483db2a1c41e81ed007e06da111c5bd10a9086e111821a907721a44de45658d42159241cc0a1022500be529868d125225d44b983ee805700ac017830c8e37032438d48378dd2374a0adc93702b514f6102853c8c3717a430d482b8cc615a40c941b9884606e23abc1970ead1f562da839905b51d1e06287468edb17643ea476b8ed61db454f480583a20f4a3fbcde90f6d1f862da809504551f7642084e082b7056c3d1886510b615223ecca890fae0d3c441819a8faf036417084088e8f029c089451f9c4e38e21e7c5b10a3d0f3667283cd0fde20ac1e746958b6a147a270c9370f9e2c6c27045578042027c1a843b7876e19720e7c013002a073a2a3c86502721d1a16cc133026e1a52124c5470491001e0038248843b001c10e422385b2088a26ac4d50aad1ef626a8e128f6f13547084209841220e20edc1db107108f6699823c8f07332c41b466d8e6219b230cc7830c3105260fb8148861f0c3c54947b590ae2a2a3d8c7d915251e960fd87f68be31a842f84759883617841ca848501460bb42094627803e189a2a4c1330a9105062fb81408ad303143d842bf857e1ef21e4c5691511075e1e481d68a17142c28682968e03217408546e58da21a5a371c11b0e011a6605281928cb7022429e4607900a3a7a2d4c28f09f10db6046836c879f0f3c0eb400994b600222b6c36b090d15a667d87e08acb252c42c452d8da215e2196c32d08f10f261e4832b0ad9111e49b8869125d) (q (ReplayFast.packedGroup 6 0x15402d825f04ba066c02182e107c602f4209407d84ba02041a7407195161e4c2c340378792087a012ca85012a2a345428025007a00bc54385910afe164c54586010dde01f4544853d04be00dc4ee80a7151a2a1c4ee8a8b0dde1e4c40081c70b0e1b84517807104ae099425e881d0d461ce43b388651086262c0c682f9042624d42528189125d029e37f825d057a12f4168865101de0b5c27c84a10d461ce43b34037950a16442c9857f005e2a1c0128a890a7a01f454586ef0b1217d42fd804301761e4c40085870dc2095c13286a301d2064c05380370f121ada053c4cd06be19a405780a681df010c546803d005e2a1c2c8857f00022194421859b0102064c179819b0ea210ac26b8381151e016c11d40e9950e1bbc00082c70c36131c39c8345097902ee542875f10c21adc05382c7098e144c2dd40a7950a064c01c803701ee029c2664081803a010c542803d000221942058193021600e421b80f680fb00bc54380250afe16242c9822900fa02ac54440378072013c28a8513006d01c63c9807080fb2a2c3c9858706d60952012ca8501d2009403e8081012a030c12f8a888103010c20585930b1215fc04a808101f20d5c2c880ef0216105c07f83db021202d405d823a81df03e42c980950b2215fc2c4813101de02ac54440ef81fe03ba098c11101562a22085c2970086066c0c9804f061a2a22040c07701021c5a07fc41707b602d420940f989222a3a077c11b06a103a654680d78c0216242c88a8f15161a8401e8473119a099c24a802f150e2a242bf85930bea17ec37786e10cf20af41fe8a8505ae0a3c12082150fc221942cc828b04b60d3c19980ff01de140c2a682f30f82073c1ae402580fa009406b8a8b0f262a1404a8133151e2a243d387a9007a16442bf85890b26180405c800f018e0c9402d8a8d11da22844208547061a0bcc474822b0a3a03a401b40d7951601f401282d7034a2a1405cca890b2216242c9865b0326010c037825f0e2d00960128a8d0c0204cc09b8139007a16442c4854705e624dc19d892f151e23ac0984025805e2a1c07c84fb151611fc147881b150a01f42c885930422102c012808b094d0096542807d005e2a1c545840b03261bbc0d28a85005e2a1c07c84fb06d600f42c8857f0b12164c5458601116a009412087e1032a1b4c546854108e621cc547849500b61aa40878493052e231c3b08a89143e294c06b810b017218fa115c6d3151e14f437183bb08fa0a7c06b4211805e2a1c07c84fb06d615fc2c485931516010c03786ef09f220042c2824e81f300bc54385890b262a2c06586a10d460fbc2ef84c102da009440084a106d62a24055824e804b13040b681a9150a01f401e802f150e15fc2c48593151617d42fd86010ad2064c012828f0422188c2504025950a02543698a8d004a0b3c1304025950a025411586d3055e2a1404a84c102da2a241b98025023e047414185cf0a0e133c516884b13ba287c13d854b0d0d009607c8025061a125422342af852e03e401c834f151109861e886a6820302541ec85990f462a3203ec2c70b220f04547403d805e2a1c2c8857f0b12164c54585f50bf622b450788b9118623145098a910bbe2a141ab803d0202200412086ff0fc2055c03e88011522090437f815706ae14ac0b6806f0c3606940c982c707822a3a03ec4fb113e160c36f861b035225340b68a890cd60d3c32386fd08ca00e43ca807d0325040601e8a1311862314545802f150e177c54288ad1522283c2bf85890b26128427c852b0dbe05b415784c102ae1d0a03ec54b0c5500f62c988b9115a2a44545802f150e284c46188c50bbe2a140ad8357141e16442bf85890bf60a3c25084f904ca0dac29586df151205b40d480ab09820c5c12a815700f602bc12f826100fa066c14b86dd007a120402785cf03260b1c263407d915a2a441678906807b1284132836b020100be03e857f0b260f8403e82d90fd614d441880bf005e15fc2c98a85113a023c0cd80890bce00bc00c804307f600f41928a8e807b2a1401c81550a6a0a1c0e1803d006d0fee0c9808915090f862e48a8480f3014403c42d985b22a320f0ca8b0e0e0ff20c3c895030e030405b81e086b3014411d42d980fa15fc2c98a8505b2164c03e8a85050e09b216cc359012e1722133c41705c219ba03ec07d151d021e048869e80fb01f45488a85005e16442c4859309220d5c03f800f04ce021c1768412853f22e438140a788ca13ca03ec29f00fa2a2c45c885280fb01f42aa83fb017e1eec1768a31053e22e454282d515161e4c2c885890bea17ec2488221014e028420988fd08361f3c54640a7892200bc2c8858915161804021819b00fe01540d380a70e8e056c35786a10a8a249a14fca85005e16442c4849105da060402e804300fd073e05480a3119d01fe23e85d280fb01f403f8a910f4101fe03e85990b2215fc3d083e10836010c542807d0b322a3c01785910afe0f64045847d0d3a064a03eca8f0b2215fc2c4859300fe22b445c88c3152212444908043150a061c1ab847d00f901fe300807f125221a4546407f951e00bc2bf8a8500fe1a740e7819304962a2c5428a8f00fe1a7401781cf0326010c0d483ef0d461a943c98477053e16442c48601108e1cc416c892f08560bcc473805c853f00bc2c8857f1522021c0c3424b8a6a) (ReplayFast.packedGroup 6 0xe761ce88ad0c46103a2e5c5cb1515168665684710b41189e35988968aa7178c2c484a28a97152c2a98a9c8c47105c54843bb8bb20eea206ca890146103412a43bb87320eea30dc2650335185636784ec8bef03bc2dc45f58e0e1d3203ec07d1c5917ae17184f50425177e45c87410f8d15462a88dc71ba5101e31484068bb7064c13a886e81df124405582e701dd0f4e11c83d285230a441b345d38bee17f454e45cf87561dea2e5c70707f903ae075821e8b670bcc0c08a8e8b4332d4449459d9a4a225a27ec731066213f22cdc8b10756149200ec021004600742d7820a8b2725b43f841279526180409345858d362a3214ac2950dc90a0654986010b720a022b2ca9111460c6a2a6cd071a3915261c789108a8f21a4074440d80b201b420645458f822a42285ccbf19821dcc3bc8a9e86731664546892d0672231428544c58f0213122a0c5c5104a0f62299c9cd109d14be2ea85a08a0301541b3403d832a0cec01e426b92562d3449441f190d22734098407d80fa38ba002c26b000a07c227ec70713de26e2267c5c50b62090218ec9d5099d0706163831c806700cc15b805103810e1e2d88386828f051c4164221844213f428086d08a5b171431743c3998232fc6878d1104de1f8c1e144378d8a10da28ac16309d5144e54581fd0e0e0ff2288c5e10d7113c62a584f10425142e332833b1255141e0a68017111616c4032450587320aa420941ef90360dac0f78a888a0713cc26644ff8ca21c9a274ca9312ba207a271c5c50b8216c454888ad04811126096833b089113864b78350899f21a4267404b8132012a268c1fb068d133e37d8130898b14cc41981f2897b25b44f789be866f142c36841cf866e000c0e744b99146111a253c2cf09ea1ff201ec64b00790ca61948808894b11740434493839a2a4a240c4d303250d86163836088ef2a4c2d788fa88eb175c37a446581921a12049ca91072a024a184c309062638d2228c1fd0f2609b2224c6f90bb5110e17684910825082e0cd835f041510f64788a88886f2a1c2ef84b888570b5441e441b839a03da203c3a11225036605e80d909890bfe549860105fd0fee29a8342810f2a1414b8087033509b6143826c87d30bb42bb43e18406081423e43cf8d1e1b24543429f85da0a7a1e4c32b15110f162d883e915250f0616882f312822a3a1d2c02506a908261048cbf03b6077464d8c9915c633020cfca8b0e12067a1c0ca91127611d206ec0dd15210dde097894c86e707ec282409b9512058c38b809b0c7d00de1e2803686cb1ee4549409381262a4201ec95f00790d8e45f8a92801327d400443578d2a2a4a1a8c8a510a10cce4538852862f2044548430795260c1c2884137826e2a2a07cca1d1525030e1d380f88123024406142f987620f020fcc1f90cb50b66192869c85a70f3c54942d18266151a0e7c1cf1c590abe00e801903e50a7e2f084088517011c078428385aa01120e3c4e1152106fe26681c7037d02165428119010a1a7a13dc3f5093d099e3c38a8a80d301a41908a8e80d32a340348a8a84a7275437989bc80d3113c22485eb0e0e099c221843d08a2208c2f08a8f05da18a413d81a902d212b41b1863f107611ac4bb83ef00d2206c2438a0d0f52280416b866d0ca621fc43e868b150901a62f080ab0e0207f4129830d00d20d7c3718a8484f718a41908707151a208c2bb42678a6e2a12132c36f00820d92130c0ab0e95096e54586fb1169093e4728a9284832174549422b950a191c29841c180920702114c5c1058e250a0bfc2d502fd084e2768adf09d1084604681f9044d082e167817e83cb05542e084d91019073e71786430415071e35a8656831b13cc16541898bf213fa0c3c8a30ac904de2478b39090d04c649c89bc8127024c20d83dc821707f43c983751511042624a848508e504064b1882681ff0aec0c940f9811614f207bc6fb0c5903be00b801104ea176420340e9939a0e8a06dc89308e2079206bc709151502e63cd84e2813b152c2a986d081031bec543407d91fe240c54f40438bae036a01ec843013900be08f8481022100962bf8593151602043c98a89150a00940078017008602e40174025951602043d4803d0b2215fc30080250196102c0008a8d0c9e2a441638100805f0e9438e4025951e15545478593151602042c88a890cb611f43d387a9142200f42bf802f0d4a1a841f780010326016c0128a8f0002064c02d847d030e03a45464025951a164c54580810f261644544865b0f4e1ea4508803d0afe03a45488095004a085c12f807c805f2a3c2c98a8b01021e4c2c88a890cb611f43d387a9005e2a1c377857f0b1218041bb80ef1516020454487a914222a3c3008a8d0c9e124454880d70dc503be03b81870b662a32074c8a10e8a151a060ca8900ee007c03140bb93de25b416940af91ee066a040ca8f09222a2c0178a870dde16442bf85890b26020403884a1051e02bc050872305da104a057ca8b005e2a1c377808109420a3c038889f150a15a41fe8a8f0b2215fc2c48593008611f405780a70176006c2988a8881772a3c248819b00aa079a057c28f1512124405586e308260b84298407795120d3c0cd834700ee1c5a053ca8f08fa124417080bd01821c7c1f14081951600bc54386ef150a15a4547849107fa16442c4859306d62a24055810d04aa))))) (q (q (q (ReplayFast.packedGroup 6 0x90c36b43e7870a0a3426a8a8c85872a2c383894b07ce0ff2102c28d004a2a142aa83e90bc20464289827504090a3654285e10aaa0fa454980570232144c13a857083c31784176855507d2028c1c281e109220a7c03582c3152601b4210806709fa19d4542828d150a2a2c2f082ed0aaa0fa4051838503c2124414f806b05862a4c03386d50bb619d42648a93111a2a32264c6d70d3e090c49d87e90c960ab2146ca87051a1e344468a8c851b0dac12184c900e20a32289c49100b60c340638a848587160402d830d018e2a120f0c5e100ae0b0c033806d03c10b0e1c288ad0146178417688190cdd015e5498a8b0e0e206c35081370ae2015c16141e1951607842898707057a1e4c14784388cdf2a2c0f083e78d420f9a1c2c0a3003215541f485e105da139c548873705521244209839b0709118e29a87fc82d72a24055846315ce05aa335c1fd06d6121a11cc23911261e0c3b883d28cd31fbc0f9849a8b5b11742d64635912619fc0e8414d926a24c2066ca910b5a170416388d1029a0332313c5c10b3d174654883950bd913f62aa821286070c0c27e405f80be1d5227fc4ff151916ce2e28316830317541768180853723e43b5829a86e3080c1b84545951a08640848544882f2a1c4ee8416861f2a4c2ea830e8b2f0bb42488384892f125c5434595912e18aa2c0c2750f8d159e494826b0bb61f1a2a8c41f0d650e16547847d070a064a2a0c2750511035630080d4882f194420b450799f2126a18cca9d0f2a0c62270ca8919f60cac681823c89ab22b422344c9853a0c520e8c1d111261e0c3b8880489830f0465a87830b42326c40244bd873a22142388c9a878f09341e341e38782078a254cdeb0f6d12066f587bc88f337ac26a446f8dd21542224c6e91ba910de2b38550843f346c10f4209841233c2217c20919e5002e104800a83b7076c678441f83b633ca1f2c1db00150f3e1e78478873b0f3c67742398472107a1bbc23907c907460e8841e8673117419c413982720dda1b4c5350e250ca645c839c84a3165c3f9412f90b616ca095ca2d0a81041e0978448820b04a40958107020a094216dc2db1515034e069832886ab003c28340db90ce1382003cd2504720f940ed835501b60da40034417950e200421b4005996a001444943c7883a105a003c007078e225a20bc627000d0f6e4ea83d790d226ea1e3ccf30d650f060e883e487770ea42f2426f951233ec195854c800b09bc157878100090da60058cf308390d56614812103c50d462e285b101f10c0e4b684a885b7200442642a3950a11bc07a40d9859e03641ed421783f621820a7c0950b6a07fc38640ed852e039c0764015802a0034445890c81f7053c0cd829701f5079e5488417078d059631a81be81832a3c248819308fa016c05983690225013e0278a8e814f179c240404f8d420d540b28a8501960d5435286a305460094027868d042e029c54283550d461a9454485d905c20a8c2b480c1004a08141d885690bb212440f384f50f3205a43564217951207ec24886e30bb216c4102830300ed05965488399151217640fd83a4818321cc23e8a8d03520d440ca40a786aa032c0278a890d4a1a8c54280a703fa1e4c5028a1305ae1f1c2488a890dc617642c0830300ee008c0b28a8c814f124454486e30546176410b8741073216042ca83b3143e2a445168a3110c2029c3f483d70181085e0128a89042e2a444568a1f0b8a0b6a1aac96d0fe22a32181c4911512176412f85d101660d1c02d806f04e9029e2488a89015617640cd87d905c2020c2648409029a029a060ca8900421e343c580c0842f2a2401287d4809f013c542416581560eec548893710820bb418d84090d7610ba041c2e1017a1022027c04f0d461a9427e86a11512013c06583ef14a6020c0fd80ab141227fc5ab85e3151a219410b83990b022a4449b884105a224bc18d8a8f05e6125435d86e308121f640d8863b02c9085e012804f07de2a240fd8b5714a6178c1e083551521020e35286a31512013c3d284fc809f06a409c813514a62a245058b5701961c3c3348a87010612f40658a8914a61a843348a8716ae282c2f1870f035202ac012804f1512020c0d4847d151d013e33585810b2a09d418188610db2130410b825f151e124402d804f02260b8440b466b9512178c10244bd951e03bc0c98377097a016c39281ef094118d605f84c6809f066c14b804f061908160fd8634810702ac10283b3010519a633485e314a606a454480ab0cd6032c54480ab040a0ecc041466b88b62a3a334cb570fe22a3222dc2d908b5199601286bc876b22b41da465b90962a32258ca91073224120a9c153069e1ac216fc32705820b7a15dc4b1057511962328a848b2f00942cb465995260eac300850e86ff2a3c1bf836e80830104026830c8bb71c542dfc741152515c654985b103f623ea140c017001e0a02208c4111b8e15c222dc4910bb50a2654985b110a906262df828908b606221bac28706e9195e54982ad16ae203a329c2a31525139e0b184f709cd193e06584868c9725e44bb89b30cb118b6244811084c7098c544452f873214ba315c5511b5e159a314c62904c90d8e2d8836286e32a242eb837089a3053c26844dd823603ee01f80fa877f2a441df84dd05aa1da22d2c7a90b49188e08c879e808b105c05e80451521) (ReplayFast.packedGroup 6 0x9e609e858104f100264a4800882470d7c27981230db511a630b854487e70fcc2b7846889c315ac12c84e08a8b116412c83d489c31fd4234c47904d213c410d441f841a155a202c4050f5a11a21eac7f507e60f54134854c87870fa413a424586ee078c20f86b319f609142ba84e1078608f2177c48110ea151429f82ee8cdf0c4c2024545862618d2177c45904b20bba196cce506590bbe3fa83f305de09a4337453983c20f042a242ef9d460bba134cea304d111266dd844888f33aac29c43d59d560f52234c47908d10c2e18584688abb215c2ae440588f2157211cc239080919d6442840488231044707435d851e13e2145c28b15090cb61ae832c8083010454741538046054a281c5350ce900160028a88897b227454241338a062a2a096c13302590d760f184bc83eb07d41ae4681951e0604077855507d20ce20f1c1e30485151e4b185468cff1e241ae4433952228b421945758472340a184c5730611057e06d815f065d1506388886d13750c262ba83088a7f0c4c28f45038f4e1c3c27c40bf8a7e131c26680bf0a12066a236c5d30a7e140a194ce210b0221d202cc2e10651014e366811300b2014c11243318a822a4a197c33108d9010602a8041065d118e16a84628cfb1d0445387c680bf0dac02f4675868a2052334c707138e27a441d415999ca190c37681590cd10cb65448675065a19dc1ce4679939e1bcc4df467587ce2a22121c377048519ce16786ca8a9b0c1410d42699d5609a2002ccfb0aa200142a644ff89fe144a060c0c9018119c61a48a8911922a3a13dc2cd04f519be278821a83c7074433f81e28adf3a0c33743f387e615ba337c3f31d2d157e7138e3a88d338942af441d9c4a38ea126c24d08d10f961f2841c8017002c20e4567849a10721eaced507a90c1676a83048a733b5c1ea42ef9dae0bba278ced70609061649381851251033656680cc8587206c16141538036054a14dc8f5053513962b38a90882f13c45494385870a2a42033c6a100cd04b60968416827304d409c434986922a2a1e7c4e515250dc61b88a88873b08e41e741898a720622083c6a5020d08e611c839c8cbb0a1c0aa808f0c95059e40189d102cd192e0fd85b110c518de16385b883c7078c449414d928a053231ac30b0ab9044607381108c3f1a84065878c8b5b2a7c1508935125d166603c83668b2f1cdc03f44a5872a01a4333410982121fba14cc38b06cd09462dc825082d70a640b543498e0e0e5a146c9650691098e010801f00322a1406484a482b334441318d0e827b008c01080fc827704ec09e828c827f04fc0ac828c8b03006400d80fc89d7178c275414587320aa40a24565926e1592183c963060d159e33d88a90d3501ae0ae806a865b0cb41f34557882238322a2ccb50c6914ee3c98a9289c322142704481911e120228cc6fb13aa26f2289c9cd071e26ea214c837085103566dc80d48a1f221419644f18baa143a06ac44901a913960fd87b081b3036454844c981962122262c59908ba24ba260ca890032155a1b1c363152512ce54381930bce19c2181c4ad0aaa0c0a254c35f0ff9126e2d88530885319f4254442186561b1a1f5c471110a34945448cfb1a060f9e19587c2841f195410743e19146060a17ec2fd15110f662aa85ea875b10c470c8e20874b0c34544439b8f5e1f2a1cbca8b0d421ed21c2c0950c3d09561b5825486bb0aa41ca841286b7008400f8019051e20040318a8486732a3c2aa859686071c1c4dc405f80c2017a17eca85024230646148d25150e11c464c81d719f50b0e1b5879702290af61cc83a505f90a8e04b82a2857716b454841df950e20040ef420d9b76083215cc39b072d0a9654385350d690a361ad8a8c81fb03f4547423b89ee08ea121c2390b42326a11dc16309c9084617685e109221f12102c0ab0885078665684c08213131424d40d58952371c6e740c189161b8a054c7a90f4e1a940e68731015203dc54640a98f261ea43d383030d4207f454485e10f12032c3f686a5039a2a3c54284910dc61cc44dc84ad150e1fa405740a38d421bc2046c0ab006901ae19d86370329015e17684fd00ae0d7c2aa83e90bc22a2c0358a93011a21cc192847d06420f84546827501520bf413f8a91126e028c24880550ace032c020823a811b124404640a38d5e1a8406a408d85da13f402b835f0aaa0992035c2ed09fa015c1af855507d201ac2488265063e221c542406b8bc22a2c40d855507d20bb4350808d10e611f403486f1034e02a42a288c30bd21a040ad87b500d5023654586a1103615541f487070a7614643da87a7011a22b415c806b152206940548562811b155417684fd00ae0d7c350826502122a32035c28f0f4e1a842f082ed09fa15541f488ad0bb60ae454886af034a17042b18211011a12cc1ec83391509019e06586d71509015e2f08a8b0e0e0304033806d00d6015c15e83fd051e07f43c9843880d7078403580c9150901ae0f0848d018201ac24280690146155417682a507d213c441781130852016c2fc81e90ea62a12060c1e10146121417685e108260ea42aa83ad089a0fa414f8a8b070a139c5468a85030e03020f0c28d150a0e140f088a30032178417684fd0aaa0fa433a84e715160b0c10284910232144c1f388ef0e5e1c741f581f9032611f415d865d06ba2a34259888d0e16)) (q (ReplayFast.packedGroup 6 0xa3409687d104ad020e037808315222a2c383844b088a114c2278a8f00f604dc06dc7f3038207bc2dc407b9516007c1a480c10b5e2a3443487070d461a94197851308ea175c23b80b300b62a1c18681190a7101be0418a911516007c1a48a8d10d21c1c2bf85910b2622e42c48a8f0dea01ec5458a8d003e0d242c98a910106162454786f5019601ba03dc13705ea12441b5807a81872a2c43482a701ed02ce131820a81072a440598a910b5e020c1cc84988167084454740839516007c1a48a8d152216bc43487070b2622e4547847501062a2c00f8a8d0b26175c5488a8f08ea0d24065806e810704dc17a849106d60e6403dc5ed00aa043203accfb024219c46568d2503ae07cc0fd84c080df02ac2ba406b850e055404a87c90c95017e1d085d70b56080c2038a8e803f2a2c3838075015617640378a8d151604dc3528a8f01de1244059807b00ae013c382805f003e17740fe878f0fa22a1c3f9815d10820b4416c806b038e0bcc097852708121aec093819280bf2a2c0378137151e01d433886a30d4a015c38289ef0922032c1a480ab0bb2161c54380db05b22a442fb853500be176c455815d076a0aac36c81390a4e01843ae81570c6607ac0de405f80ea2a3c0378587150e0b640778a8d026e01ec02b85f713de124405980cb069202ac2ec806b0a4e1f1c1d9857d04ea029c125814302da020c02f406b950e2a2c3388a8d00ea01bc09b86a30d4a14d454780db152224dc16c85f700ae1c1402789ef0bb20a4c13f81a9032e052c26983ef00d606f40b688410eba05f40ce407b8e9a1a0200fc5d900de2a4406183990b5e0af40f381fd0942161c1478a870a6a01ec00f8151037e0d842f34127884e10ba06dc075018602ac2ec806f05b203bc248845b0bee179c0a18145016704dc1cb80cb0dc501ee0598a9080eb2a2c383807b1522228c546893700de2a2c093800910d2059c06d813707de1c143c787850272128413383ed00e905ce312850a824f015c547407b80f6030c2ec82bd0406165c54740b3852e07f42d781370942032c14787c90af212c401d8636814b2d344258a3f016501ee0378a8d15162a1c3778801094207f43c9878f0f220cec2ec807b15162a1c377806f100212843c981fd0fe501ee54889371146049c49788db038e21041f7813680df2a34545867106d6206c5998549151e0944548806f151a09445488937151e1524545867110360dac4418061014a0ccc0b3825b02e614d40da406f81de1764055849103de220c2dc806100aa14ac12a893300f6157c2ed83ab04ea06a4039806f13de110c44d825b0eb6187c1f78535033621040de82e1038e1dbc3bb834a836b029454781ef0bb2094454888a3151a2a2c0e382d510820be42dc852b036a01bc0d487e507de13943448194836b0be42dc827506ca14f41f14173914624dc40e88131666037c47188db053627ac0ec892f02e61d6a052ca8f03de124405585d904a22a444518a8d126e0dac24185491516206c190860101920eac2f28697005e029408e833302ce0a0432c83e30b4606d416a80df038d14f629e85c5121d0bc66e3842884a32a3c0f7825084b72a2c5438801166621a44ea85dd0e0a25bc178825a84a31cdc1284473926e228c4258a3f04d611cc19d80b383b2236405944838bf6156c241454980ae2a3a23bc54908ed0c5e2eb8a8b10360dac54687bb092202ac0f7888305da0fa413a80550c82141454888a3147e0c5a2a4c65f0b71017e02f819a808b1f5c02244bf8bae102c10180cb08160fe409b44698ab211a21c7c6350a3e116412c856b0fea11e4134838e881b17dc24880ab06d609542958883081a01ec2e3438f89e2086a157c671195a04846148d25006e0abc32e81f286e30dac05581ef06e10a9e54584bf0dc1095e54588010e0e161c12b88490d4615241c782a70cf21d242e641ef9516016c06381ee8aeb0bb424886e30a0915be2f084e70c2912d62f087590a0d0b9620f8dae808b17841728409008a084a151c2970545101e0618406822312d410940a58a7a0294088451589ee1452270c22109c113f61af804303250f5674782f707a9111e2aa85070dc612542238a8c892f1fdc24b44e18c7e13f40b188d2805f02ac017428b812e0a2a1b8c3710325110e2ee870511350e761ce87c284f321a4307406d80da110a107c9d5041e09e220ece8f05ee10721cec121073909e613c8a90883b390431a851f0839112672084490fee18d422c856b08f2086c27882690fea096428f88751b8e21da194ce191c063904214864906160ca420ec45909c10ca670c8e031522185c20e83291101157e1c988888a9b1784283425390d20cf412945398de627543078539137905fe1af817e8a172a4431c850b146e060a1d6c42b038d0e3654386550eca0e341d64545900a087a0b2c53502aa05943174539895a141a24bc66f10ea125a283c6f5015d125e29f8544875b0eb454343e1950e04b424b88010fa21cfc3fd43df848632b41ef83e0897f1a8c35281cc87c315d433b8870875b195425f4279926e0f82059c9370cf6235202fc0b300be1b5a107c20f150d056628f83ad0abd051e05f833680ff0ba403f413f8bce051a09ece0302b1042609e813f04f20422217c1430335056630b841d02b216f2005c20900150f9e29c842e843f143c1f38507043d) (q (ReplayFast.packedGroup 6 0x266542822302aa14dc09382870a6a02ac24480c902720dac40d86d704c218b40cd834f044a025c07380e301322a1454683bb0bfe056204cc5e70386026431740a580e22a140aa8287024e0d3c112808f1211022e47e841280e30154547402f950a2a4c04985c501922a44228808b051e11fc350802f04c20dac38384a0805f2a145498a9108a20a3c23f86a1050a032424484a50bf217fc3ed845d0a6a17440a880a5005e01c2052ca91150a0a3c142845d0ba20544549845108fe1a840648489094a17e42ff8535005e2a1454984510942035c052408b95262a1454885c501261f6c0648489094a02ac54885c5150a117406487c90ba205441b085f90bfe0e543228535091203ec04585e7014a0b2c05f80710be214341b586e481f717145428a9108ba03243e485d102a217e42ff83950a6a1a4434f8415023a0632017c36b005e0632075c34d06f6054a049c5c5019228bc4128a2d15220a1c22e83950b3e024c07580fa82b314d40a881590b8a051c26641598a6a0fec1a082d50b19055e3178155050e188c05f83370d0904be120849f0bc6138204ec221013a04bc0b184ea82972a240fd85d90fa5051654485d903f61f4a067c199019e19820a1c27b152504e61908a8e825f0f14484412d83fa07ec120412b82aa089204eca850236046404e85b71211049e547848505c214d40aa83210a4215541b74115951e0bb424283e90c5215ba078c439044a17140fe849e81d71d8c05e812a81d3151c54640df817a0e1206ec9d51519036e3398a90802b3394544832b0029017e287805e81672a3c1c5850103350296543853502a206f404c82ca813701ec54240838ce22a12026c28701020d72024c049009a15e203ec1d1195a11c42a2407b851e0a1c1628a8680eb2a3c24881d30dae066a037ca91058e0aea035c4c501e1017e11e83c880870c9c2dd4037811e046407a401f950a226434f852d0d15007609087e718520cb401b86711959005664d839c801316c400a400782b20fda002ca89151a2a2c00f87070692001400385d901562a3c2488009151e001c2ec82ed0b9d002600487f10e0a226c09b85db03de0e4c20640099516007c1a48007151e124407780ab0bb200145468707042206043e384bf053e0dc42ed86e308ea00244348a8b0e0e04dc35285d90a72161c21687dd0fa1002602282970336044c216805b038e0a0c1e1400795162a34002801f06921c1c451801d151e01ac44d84b901961a8c352849502be1b8c2eb805f00de2a2c00f8005151a01ac33883491832001c6928cad18520f9c48581e1003a24dc45184b91292059c4a281730cea225c3158009151e226c35186a502be371c0218e031cfe10c4090807515162a34451889b0c3e0dac35285870fa221040e388fd0e3901d664d80370852107417281d719f501be28384ad10760d1446d83ac80d7010c169405f914624dc4348707150e077c4ea8539041e0e340d58b1b0c15010e00288a315162a3400f893702ce19a402f801f1516001419985d7151a030c5438a8f08ea1c1c3c9826714620074451893702ce0d2433480c9091603040a08043151619c41a480c10916032419987070f26099c51888a3151a24dc0b388690cd21a8c352891d039a01bc1eb84c30606063c0d9819111ea02bc06e861f105e210443c836b053a13cc30c84db04fa05840c1404390b204dc4a282a106d6037c0e2878d038e1394283835f05aa01bc2a7856100860edc0d286990dc9017e44d84b90d461a944a2806e803b2a2c546801f000a228c3838a8f003a164c3f887051136036c09b401d951e2a3400288a3069211d40358009151e11d42eb85af0692017c060844f00ea0e84545801f0692030424580c90b5e2a344348707018614e4158807b003901d60598a8680d7226c25c80cb092a1b8c035406f95161c1c3c981cd04ce0b34261406b8bae0e641548204803b19ac3c64009800a228c5458a8d003e24dc0b388690e0e19a40f880e9112227344258a3f051a259c54784ad13e20fbc23985d711ba216409b83e101922514052881301be1d3c54f85f3038e1ca421a81c5012e0a2c34f8285123e047c183809b089e174c14b82e306fd0016548800507321f1c54740059c0a2a445458671003e0d2461481e102422a3443487070cd232b4692806f0106390460c890b000e2a3c002806b0fe209e42fa800902621c1464d8e7f13a2371c09b826b19f609141b58813126a21ec1ef862b00fa181c6d78ddd01d61f7c06a86490aba21d422c853f04b2175c00e83f300ea0c22035ca8b0ce232b4546801f069230a40f08e0500de020c60c890b000e2a3c0028e4115220f9c09088690e0e19a46928e8f0bae0bdc0938e7f003a045464d8239055e225c237812d0ce2007c1a48a8d010630640038cad18520784702806f12162a3c0028a91024e0074065806a825b04dc135836b1026207449e807500fa371c21482e5071d04560378a8b15221c1c400812d151619c4656801f069230a40f08a8d010630644858801151e11d4702806f000e00145488127003a0a5c383812f01960d241b580ab022904be25081fd0fe504b642287f2824f2a2c546801f10d21c1c0748891051a259c25683ef062e04da002ca8b069230a41f383c10e0e349454381df05fa0c7400283eb1d1e11d444b846f05ee1dd40e784491cfe) (ReplayFast.packedGroup 6 0x2a1438e88fd004a0244065809f0586097c04786a508720dcc04d83bd140a0b5c4208564809f1e940438a8715162a3c45686ef151a24dc04685d7150a024402780cb088d0246456889a811b2a2c350821507f9022e54782ed115a2a3454587a509221db449b8087150e1bbc0fd85d701de022c027821506720fe4243408b80ae2a3a043ca850eae2a3c16c8275004a0dca002c0051509021650883fe80e30b5c549404b800a14ea021c11b07e100d63908a92803f007c545402f869e0a1c2688062803f0bfc017804300e200d43328a85050e2a2421f8145012217140498127010a0d3c00f808f0255007e017804300e200d43328a89150a05140488093024e171404c8155050e007c2fc85ff087e14d429881fd0095021601f811b08c9012e2e28a85050e03243b481bf02ae0b5427d857b008e245c49284b6806b007c5448071088a10fc0a28a850192022c0568035050e2454048803b01a617140498623121100d601a81450f26010c04588f3101d00d600f8a8900e2111421f804b150a032409c828703f2052401a8037151e0f642aa807f0c3500d65448a8502aa189c1438145008600bc045825d010a28b432d8035151902160aa8a8904ba2a1431382870a6a0514017808b06820cfc16a85c5151a00d61be87cf11be03c200fca8900e217e422285ff0a6a012c017808b015a2a140cc803501620214143815503f2245409385e7151a007c08d811d02320a5c05281fd0139007e0218a85151a24dc03880b10bf217fc21f80c9005e18f4231801e810b00d4038851d032e06645448445087e012c0a28043150a0324017808b015a1cb42f08515010a01c428e8a89006a010c51887930bc214540a2880f150a2a3405885f9088a17fc21f853500960324017808b014e237c043853504420a5c10982df016a179c265890f035a06bc20140878d3e025c0438584810b14441c981a7010a02340cd40b1806a01c428e81971512012c54281f90bce2a3c03f81110e7500d65448145008600d45168090806b010c542804b151200bc038866503f2179c546893702aa0a1c06b85f9088a17fc21f85350192022c056812701621a9443589310d56033c01a81fd014a044c030861d039100d60aa8a85019200bc04580ad0b06133c1b5862f006a1a5c3998146816300bc02180711512049c542804b03f2179c546800102aa035c2fc84450bfe14d40a280c9011602b416b83fd099e131c05880bd026a25d41d785530ef502f6309819506d605e401a86970e66038a052c11b023e0a5c29887f90632171404b850905921ff2038ca890096010c017808b02722a1405e85e5151a01c435086ab10b101c60a28043005e1af45428091012617142448155050e03240388ae7044a039c05283a480e3010c01781450d7a2a140488093024e17142448287019214c40768071074902f605e8a8e819f04a40928294817b14d409c848d0096010c54280c909161f1c38d85550a52118422b8a8d032e061c06081f900fe084c18a812280970514021804b14620244544404b950a04e406481450876112c54481550a6a0a1c22080bd024e119c1d480910b8a18bc06781f706f603ac01d80370096070a075ca85019211540f4803b08c9033e25e8531052e00fc07940bd828a010c516809080872a1409c8a9108ba010c30083a10bc9010e54883950085021e1a184a7010d029e54280c9011602b408d86e708fe1a8401a836b0e0e1282021c489150a03241438a9108ba025426e8189151200bc09c86670bfe02f401b80f50086029a05eca89150a0a1c548809503c9029e5428287024e08a4075819a80871e4c517812f151d00be542802f008622b450980a6808700bc549860103fa145a017c0cf150a022c0bd89230bb604e445688c311722a442f4845d0bca1804243847f06d62a2401780430bc202f2067ca93028902fe0db87cd06b1022e0458a88811b1e4c54280c9091202342c181cc811b0dac40d808c8117052c0458090817b0324143845d012a13742448395015620fc1bd803b116d029e548845115250246542853700861d5c19c4043950a0a1c5498139012202fc45680bd014e025c04a80cf07520b5402140cf8b1a2a3205ec3a9002e004429b80ab0912032424f85e30a220bac2dd89190f12238416a80bd0796137c151831a817f0244542828701922a4422e809509ba02ac24485e105d619fa053c001150a0a1c06481390f261e9c3d4810b05ae0fbc2f480a7050e032422e84dd05521c7415f819a814f1b04542828709121fe445683a9151a049c16e893706760c4421986110362236c207409187522a1414380ab09120324549813915ce02440fe83a9002e004429b8a93115a127c2f1851105d616ec20988e105aa0f2c3e78a8c81232a4422e8189012a024426e85e1014e22e40dd40a78156122409682eb03ea1cd40b180b908321054082854a8117122454280c902962a4c09c85c5151202ac0498535005e22b45188287024e14dc0aa822301162a140a58a931512024c0178a3102aa049c14385c500e20d3c112808f1211022e0678769014e00041d48a8d016224dc04581fd15ce089404b808f017e0434186829d0236038a045c155050e1f6c0558531068e172408d8097022e0efc11b808b0469029e0aa828706f614c41a380a7023608cc08b40e382b20a5a05fc5a502b5)))) (q (q (ReplayFast.packedGroup 6 0x2a24547846b03ca02f43e3863113e2099c04d894500d500d62df8a8d150a2a4454580cf006a0e54548403590d2036c35186a5006a124c24e85c31512062c3ed80850e0e099c334846b151e27c42d6821080670fbc00d4023847e042a00fc1fb0935006e0118a89150a013c547801b051e046c48f848f06d62a141a985230181006e0118a89003e2a145478a8d00362a1c0aa804b150e01145448a85009e2a3c0608707007e04743138a91013e1254176806904ca00cc256851b0f9a020c0db404b80e207f402587e90336178437a4071951e013c00f8a89004601c43838af90ada2a1406485e100d2172c27380748107014415b407180462a2400f804f0b961c1c54280c9151e0bb42f08069090e08ec049401b951a0114544805f003e013c37d801b00e213e440387ff0106027c2e5808103ee0c8c04586690541020e0418a89151a011402f8519095a007c0278a8f096a2a42041ca8900362a34022805f0a3212b408a8a85009e020c548845d012a0264323407180362a34022805f0a3212b408a80231512007c542804f151e01c40418a9108ba02542e080990455020e547809f092a0bb4034826480e32a143fc808f0a99006e546804500be146425680f700c6275437d8105022a008c544801f150a013c54781fd010601c432880a50b822b645488683013e125405d8a8f00360bb403040bb8bc2141a052ca850a6219b4060404590d22a32011ca8900be007c5428a8f00460a3c08d84f901de020c3988287150e03744de84ad0bd5008e00f84f5151e008c544805f009e12142f080590e0e029454688690cd202ec19e863f137a05a41a289d1008a14ec2e58267026e034440e814d028501162f084f50c7e17145428059151a03cc06685c10ffa027c16a87cf06fa236c123804481772a3427a805f10d21c1c54485e1067a18ec4de40a58bc213d41298a8c80c32a3454781070ca2018414c845e80bf2a3c00f80571511007e027805f003e2a1c01c405f81e22a32027ca8901b62a1c0278a8f00bd028e02b80bb1519017e01c8056809f036c54386fb0246013c06d8a87023e03a425582f71d1e39fc0528e05152204546728c9903ba076c2d086b308e232b41f28e4107a6017c124862b05e20c4c54684690c6a21a470c845901460f5412c851f05fa0b92091c3db1519013e06d8a87022a339464c811f08e2013a052c0a51519047e5468a8f01b62a1c54481cb0956177206dca8d01b62a1443480a50cd22a4408f8a8f017a2a2208fc185125224f45448707019e16a404a8707151e07941338137103a050c10840db81b62a440528a8c81b72a2408f80db073e015c547411f819e2a1206dca8d014a2a3c54882111511033654882f501b5026622680cd0991022e0458099093d047629d85ca82371bec1438a868233012c0028656804b125c01282ee805f00bc54241178b62138c54940e981d22a4a08ac2db1525044e00282ac82230504542404b80962a1202fcce500bd043635983c70b29042e3fa80f58ad603d4134821b060a0094278403980722a4a082c33515250406012838e81f7009419440f5804a11e2079c547152503c62c98a9280b3016454940ef82662a4a076c025066103ae33e8a9281cf00941e740e3804a105a06fc02506c502a60548a9281af009418740d389aa2a4a051c0a31525033e2288a92818b009414440bf804a15c205dc0bb152502f62ef8a92816f009417f40b5804a23ea058c02506c902be01282d2815b00941ab40a7804a20a2052c77d1525027e3088a92813b009428b409b87ea2a4a04cca45152502464bb8a928117288c549408594562a4a041c7a9152502064568a9280f7258c5494077804a0ac2031c979152501361bb855104de090c0ed808319c900e605d8a8c806f14d401f80bf054a0b9c2f3402f8d9a2302012ca8b000a0094542802f152202542d88063151a00dc0d3820100120e9c54386fb07b6106c5078a110d4a0bd402682fb01221b4c391819b018a191a01bc03703f62a2201bca8d00c600140128a85005e2a4404a85b104da2a1c18e86fb07b614640808a0f142225dc4bc84ad07de0bd402682270f561b4c03b8a851522025420185b10326102c01c80370736066c1af84bb01221a4c2c580b709d901de5488a8507620b1c1c2406390d22a32017c09900c613d4545802f0d46009435281cd0e0e2a3c171807704262a2203bc4ad08d62a32031c005010a0094545802f0152032c2d8809b151e2a240fd8491150a1b8c0cd80630e660dac03d402f951e021400285b1150a2a343be808b01020edc1608a8903f6175c060802f00ed022e0428a8d0efa124443480991516001402d8a89004a2a1406485b1042e175c060830d023202bc1af84ad0c762082040ca8d0efa02640428005150a2a24060808b09fa00be0108a8b0b622a240fd85d70fd20204017409b800a16c4542821715110266546802512da1fc4545409780620e22049c36b00e902165458a8d0d4222b40128937113621a442c8187151e12542cd85930e0e021418182ed15121db408a409181be0f72043c5b106aa021a012c0251511021e5438197011900be0fd802f00ee021c543408d950a2a1c143816481170ee40fc404f916632b469283d3043d009601281fb009e14bc548408795160d6c212404f809e1e945458a8f151a022c2eb800503f6) (ReplayFast.packedGroup 6 0x34547400b801600140ff8386801b006454580010022003419c4019951600042b185691509002e4808a8f01ae16c4548800b11e22a22005ca9100062a141438a8d150e2a2c0008a890886015a001ca8b016e000600080070066006c0408a890d422a1405484a30bc60064492800b00062a3c06083030a0d006600080330226006c60c8081009a2a241958ce519f609343508c29150a04840f1860d047a092400c801d015200ac04a8e030946002c17b80cb1d1e390473f8a8f1b8e18ac00f842902d61244010800111de034c5464021995a1b8c70c890b08d20c2c440845902760f54692813d04b1007e09081e31a4a008a00eca87151a001c00e4019800e000400d80a90b4d000e0038003150e00745464003805a2a1404782870052007c0aa802704e616c43668019004209dc00183ab01c61b0c0314003800600a2016c005005100ae000803301021cb40164029950a00a40fe802b011e00b60008a850066020441a8015151100ae0008033022500a60198a8500022a2408987e8803f007c5464027844a2ba4117401f8e0e27340008a89004e2a141438005150a2a240108019003d009e03d872b020a150412780eb151d00560aa828709b21722005c0070015003e350801a80172a2c0788a8c800f000c0578a8880072a3c17685d5151a01d400189d51516001c41d831d095a1cf405c809700e5001e546800313aa01d40028ce502d632b41048001126e21a46d785d5151e0bb42d88e4105ee2a2c692849100de20ec18e80831b8e04342568e8f0f761acc6148897000e2a3c03a8a8d00062754545883b095a0c743dd8a850baa05ac19e84f5000a16c44348001126e020c14b873d09220bb414381550016003c01d80c700b6198c015805306ce05bc1af8079070601240ba863d0386150c10383808017175403a8a8d0006275441d833d09ea00144348001126e2a3c256831d0f7601bc24882ed150a002c03080b309ae21040ca8901035203b2003cc9900fa192400380190c8602842828e0301aa0054022804f0aad001e54689d510d22a2c6e38daf185234940028ce5193201f43248cad04121acc44b87df063a3a3c41d84ad021a000407e80610902144c2028e7f009e11642b980f50822001a00aca8d09fe0002005c155050e17542d8808f06aa0284112827500d9000e54680050b622a14543828702aa000c1a2863b09ea005400285b1151a000c31d8345150e05545428287000224dc4348a8f05da1244041800b006200ec0168029036e014c1af80510565002e5468003139a00142d883450f5e2a1431d84f50baa01d45438a8b052e01bc418816b151e0bb403980350e7a217c701846b001607f40ff80a70c9e160c0cf863d1016068c07085610c12180a005cdaf000a33940b58cad0016349410e820919362a2c12186b3112e10dc2d88a8d10d2000449b80831852201400189cd068a1ebc542863b09ea0a5c5478491150e05541438e41013a031403285db06be07cc44d8055007e087c065806b0e0a0f3406a810f01c23a3c106855701ca07b402240158d6a007c544400380ea2a3443485d5151e0bb400182b5127e12b439e87bb012e01ca001c005150e0554542828700ea0004546893710d2175454782ed0b62124441d84ad0e7a0cf427a8083004e00145468869000224dc543815500e217540b58075151e0bb441d833d095e12b409887bb1d1e1cf46728cad041234940868dc709222a1414385b10006176c451805d0d9e01a402a82910bdd000e54284f5052e30a4692800519ca05ac656820915161acc44b84af00022a345478491150e150c14385d50b62226c0658c190c7a005401784af1cfe36bc5478005150a0bdc1cc858f045a000c021840101f500be03b80bf03fe05bc0b881770c0a180c08180e5005e019c3d9820a805f11ec1c0402781c602741d881ff014e20ac205802700b617bc017859880e701cc0b580ed033e07ec0d0817102dd020e0008525087901d63838a8a80e32a145438287000210ac0dc406f80021a8c457889a80d7032c3424069950a00fc0bf842280c717f4088846c809f32b417e404b950e0a1c04380df076212ca022ce7f05ee0402012c99b132a03e2011ca8919f61082000c00115190076434803301ed00060008a87193207740278ce503b6159c542804b1cfe381423886f304f2371c0318e4100d23064359806b03fa07ec2ce83fd008a349467c82490c56007421488370046042401286491b5d01ae54880d700d3000454389d510d20e8c0198a8a80c7000454389d510d20e8c0318a91015a2a22031c0331515008e02582f71d1e39fc0118dae809f2a3400280c31525012e0748a910b6a012c1cc8a9080972a240fd80b480032a440008a85000a16d43ed8a88804b38145488e8f05ee0092022ca850b961f9a01ac14f00121882011ce051522107c106853f0cde09640114001806a2a145488095050e01140aa800108ba01bc15d82cf15120dec358834f01921372019c09100c600ca000c03500962a44545804501b6032c35286a30926013c54580db01962a145488095050e1b0435186a50926012c2e08155008a00d40008a8906f61ac41a7850301b1013e1f781d503520da4544836d03260b1c3df404b81e62a32022ca8d006a2a445458a850076025400d81a510d21a8c24980cb019e0a1c1d187070cd2)) (q (ReplayFast.packedGroup 4 0x11f435286a3151a0dec003890d0b8a007c168800a801300042aa80110a6a003c00680050042058c27b82e909de178c00483510f5d0046543801b00022a3c02b8a88801f00340008a8f0232015c544400d951200340008017151d00365478a8500022a1c16c849115221cdc0aa82870b820254544801506f6015c007823102a6004c0cb825f006e066c04680110019008e542808f0fd200540fe811680432a141bd8375011204fc0c9400f950a064c15c864c8007000c007401f8006009200ec00300bd006e00180388033000c01940178006028a008c00300b1003600184e88017000c127400980060de2003c0030ca5001604080039516000c54880e71511000e004800300022a145468a8f05b200140a78271012a24dc14380070016080445e807f01fe0f4420180470601002e06b800980122a340008a8f150a228c0018a890eae15a4055849100160ce2001ca8901ce2a340048a91151e2a1c00389dd126e212c1c888a300062a140008569092202ac2aa82ed00160ce40d4803d0aed002e0fd80070022005c1d880b10c8216ca001ca8901ce000c00488bb151a1a8c44d8a9080132a2c5448a8d00021a042fa8007800e0014542800b150e00240258a8880172a2c546800b1522000c2d88001151223c4547844300ad002e54280950016) (q (ReplayFast.packedGroup 1 0x1400c80110002003c00182d90012007406589ef0aaa1c1c01185350a661244020819b112a12a2002ca85001e00440008757001a001410c8325063e) (ReplayFast.packedGroup 0 0x15162a3c0008a8900ae2a345428a8f1512))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080040000040800010000000000000a4008010000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080040000040800010000000000000a4008010000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080040000040800010000000000000a4008010000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 76, 87, 98, 101, 103, 156, 175, 182, 206, 219, 235, 250] 0x4000800080040000040800010000000000000a4008010000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j12.mp hpred)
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
