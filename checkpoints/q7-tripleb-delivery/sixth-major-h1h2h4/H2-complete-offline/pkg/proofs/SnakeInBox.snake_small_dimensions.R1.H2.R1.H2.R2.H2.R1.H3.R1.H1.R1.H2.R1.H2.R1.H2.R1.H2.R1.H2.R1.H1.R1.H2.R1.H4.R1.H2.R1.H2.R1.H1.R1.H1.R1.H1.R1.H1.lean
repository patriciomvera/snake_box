import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21642a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xd219c32849) (leaf 0x110619268))) (.fork (.fork (leaf 0x107145) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619431843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x5d03a)) (.fork (leaf 0x10d18f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1da3a472865)) (.fork (leaf 0xf61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x10e1dd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb355f2bc)) (leaf 0x14227c4e899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ca1d432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba16c0e81b)) (.fork (leaf 0x115195) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd2d9e33a)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf617c2d81b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107131) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021fc3d877) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21e434865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0xea19431845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x13a2644a893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2744688b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ce39471863)) (.fork (leaf 0x108a0f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbc5712e0)) (leaf 0x1c62cc51883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ce1a433827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x13e2744d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3945686d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x141852))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12581a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e634c59873)) (.fork (leaf 0x104a07) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21e434867) (leaf 0x13583a))) (.fork (.fork (leaf 0x101147) (leaf 0x14227c4e89b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x16224446889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc758730c)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x112a23)) (.fork (leaf 0x13623445883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11b806)) (leaf 0x1822844f891)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0dc17827)) (.fork (leaf 0x13225c4a889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239464869)) (.fork (leaf 0x108175) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103153) (leaf 0xd65a5348)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d84d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x20220438861) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3182b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c728e3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ca1d434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10813d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcf597242)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10d1cb)) (.fork (leaf 0x1021842e859) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x85)) (.fork (leaf 0x10e18d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d2394718a5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc05792f0)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23646b899)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x1762744d81b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1181ef)) (.fork (leaf 0x1021e43a869) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb2362)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21a433829) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7506a)) (.fork (leaf 0x12223c46889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f88e)) (leaf 0x1622b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15226444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b435865) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5563234)) (leaf 0x14227c4e821)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xea1942a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd4da2246)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043f861) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xea1b434865) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c63867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcd593242)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10aa13) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c434831) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d80a)) (leaf 0x1ca2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce19c31847) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62744d893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10d1ef)) (.fork (leaf 0x1021e43b875) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdbdb035e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b61742d81b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21a432829) (leaf 0x11462126a))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11620c05803)) (.fork (leaf 0x16625449883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c63847)) (.fork (leaf 0xc217c2781f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1962ac45883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1422744c821)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1a433847) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644a889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd85a9248)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c632c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0x129822))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2582b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2684b01e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1b432845) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1541a815)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc32835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd159b244)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4f01e)) (.fork (leaf 0x13e23c4580f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e88c)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21e42c855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422744d895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1c61ac32863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x72064)) (.fork (leaf 0x11318f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc31853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc4d82302)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca334648c5)) (.fork (leaf 0xc21742a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15224444809) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4561234)) (leaf 0x1822844f89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2644b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1161bf)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1be2844f81f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e635c69853)) (.fork (leaf 0x1ca19431845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x121812)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x12c828))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c436851) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbd5732e4)) (leaf 0x15a2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee19c31827) (leaf 0x133836))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda19426845)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3345686d)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdb5af24a)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d21a433829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x107147) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635469893)) (.fork (leaf 0xe619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xe618c29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc8589310)) (leaf 0x1da2b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10815d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15623c45883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x116a2b)) (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x14227c48821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd219c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22644b889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215429845) (leaf 0x124898)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19631c61883)) (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x20220430841) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61b43582b) (leaf 0x118629450))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1ca1a432845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x122894)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a23346584d)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x87)) (.fork (leaf 0x11218d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39471865)) (.fork (leaf 0xf61d439833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc157b2f4)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1b627c4d893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x104159) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21a433849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2102202402803004)) (.fork (leaf 0x16224447889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61ec39863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc6d8623e)) (leaf 0x1da2c4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ba1742a84d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfa1b435865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6565234)) (leaf 0x1c22844f899)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x15a29416825)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e23a472869)) (.fork (leaf 0x1ea1d432835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xd5da4246)) (leaf 0x10d1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043e861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x107169) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1a432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744c895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d439855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214427811) (leaf 0xce595242)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f851) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e478881)) (.fork (leaf 0x15a2744680d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xbf57723a)) (leaf 0x16a2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce1dc33847) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x114a27)) (.fork (leaf 0x1021e43b859) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b1360)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2981b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f42e83d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21a432849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xd219431825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x14620c11803)) (.fork (leaf 0x1a625c49883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a232463889)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x110a1f)) (.fork (leaf 0x15a2444688b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce394718c3)) (.fork (leaf 0xda1942682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x16629451883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c23827) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd95ab248)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1378be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb255d2b8)) (leaf 0x2f85009f1342584701e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ca1b432845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x10f195) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc2a835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c336)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xce19431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5702e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f23c)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d81b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642a819) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x110619430))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0xd619431823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x6a054)) (.fork (leaf 0x11018f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc4581300)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11a804)) (leaf 0x14227c4e891)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca19422825) (leaf 0x105603262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e2644b893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d42a835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x123816)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1141bf)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x128820))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21a432849) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2844f81f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c69893)) (.fork (leaf 0xca18c22825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1be17c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744688b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c436869) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbcd722e2)) (leaf 0x388590aa14c29051822)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xee19c31847) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x17627c4e89b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12589a)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10817b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x104147) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x640a813024043084)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61ec39833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc7d8830e)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19623445883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1da1b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb7d68236)) (leaf 0x1c22844f891)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1b235c69897)) (.fork (leaf 0xee1a433863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x108153) (leaf 0x124818)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19631461883)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x20220438841) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61b43584b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219422825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x122814)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x10f1cb)) (.fork (leaf 0x1021842c851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7)) (.fork (leaf 0x10f18d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394718c5)) (.fork (leaf 0xf61d439853) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43a859) (leaf 0x142854))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10117b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d21c434867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ba2744681d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae354698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x79072)) (.fork (leaf 0x14224447889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea39452865)) (.fork (leaf 0xf61cc31853) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc658523e)) (leaf 0x1622b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca35462845)) (.fork (leaf 0xba1542681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19226444809) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b43584d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb5d64234)) (leaf 0x1822844f899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ea1d432855) (leaf 0x140850))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd55a3246)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 10 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b616c2981b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x2022043e879) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x104169) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1a432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21d439865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcdd94242)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842f859) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11d88a)) (leaf 0x1ca2d4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce19c31827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762744d88b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1101ef)) (.fork (leaf 0x1021e43b869) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b124a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf617c2d853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021f43a83d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21c434865) (leaf 0x114621440))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x14227c4d897) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd219431845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12620c09803)) (.fork (leaf 0x16625c49883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc29833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19231c62889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb9d6c236)) (leaf 0x14227448821)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ce1dc34867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742d84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x3785009f1342584701e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b23544a855)) (.fork (leaf 0xda19422825) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e195) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd1d9c244)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xe619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5602c)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61d439863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544c859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf61cc35863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b21642a819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619431843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x73066)) (.fork (leaf 0x11518f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da39462865)) (.fork (leaf 0x1e61dc39863) (leaf 0x13c848))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11f80e)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19224444809) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4d62234)) (leaf 0x1c22844f89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1422741081d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1171bf)) (.fork (leaf 0xf616c2981b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x10915f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc778bf)) (.fork (leaf 0x15a2744888d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639471863)) (.fork (leaf 0x1021c434851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbdd742e6)) (leaf 0x16a2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1942a845)) (.fork (leaf 0x1762744d893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x108177) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdbdb024a)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21a432849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x109147) (leaf 0x1da394568a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635469853)) (.fork (leaf 0xe61ac31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120810)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0xc217c2d84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1b43582d) (leaf 0x139842))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x1c22844f821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1a433863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1422644a889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd7da8248)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61ac3182b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235462855)) (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a2540e815)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd0d9a244)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x4e01c)) (.fork (leaf 0x13e2444788b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e80c)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d88b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x108159) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e638c59873)) (.fork (leaf 0x10317b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21a433829) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae35469893)) (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x610a212422843084)) (.fork (leaf 0x14224446889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc758723e)) (leaf 0x17a2b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xfa1742a81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11e23445883) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6d66234)) (leaf 0x14227c4c821)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1941a825)) (.fork (leaf 0x110197) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23a472869)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101153) (leaf 0xd5da4346)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043c861) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61b435863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1a432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xced96242)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1021842f821) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d2394718c5)) (.fork (leaf 0xee1d439863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbfd782ee)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1161ef)) (.fork (leaf 0x1021e43b839) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69853)) (.fork (leaf 0x1ca1a432863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19a2444688b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce394718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbbd702de)) (leaf 0x16629c51883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ce1a433847) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e2744d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd9dac248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb2d5e2ba)) (leaf 0x3785f0a013e2684b08e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca1b432825) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x111195) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d439835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd259d338)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346288d)) (.fork (leaf 0xe61ac32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x5b036)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61d439833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f2fc)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21a433865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc718d3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b736c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29211cc239064b2164543416b82d6060a191c19504050c6e53b880906350b361668a8286431dd454240a1814229fa18fc5a115150c760d284050bf50c6e53b892f0dde1c3a18bca7d032a077218ac19509e10c3e53f818904e90c0e42a88d885f7238459188de85f307f453e42f78fba1ecc41842f38e2629da178c48b05df176c2ce42eb9286252454b42e98bba29fa16ec8e705b90b7e1e283c702f90b3616688cb05bb23ac0c142db8e2e29da16cca7f0bb6027c13542d794fe2a2c2ce803904d50b56095812d03010b4e42389bb13250b46445888f02fd0b3654188c702d2232a165c08701ed0b261e183c102f90b1e22e8463058b222448b42b387360e840c042b19e4e3cda0f1c1e31ac50abe0f18d60854b078c6af429f83c6357214ec1e31ab506ae0d58c70853706ac6374299835631b214bc1ab18d50a560d58c68835f06bc6314293835e3182148c1af18bd0a3e0d78c5c851b06bc62d41b983723112142c1b9188509b60dc8c4084cb06e461f4263837230f212ec00b1869096e0ed8bdc84a3076c5ed424f83b62f62126c1db17ad09260e28bba8397072c5d5424783962ea20e8c1d11739077e0e88b9a83632e340ef81b116fd09160ef8b7a848329d433f423d94ea19f211dca710cdd08e6539830e846f29bc17d40a394e6028a11ac84b1509088635987da843f0cd42a241eb8ea21d4c54b41e9950a21144dd899483cf048453c41e59af221646bd41e39aae00046ac41dd83f229f20ebc08700fd072653d87a7160a1e920e3cbb3176a025e35a8097150506e661c819b187506be62b8c59032f29f40cb8a7e835b311c5668c48835731940cf8c6683531bc45404105984a308c5fb8ac717f103be6068105181d002e0058c1f181a303c085800b03b2076c60f80ef179a2f745f7800b03b6071460f80ef184230146038bf717f22fac5ed81e31795042e5f08ac517c503be6078c0d17862af45e2400b83ca03bc0ed8bdf03b22f440eb8bc103962ec408581ab035a06bc0dc81a900163cd47998b408017002c5a741a983522d720dcc1c716cd06be0dc8b74835b06bc5c241ab83562e52085c1c9174503be0ed81d9038a072c0e88bf317ea2f845f18bdd179a2f3c5e18bc5177a2eac5ce810b036206b45be8b7f16f22db40778b6a82172e345c38b89021607720f2c1db03b207146048c0b17ee2fe40f08bef17ba2f3c0f1cbbb17662adc5da41e197f22fdc5f08ac317c5077e0ef8b69030a2daa0efc1ad16d907763938a7883b72f4c0ce8bd483b307140eb8bbe838b07640ed81c5036206b45c78b9117122df45bf8b7916da03b45b541db83a22e7a0ecc1cb1759075e0eb81d103922e820ebc1cb175d07465cb80031731072e5d28199174d07260d581c5172506ae0d781ab170506be0dc81af16e506e60e381b916c9071e0e381c91e663cc459f41c980162d320e3c1a916b507160d581b1170106ae0d781ab16e106be0dc81af16c506e60dc81c51e623cbc59e41c580162d2a0dcc1a916b106c60d581ad16dd06ae0d781ab16c106be0d781b11e5e3cb459d41b180162d220d7c1a916ad06b60d58b5f035a06bc7958f29166d06be0058b44835b06a45a941ab835606b47968f2b167106b60058b4683572d540d4ca7316a1002e5378b4280130024581800a834f0024580800a834b002457f800a8347002457e800a83430024578800a800f0024570800a800b00145538006833f00145528006833b001455180068007001455080068003000454f80028337000454e80028333000454d8002830b000454c8002830729d45388a92830329cc5378a9082ff29c453a8a8e82fb29bc5398a8c82f7002c536800882f329a4005417594ca002a0b9ca5f001505c652b800a82df2954005416d92ae002a0b5c867000d05a6430800682cf216c00341659072000a0b0c83500050576419800282b720b400541599056002a0abc77f000d05563be800682a71de400341518ec2000a0a4c6db000d051e36b8006827f1b54003411b8da6001a08cc69d0005045e34d8002822b1a4c00341138d22001a088c68f000d043e346800682131a2c00341078d12001a079c657000503c632a800281df194400140ed8c9e000a075c0070c960012074c0070c920012073c0070c8a0012071c0070c860012070c0030c82000206fc0030c76000206ec0030c72000206dc0030c6e000206cc0090c6a002a06bc0090c66002a068c0090c62002a066c0090c52002a05cc617001102de2b28008816b11cc00440b388da0022058c329000902be1938004815b0c9400240ab86460012054c3210009029e18f800481330c74002409586360012046c2db000101f616c800080f70b54000407985a6000203bc2d1000101d6165800880e706bc0024071835a0012037c1ab000901b60d4800480d706840024069833e0012033c1510001019605c800480c702dc00240618166001202fc0b1000901760568004809302ac00240478152001201fc07d000100ee03d8000807301e4000402f80ee0002016c06f000900ae03380048053018c002402780c20012012c05d0009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0xed613d83b480d701ac53f415f833606fc0c7815e80ff0664042807e89f3066405e809f00fd0e060cd8380882f066420b43eb94fe06241f544f7838a2082178c2f1151513d61288a888013002422d86050c4d13ce53b8711161a0b6a278ca8b0b4a2bbc2d041218242049205dc19d017513b62d28a8a89d7167454544e98b4e2a2a273c4f1150d13963d48a7a87db0fb454144e3800220ea270c9931509137e4d98a86834b069452c44dd800a21a20d3c1a70c3d03ee07d8a7689b71c3c53b44d98e2229da26bc7f7150113563f98a8089a7232454140a38142028a170c00105c113460d08958899f066c0af43ef87de2a0a1f8c3f115050fd61fa8a8288ef068423b43f387e62a0a266c19f0f01132e0cc807e81eb03d453b40f781ee29da07cc0f914ed03f607e8a768063061401844c9834615aa0fdc1fb14f9131e2a08a88898b14fc54444c383361d8a137c26f14fd09c61388a7e859f001c167427384e629fa260c545151112fe4ca8a84897b265c54244bb8f3e29ea25cc7a714f512de3d08a7a896b266454244b3834e298a258c00914d512be3fc8a80895b263c542411f823e29e208ec11d14f112ae2cf8a8a89531ce453c44a783321a7a252c73d14f1128e3998a7889431cec53c449f8e6a29e224ec7fb1501120e39b8a7884db1fd4540424f8fe22a020e8c0090c4d042e136810b185a30bc6128c23020a093c0858c2d020a308c6128c2f0e92303c6098bfd03a22f840d48be2849f29dc0998a79181a304c5fe81d117c21bf45f1410b8906093c6078c0d0216093c606849f090612740e88bff17ca093422f81c7048e077c239824516ee2ab45bc449f849e30342418a7717f22ff424e81d082172fdc5fe810b03a112765f080c317c50e5670e83951c3d0d0e1a1834902f9032606580c902f9126e53b88050d660bca246c7b705b9122653e81bf031e0772191c911164a245a014c02d00520c8a091c12314f1121e544854315d61502239c4731715093e1278c1688cf119c77d448588ce3be2241c24f1831071e0e38bb688bf117c5e344819b960e8c6e6447f9c3a23b470f447d838a2534398811e88f7252c53c447986ee02ac1bc4475800a06021d8cd3d038a34ea197cd0b19ce33ba190ca7701ee2afc07a42ef90061fca160c19509ed09761bf8aab06f508061008a7c84a3150c574853a849323a44728a9683c30bbc54540ff94ee03fc55580fa83b729fc13b827283b306d42a341c5950207141608a7c838b207c53c41b9865e2a2a0d7c17704ad06b620088ed150506ae0c2865a82ef05dc1908a7a82072254448817e81df372c1d88dcc81ab24545948910801706b423a81ab035e072c62a81b904a2092400581c503b2076c61a8c23186e2f840f080ef17c62f846128c2317662ed406a870514ed03be5dd8bcf01de2f8c5f08c2518462f0c5e281030e3629e2077cbdd17962f6c5f88c0501de306a124c24917d609740828c0084a309740828251180a30740058c3688eb06f463f41ad9926324423a8c81035a320a23ac1cb18a20a4c14d8285837a31f20e5c28508ea093c60e81cb04a2301a23acc33049e305c6068c0f186230945648c22849f072c6018c0103c207460d88be6839706c41248bec8363093c23a84790396074423981b088f3071c5dc447588be2f22239ca7d1712016c5c344719a92001c6a5446f9b0e00146c4446d9b2a0d2c6cb446b9cb2253472b446988d22a1476689e11d9d11a653d8ecd0abe3b3a233cef708523bd2232cf17034e3c6212dcf1f00123c82128c24917e2096c22f81d9179909261288465038e0922232c45f1795071e5d981c714ee024c5da41bd98e606f46398a810f0e31d20deca7b18ea06f454441e59af635e40f2830d150d09ae1358a7e88bf2f0c0508bc483fb308c612875b0eb2060a0fcc6610e1d01a653e81f900d207f222aca85132a2c844cb4453918a2a0a13ac27514fd087e10f8a88887f168c545404f856606040278390886f1e8c53d405580aa0e32216c787150110a62df8a8a884f29e439b840b084b1d0c0c143b584ee09e413e818107660ed454a4223844608940be44218a96155454a42b7952a0adc13b8270883f1c5453b410181f60404404804114f5106e0c9826a876b152c1da837e882f089403f44138932125c0be440f87260e5c558895314f10d2e1a58a88881b2a0c4658b211199102e53c873702361cca204c2b306f10ffe4638a8287f32644542416b91c605ac46c43eb84f209ca035c26b04e201ac1f0c27b03010f7675689bf1d5d095e1298ab304ad0f661a5854087af150c54443cd9be622c46fa43c98f6a1ec454b43bf8f661ee454b43bb94fa0e4417c838d03f202640348180877321ac0bf43ad90121fca1cac8f911ea060a0ffcad103fd05460a8817e871f32bc662427f99f609fc67e438b91c62c3c46e4125824a29e21c4c8cf15050e16544848b06e50e063b4876286e714ec544436f9dbe068c770416b827e05aa093ca790576049a1b4c12714f10d964a582fa824329e455d8120814302843658a7886c737bc70243619cca0684733433d9e020cf21afcaed0b490c9e1938f0a867b0c9c7844337937226dc54b432f8b4e2b742ce432d94ee2024371871082a729ec3d181530f410cae3b78182865316f411385a2864f3c140d28f06814b1ba438740198032)) (q (ReplayFast.packedGroup 6 0x96a025c1cb021500ce02580330061059e0b4816711c118464e989d10305111e223844f1529183e61281331845183621c842e8c171bd437c817e806b00d401844a989520424251460996161362302c7450e8e2a5a300cb0d071117ee4ef8a848bf30c24170444d889a24ec54145f78e9a1d2c54b43a7874e0602040c09b010117d6654821b195517ce64b828e83bf320414741b19bfa38447134105836204140ef45f19baa17be6d58dbe8bdb32a43d78caa8bd73ab44e98eae8bd332a41068caa8bcf0b741c582fb10a61b1c0c145e594f61db43d784b88bc73a3475045df825a29e22eec30b11b1175e1a3834102f9174604e80ba809b01340fd45cf8eca130a0a5c771137a12b20a2cc25184605140a581808b9b10b453d45cb9c2a38aa040c081099517266b282351acd15a602b856886170c2c1704113896e044c25c45c59d22170e7528eb6835b06b40c045c188d6117c193850d050a0cf414d45bf8ee612ea2ddccd919dd16e63db84ba8b6f1a9c25345b194f21d0436384a88b5716f425545a98d92129a2d3ca770d66205426d45a594ee1d0435682f28b132a142be85888b472a142ac8a7b0ee6278425e40c7818a031c0be42f59006164c3fe4235846a0bd454145a1924624c419b459f8ab201041bb414f84de2b44138414d829e053454a459d951610a4113843e8b37093c58d84d68b33198c0d54597950a2a5c19b89d7097d164e3c2878302fd164633281aa8b1b064426743818f060e022c5c6fb14ee24a4357874110120bca2c4ca85096a12f442287710305161e4ae895f02fd160e42084e2893b06d453d8803085a12722bfc17d0446057a2bec9bb137a060a2bdc1b514f610b41d64097812e29da2bbc1c509ad07fe53e81ff05f115c619d80c70abd15ae15a82bd152915a601a80c7036600c22b3ca8b0b7a08b421f4565950616f404483ec86530ca45454563846208bc0be456194ee0a8c04280f6892b07141274209892a124c0be4205840a08240c0455f806e0704018455d8de6129a1a6c34d069e05f22a9c92b089a2a0a2a8c92b124a24a453b855900820de22a7ca83124a0ffa2a6cdf91c25145e6fc8e0c8a1737446f3450783ca36ea282cda71b7511b66d38dc087630ec423645039a023452280cd011a350bde17b8cea88e73354675447199aa33c214ac295198906f60de8ca088df321c650429d837a326a147cc871935091e12384711ba5091e0f2846f1b7907960f28247051e0a746b641e583ca36a2123c473048e142c696447388e6141c68b447388e61414681447385ee140c67642f785ee140466b42f7852a11cc66342b795ba16d453f85af056d0a56146829519610a360de828d1939075e0cc80110592075a0dec263037a3222177ca81036a070c1778a7a800f204c00382f688d32554343446793da1a12232ca5d0d050b0e52d894081a70b0c06943018ac20c02189c61106250bf630682fc836306c428b41df8362304c0ef84691855098e0d8826308ca30521b7c36f08cd143e1b7850e88d711ac28745499d563af22a2cea91d79150e7558eba8a833aa475d453f9d023a5a29ece811d2914ee72182a48a73386c71845379c3238c2299ce1b1c5d14be70c8e2e8a5b37bc703452b9be23812294cdc71bb9149e6e48ddc8a4b37246ef4523853236ca0f1cd2103c5148669181e28a3f33dc686451d99f2343a28dcccd19c1002e0058cbc8a33002c65d45179826098a0d8c51703622fa228bcbe517fd096e787825a85373c3412d42939e1e3c4a142cf0d1e25042e0858ca4848b042c651400b8216002c65341cb848a322a085c517050a0a6c149810b0396314a28bc245191d14461228c8c84b73c4412d43279e060c9a233cef308cd143e7788466890b3bbc242450d9dda12121b7cecb06dd11ae764836e88bf3b1422f42af9d820aba152ce5505490a7e729829e86c339441b0846b1cbd0d861b08e6c88e336e4237c1e51b490a666ba8298852f35cc14b42919ade0a42236cd6b051d079614e846d08de35a40f28d7c88df11bc6c5446d88da36620f1cd3703c509966998264849b34bc12643b19a56091a14ec50b053a11c469483b11a7d11c62388d4c8a17344c283ccff0a0b33a4281ccd30a03330c239ccad052b3264146c1bd1909098e61481de837b11a40de8295051a312c6138262837b06f463b4469982211965f28bfa838f2de40e342b196ee071a12dc2b104b6119478e425b84b63c92158c2b108d2119478d446984b63c8a1b7c36f1dba11a476a436f86de3b9a22fc45f1db611a4769445f86de3b92157c2af1db211a476842af86de3b8a152c2a508d6398a152c3611ce10a7e14f846b1cc10a7e1b08e6e85330a6414f81e51b090a7e2378d92853311b46d04297852e0a640f28d82853311bc6c8429788da367a148c291052e07946c0429788de363a148c46d1b390a3e147829103ca35fa148c46f1b190a3e2368d9a83c7078c14783b11a8d0a3e2388d5484cb0abc13283b11a8909962388d52849b0a9412683b11a8509362388d50848f0a7c12383b11a81091e2388d4e848b091414c810b189e0a42122c1bd18f5077e0ef8297051e099462641df837a31e20e3c24d08be071c12381df048a11ca27fc66d008629da248c491150e258454244fd9c92391c27e8e47089a392227ec92b1505118e4a9846314f1) (q (ReplayFast.packedGroup 6 0x22d425643a7917222d41fc40ef9b96373407783a689cb139458484b88d871ffc4058a968d83154c492859e8d7f00140c146bd95060b3435785c88c5b022c31646bb85660e4a273ca87032a139a35cc27d04ee2a5235bc09d02451ad653f8279031a194a1cbc39715620e4a358cd27054e3492085c10b192e327a355c4ad0d4b2cc41fc44418e9e1d540c14433885e11042198a94859729dc0be80c705950c5654385db06291a7e54582c90b551a7633881d68d37016422e838c8417082c1038a948c77236459388da8c67380475b8e151d4a38ac168866c8207040c319462388fe389a1e4c3c9086d14fe53d86670a7d172616e818310a6238a29fc10f086d10ee21d8a948a3b14746738cf2828f13640a384da82df0fe40b784be8a7b108431144e1950a0cdc54b8a3509c10a96152853e85230a9429e424d849a0a42122c245196d042e0858cb88a7f18ec29f42998c763a4a14bc2970b920a646da45e1852e36c21ddc2971b5d0a7e720829e8557178453f42a7854e29ec155881914ed00b601683ba8d17039c345468f80261a3a2e8c0210ba11a5649b86948c8315643204191837e06422d4c6e310361d14241455f885a0e122aec7bd0d561572249c33f0abd0b0654385db05810b4e1698a8483af00340eb403580a600d2198c4930661163644e85a8891f123c2c6459b8b362a02261c7bb0ece1e0c26146998f7a1b0c351855c846f08d411b45198a3232aa237c3b108dd1a5e49486e5122d1a563598849147a2342168ce3f053d0586168817f02c2238a345c68b15091a4e44786c905f51a4602b80308d1f08242fc468d8cd613fc1bb468b8afa1dc427044fd8ed6130a162c45d085d06a649482c48187030c0d48a76836713f429e4035817e06cc01a4407880e11fc541405b80b629f2344c929122d048e53c812315620da231ece2706c318f471d8360829f008400b8a7f07c202740a743bf99520efc655421d99520874655468782721d2453c4685829e29fa341ca7705e62c1420f448d995232ac2f6848c88f7008400b83e10176027423d415782ae060a316c021003e005c1f085d0880f38742038e1e8a93008400f8c251846051409c8a7704b229e20b4ca851d063a34753854908d60c9c0b4833d0a1a18b422f4681913e252c48843af9b960ebc6e643ab9b9a0eac6e5467f913e24421dcc86d077119f630f8a7c81f703ec53b467b99de3412314ca7b0cd618a2300ca7717f2180233cce3f0a1a0a7c22f85c58c76171229dcea50a7519de48d8b131221174616a85d087c309e41f044498c42112207aca7700820a8c07a44f19516176c11384f08ceb226444e817e86630f0417383310bf106ae33081aa8c6724a4489432599f618cc67e430d861a0c921bdc37b15c60de2338c0bd017e05f2337ce2b1d6e38fc752829f0cdb18ec74844b3900e276425944498a961084267844908b211da289c513137e2a1a331c7010dfe05fa32fc11d157e047a2c6c1bf0b19197605088dc8cb705dc25643ef95060fd455a83ee875b2a042c983ac8caf037c06d86571501195602c83908c9f1954542404f88c6252c0278a78812f29f4327802d94fa01441c8802d05f1024e04980968cb3068454a46579006164c26a465589c22c5c25a4409807a0cd420444e390aa138a329ca7f04e62aec137465180b229e2327c0590775192632483788b0721ac2c1464d885a131a325c0b5016e2a52324c03d0301191e15d81dc8c8b1bec53c431b94ee19ac18d45df8dde1bec2ef8a768187030c37e8a788b531bd42d444258e821092321c2ed06fd133e09781311529061e0b18187099d190653d8a850ee6278425b463f93c20cd42624567951618fc24c8567082518fe54585bd09da13a411582c88acf0b242b34601820a098c3078c0c86eb0dd4574837c8b8316f41f644118aa6118c208891a8a773adc22f850c85632a0c30084d283970ac464b8a7d14f6320c2f481cb193e32ca288ced70b8113f627e853a855f3b5c157436189fa0d821d8c2b10a2107962e483b0838f0ac42e481c703ca3702148c5c905210a5e2e482968a47172429142458562091230ac2b1039506f60e382b10379042e158810a8a0f071c15885c90a0d0bde15881c705ed091e0e382b10b92091c6f3429d838e0ac414e42958562071c14a428d8562071c14642638562071c13141058562071c082451b8016146a235ced708d50dbe76b836e8a1f3b5c287445f9dae117a29fc6150a7d14f630a853c853f13f414f42a589fa3914152463d8c2a39f231dc6151cfd18e637386eb02fd18de0ca82728c6b09fc68446338fc21f7c0c140fb81fa2aa407d41918322077221bca7b09ca2c5c21b4631951207041b9462f874200f41be4259984a1d24611414382ee1dcc12c414182860504210462d9d6e3ae41ee8e9b1d4118ae53d86610c53205425b4627838e0ac464b82948c4b154c21e89188c470de4310c39d073e2a52027c27b04f2013c1598307072d03e653b80f9156603f230fca890ab206d4263461d811609ec12c461b832a080230cc4811bb1146665485e90f6629ea28ac3270a1a0cf40b4404b937e1454543400b8562146430c8c950c2e012c0054619848a002a30bc5e9190118565448e73092239d2158cc4702ee31220e3c615038e13fc158461594f60ac402281c68c27113453b41699e2a) (ReplayFast.packedGroup 6 0x1d92149c3410789096e149825a8f47028432f47a19dd6170a3cfce27053d1c1e19d8706858b0304162479d8bc2370a27cc2270932104c16f8720855b08c427c41a7855a069a3cdc5870b0605fa064c0c905891e5670b8e111c561e523ccc23105e11e5e38086ff0cc6161c42184e28b3f0cec2cf47958522389c3ca429b885212aa142c28505351e5614f85c28f271db43b54791984a1104611478f86660b123c6c105051d1cfe363873e8f17370c39acdd90e351c5670485168d3b0b7c0f0461d984a053461145d38ba61cd2157cea1055d17e611882d8876f027432f43b38d720edc1d942d994fe0aec16c41cd839a18720b4cdfd02d10f161e285f88a430044009869c852f148414b46d58daa0a5a291c5210a450c9e36a852285270c9c1494285864e0a12296c7150a591e2638a8e028e371c547004245848a1c6a085c10b0e351b5e68f86d68e2f32d438b424d849a29fa224c555089110c62188a768f0f08a426a4101854e0402392c72514ed1cde39b8a8a8ca3118c4a5865107210e9e1d38a848d1703a4345468f801e1a3a2e8c01f0ba11df61a5886e8e8f08a43e5459990da16620c8c19114f916a62d48a788483016c120423d80b608f2366c77d14fd13763668a7e83cb13740f2473994f2133c39c8a94849b339c31a86cd1a3a346436b824c8e43021427c4305860a0b820b4ce2b1c2205a238ec721103a1c7412482fa8d0f06cc7158746889b29e4343844c8f030f84139477f84d60124139477d99ce1b321d9c3b307c11dee7048e1086df0b742be836f03051de60c1800507c1119e2338822894b3a0c6ff8e171c560a442e1829f1c4e3824708442794f2109425284268e4f38540d98e2b05a2170e74c8a87150a3a0c1ee85c28e3f0e3c238450381d21c9a26ec2f704fe140a157ceb308be0aba242c2b306f90dbe429884709b9072e0e58716867b375c38f413b984a04ec61142af86de0abc193848505260cf412d476d8eda07923bac2991d491db63a985028ed7368c6db84810e651d966df875c8363375414f871f03611d8e26780f883b729fc15a81da8ec3347436b475f99661c5a321c39b0c8505a61688e270cda0d840b4475d9baa1c7a0f5c1eb0af90ece1d986b88eb308ac116817c8847118c211891a8a7738541938e2b05260b4412d866d0a760cf2126c3bb049a14aa3a6cdd90a5e1c540d98e010a8238543a64757871e336a3a9c38f08e51d466d68dbe8e9f375438f8dfc8cf311ac38a83271c020a4c70a825b1c5619e419e474d8cde14423a5cd1904991d265fb8a7714f2303412c82f68e8f0b442a0866d1d4a3adc22f85148be317c438f45c38a8219b42e185108e7b3ab43688eae8e77014c05f84928e730ae40f3455d8002198a228c2a908a216d2285c6c90ab9141e28384810a151cde2ea87358b5e13b2399c5050a151c9e07182dd0d8e0d9232fc65f14f10a2e67d828b19f91c96333874309e51c46050863a84bf097c12a470f90a60e2a2f8cdb71b4612042f8470b92a212c2384c27704e91bde54288470ded129658784a48b572a2c1de85aa8dbf06740c1443189e601141bbc70b06ee0bca059c431152a0dfc059842e8a1b143419e46b19112252c34b452b8e1e1c4429541e38e1e1c440f141698e2205a2313c7090dbe189a288c7110a21142e387850a838f1c2436f86b1038d14b6387852c86c71c3c1b141bd8dbe06f2283c6df0e12141a17bc6df0e120bda14ec6df05390a5636f87090529041636f8104871f1c241c7451b8e12146a005c7090016333467143278e220c9a19ec71106791c7e3878dea8e371c2466547178e12332238ac70f1bd913a654584e915be12aa226c09d023d0dde22683768b3f10f42cf42478e121c3c36f8db7048d1456388850f0a291b46368819d0c211c4e38486df053a0e3c30b82948a03140412646db90921b6a388c711150e3bf45278efe8e233bf41558efe8e1f378444f8de28e1b33d4197470b85e62c1c16d428b851629fa384ccbf04523302383ca890ab2130231aca7f19ce33cc31a4229845229fa382c1c504d91c0e485890307111bf63368ea48df31f4437946f7950a26ec25a46f58a060792022c4ff008a29ea376c6ed125e21b448a428799f60a1c67e46f399a209fc66c867a8de3237459688da8dd3156c26246d98dde1b62372c33507191b861a2838c851b1b7c53c8c0d04b20a32300c3e104e9098e36f82630c011b7e5f080c317c51b3666d8cef0d991b761dd8dc289a71eec3de817e88a72a0c2298b2909a5098e131810504b2303a36dca83124a0e2236cc80904d918ce2ac84c4887706fc0e082de827304ac09c8682886310c421d45998dda16621fac24d1a0a3462132c06f030101861f6806107e90936358824c83c71ac428e8cf503c634242918d1d0a5209941b183bb0a5e370c0d98dd90a8237b4319851083cb1ac40f246d78d620992290c6b10a411b5635881e28a0f1ac428342478d62091a369c6e5125e2472065c0cb00a600c22d9c5ad0b66082a0d3c5b3034d1716544848b098d00ee017803b04d514ae6d58dc50c3214946f6852b1c0214bc70a81b31c56150416885c50a2118666e286188da3144c02581808923124454446cb8ab611521d3c6cb16620e9a367cca90f6e32aa366c27f1a0912e62ad84ac82af044c0ab84b88b6b16d40d346cb9172)))) (q (q (ReplayFast.packedGroup 6 0x140c7048e83150a08d46db8dc31bb214b429781b30b860b447158e150e361e246f983cd06820f6c46082ed06ca36ac390864f01421d2c606857d09ba000c31383e1061e05121e8c4130382015c39d8c0d19ce29fc13183b1021611fc70483dd1dd63afc11984c519020d5c3e7814119be18d43b083bb05c637cc126852b0c4e1d2c6128c230de61d5451e857d0b450b8e1f383db116210fc174838a83d726dc4dc81ea847f016c02c84a2846706d43194019866a006207bc2a7101203da0f9cdf3079a0f9c1ed88df05d20c7a051c0a314fd0506186839281470654051409587ce0f6c255401992961a5c5fc82630df60c8c6d189170aa629fc11380191c6608d4688809500060e8401e8379150a156c1198a8705820c540fa830d0142238447581f2812b29fc113823f003205040118021012a1aea0a0c94b0df60c8c34b89171c66050211fca8705821eac05c41f38c2207ca119c3a10aa23204542801b002e000c704848114fe089c11a85030afa07cc1b280a103ea08fc1748233071508fe74c8a8507ba29fc13f8ce70762042c005851f064e1f3c66f86350ec20eec2938e830bea11fc7758c97051e0e3c26e874b1b561864296852f036615043e88df307ce0f6c18f4233861a1aea0faca7f0bb6065413541f3950a22b416e81d98ede12b20a0ca7f044e0f8405c8e991b4609fc6738bf904c60ec4085800b0a3e344419384810c3e32043e78cdf0c6a1d841dd85271d7e11fc7048eeb1b6e370c6ec852d0a5e2a1474183dd03661504235825b0a1a117c75b8ea50cda0b447158e150e361e246f983cd06820f8c1b28dab01421d2c18784dd028a0604313862d181902e653f85db0c6d02be40184d309a9006600c842d0222076400c864d085a0dcc37d894b06462a141ee8da31a22016460681050762042c005867d19021f3c66f851d064e3a0c2a584810d2e2fe448b81110c0602e475f87830f0a015c028805b1c663bac53f8ce70c6a1d841dd85271c1211fc0a68dd90a5a14bc0d980af0bb6175474c861d0a82189c23584dd04b61d2c2868dab08be3adc752866d05a238ac70a83410f1102be23f8e09015e050474c82ed0a8237cc33c414187d629fc37d83e100d6060413980a10136063c1b284a302fa22bc3f58001028107665438a7f0bb602ba0a6cdb71b8505062c6817e815f29fc0ca87b5015e025427d4111844e29fa00cc01914fd03fe04a80ab081d03d666c867b0e950066028822701ea089c13f8059181a04141d8810b0016015c7198eeb00322a141ee8e0908fe339c28f8ebf06e6130468881b5037e07d40f88c810d3e325c6548e830f9e37cc1478cdf071e18d43b0829701463a64126836d1b4503d654382c10bb6065405787808147176c17882d700f21eda023c55903b100ee2aa84508033089c13f8059181a04141d8810b001638cc37d8eeb0c06344454283dd0032176c2ea856d1c123a6423f86b112962fe448b832319ce368c28f8481064e00ec17680ab1be63a0c2a88c810f9e337c31a87dc8077016c02c8051046a0f8401d830f0142044201dc05107c2368c13f8059181a04141d8810b0016016c673851f064e120423f8e09046a06040a2808b037a0444050827503ea07cc6548c970ebe1c4c66f863509ba1d843a583bb1b56149c30c852d1d7e187c2638c8102820bdc05d86f507c611b43e54019950a34442fe8603044e09fc02c8c0d020a0ec4085800b00ae014402d86fb1dd608d4240894b0d2e245c191891f124e154c6d18ce70a3e0c9c1f5801908520f9c2b98df3008e0b8c05585511902028c02c8c0d020a11bc2d7847f1c12339c37d83231b46245c493869709020ec4085805b1c6636dc2948363007607cc6548c970ebe0a3c66f8635071e1d8426e83bb0e96370c6d58dd906823afc0b4403b810a1bec13582730076028411f83650946128407f881b103a03d40a640a382fa15fc0c7823304e500667048c0d020a0c7c03c83db00320c7c1ed8df308fe09fc1d8810b0016339c28f832707ba38cc77587c7007202ac1358e830aa207cc0ca8c811952325c74c846f0ebe0a3c66f8635071e1d8426e83bb0e96149c6d583630c3214bc38d81b31c2a150471582d10cda3a9475b85151d7e117a00cc17d0796063c1e8826b04e6006413d80a28fbb1d841dd852706c614bc0d985411d0611fc74c83dd1d7e11ac12d850d08be3adc752866d05a238ac70a871b1bb236dc6e147d19d0611fc74c83dd1d7e11ac12d850d08be3adc752866d05a238ac70a871b1bb236dc6e147cf88de17cc38b47cb9be60f263ae81688223249c48f894b0df60d9425188ad10362074124833713ae196c256877304ad03d60d18248808f1bec1f0818100d6022c02380a101ea0d9425184a111d2206c40e8249066e275c256876f02860b74153811107911f2610782ce8f8f0c7c01c806a8f8b025405583988d6f29e409586b68f872784260477794f2016416a81810566079c01e8651058e06a42a980f88b9f1ddc2e747c1812a02ac1cb47bf885a0dca3dbc6310f620dca3daca7f032a09cc18b805107c11ece53b86ef1012162c392857c8f6306fc0be47ad80ae15c23d5c0af07c11ea626a8b15095d1e9e40287a58dde13523c5cd050dad08ce1198243063d1d961dd878a878b376429641699d061c6c70a8537036605a21a0cdb70902) (ReplayFast.packedGroup 6 0xe4c35d835503be17541f541019d7e117a05eca7705aa03e427f803d096e06040458100817726dc3ff87e70fd20e044d389a111c612c41244083842607ea03dc3350496006453c8059017a01ec245849902c238cc23f8e09048e1bbc4948809181e3bac3e080830ca206a2041ca7f0576089c082823319021f3c1d8810b19be18d4005851d1d7e2fdc542848b150e0f7474c84911d0608d41ad83a106ae368c1f084c50a46070421684131a2209e404f830f0566325c0ce854901061c4c2be824d0c9e37cc1f188c3027202ea13cc66709e6045421b424b803202f453c873b082608b43908a7e82c3117406487c507ca0d5411b81610731091e00c8a79017a29dc39d8413045a1c8453f40bd866a02f400c8a7912521bbc444824709820d5c3288916848f016422e8373098206fc1ab8367073201dc06440bd866a02f211fc5d5084102f600c8a7914ee016411f80bd048e0d5c260423f803229e453b873b03720ba402c823f06ae130211fc651072601dc11f80110f6d091e1c980770f6d090e2ea8a7e847f0c3403b863b02fa028403fc22d00fd077e53b8359073e1d8a0e3ca7706d6152c3b140958e021bfc3cd4019803202543588a76812b02541ed889700f22a1400c8a770dc620243928235068a181c1e3843b0c7e29fc11381df0922122c2c28413150e015c0198463038d077e30383450f6d00ce0ec82dd00ae29fc1a28a8505f60284363868503060dbc13c827b000a0e8c0c08033083a0e420ecca850ede26f425f41c781fe06c4370416182c208e20d8c239046e058617e8310812b006453b8335012a181c3584095803202543588a76812b006453b8929150a1b8c4048725046a22244a58a7f044e0bc454387b3012a12443278a33146e167417485e70ede12fc4ee89e10c7e275c0e0842d0826058440d881d0e3a06c412484f30d0613441b284ff01260e8c05083790832105a0b0ca770dc620241364095950a08d43e181b9012a0a6c17481d90d79051675f83730a5606d40a2874a81470a843e440198146122c24c801900f6031c2488eeb046a1eb420982df01ef0d14303843d085e2a1c116808509960284444836511ca239c474850308fe38243c78c0d020a118c0cc86fb14fe339c13f809b1a2203dc40d881d192e06c40b081c7123903de542823f095215f416e864f033e167415982e901ed071e1d8810b150a1dcc6688cdd19e63424005851f0ec20a5c2408c9f0ede060c367875f0de61d2c2f08527068a3afc11981df150a1dcc3b4876f19a21bcc1dc874b1b4617846d58619068214b43c481830a5e1b3c3c984a482c32a1449388ad02c106c6542859713b62a142cb8a3707f103de0a0863a814700643d6843d14fe089c30383450df603dc1538c97103a206c0e288890a062a146738a7f04fe00641a28607008e320430a810b0016147c21e803b0902089c04a8df31a221cdc4a5847f1c121bec77582351d7e0dcc26080a30876156c1b6854b03720b1414d8da305d2176460683270c3a04143e7828f19be18d43b083bb0a4e0d8c29781b1123a247c4938929066e2fe425c86270ee61dbc26e8cd10b921d2c3678dab038e091c30c875d0e36129207bca87062a13c42af82f100ee0f1c21d842b0afe151c121824b06d602e407b870485c71b2446c41b19112140c7418a851be6252c23f8e0912061c0c1ff83a70ee61dbc66886f3029a17243a58dd90d9e36ac38d838f1c2a11cc71586f5052211b40d885c2854f08d400c834514fe1bec6db8a8519ce09fc303804719021854085800b0a3e10f401d8481044e02546f98d110e6e11fc7048eeb1d7e0dcc260843b085a0db42a581b905e20b141368da30bb230344048803064e18745fc8cd10a52189c1e88cdd06c611cc31a86d70e9614bc37a83bb1b561dac30c83410e36129200cc8890031058619b864e8033339c53f827f00320aec60681050762042c005851f1a22089c4a5847f1c1205842458a8715f63a0c24883350902071471986fb1dd60c8c48b8da3123e0c9c6db8529054e2a1411a8df3079a0b8c4608693164621543278593136e26e44cf826d09621b0a153c3630a5e06cc12fc3b102163afc11985c319020b443e78e2b19be18d470a87610ec907de08287cf1a22071475f84c109ea152c21681ef0c3a09b46548c970e26200c26e8cd10e9636ac30c81c7079107ce26084f506ae07dc1c8416199ce29fc13f80190576303408283b10216002c28f8d110df6252c1918da3064e035448b847f1c1204440e2859b066a12047198eeb046a3afc30f8c810f9e337c31a87610776149c6db8dc31bb214b40b08eeb054e200c379874b1b560d040b48df307ce0f6c048825f063d058613687850f0619342ad840f0e9636ac1a081691be60f340f983e707b6045c18f82e902c1103e54286f30df228f4269816507f10f4608287cf0df6166c37986f909ba200c51e87bd0faa189c1368453184a308c3c2864d02921d542c3857d0d9505163798c810f9d006644483350d622fe413183b10216002c4a586fb0646368c48b801915f604442458a870a0634447418a851d3212447198a7f19ce09fc28f832707a2006457d8481091612444a586fb0646368c68886b117f2245c0888e331dd63afc1198c8114fe09fc13183b10216002c673851f064e1f3c66f86350ec20eec293847f150e)) (q (ReplayFast.packedGroup 6 0x2ac37986d70776149c1b18d110e9636ac30c8ebf1c6611fc7048eeb02c100e604282b900321bec444894b122e154c3178111150e29fc18a85db05e20c1c18483e10d0a00e43db4085950a1eb411584910916125c24c841305be031c0cc80850b26210c07b8eea810b08ac2458a87092e126444487ad05be104c063807f01420d944728607019e116c22b850312961bec21e82c5010a1d64248801903c218bc2cf803b150a29fc04080b30ab6152c12686b90952206c40e83130ee6050c0d782a10b5e07aa059ca7f08b6181c21e82c5007609741cf838707660acc0cf818905ba12a40e281fb04e6083c2ea80b28627156c365811310160cda115c11111120c4c281894b0c0e00640f0859f19021854085800b1b4610f423f8e0909023a0c2d58df31d7e0dcc115843b1a220b140dc8c0d05d204140b187cf19be14741938ce70c6a1d841dd852706c614bc64b828f071e13743a58dab0c321c6c70a8e2b05221e8414f8e271c220d046fe4313950e08ae00c860706e610ec1158a7e85630c1c1cd839883c31eb4542884903c2124424584970932104c06382df01ee3baa0f0c1e10c0e0ac20f0ca870c0e0782188c4990f6d0c2e0c481808603026c34242ff87c20ea435c42fd86160ba4471420383ea26944d48710805329fc15d822700b22a1c18a8309060e065416c80b900f20f84101802904320e4422c86b8828b09fc1d8810b19a233746798d090ec20eec775800b0a3a0c9c3188373028a06fc34f8df28573222403d42b19112249454289dd1092006437d894b123a0dcc088843b053616ac275854f07120ba41d381a50ed20ee20f0c373022210ec0f08a7e823723ac53b8929111229fc113819d0d5e1a0c08d82a785f6118c32886e505660c3437882e907d5034e2c980d284f72a143b789bd08a909361138a85092208dc10f857d0af22c8451e845503b21de40d7424b911228cc47486da848f0aec24441a583321b242ee87b682ab054c25b82dd12f20ac2094ca7710121a341bf832d086e0e8c3a2860506de09245198a4302aa0692072c0e5025108e6186869a846f2a142be821f08aa16743b782e905ba1c3c0c1422b8d1e1e6403c421f950a15f425e86f7065507ce315817e83d71884210837e83bf120c20581ea838f128458a849e8033006454541b180f205f402b8316830f084c0c041638bda1b3c2e44161868205a209ec2b50e1104e61078a94825b1e2429d41258142105a091c74b023b36ac30c8dc50e36149470a852d0a721a1a086ca950d720a8412a40ff8d4a12e207cc2810c41033e063843d085d02ae54287c3147a1dcc355408b85760c5a03dc94b0df60c8a03cc1c10f6100fe0cb81dc805f29e42678a950572048a00cc335005e0f6c44b8079003229e402c807b1012022c3e2823705fa0f3c055860715f60f2c377803f00720e4408e8357038a193413640ab805e01e41ed801914f2016404587c5046e0bf41e782ff062602ac1ed889700f2006453c80590916033c2458079078e1eda067c3cb007e00e40f9811c815708e4372408b80f6006453c89290dde0b1a03dc01914f2016405587c514ee00bc44b83db00f208dc17e83cf150a0bfc189807b0c0e0f2c01f80390b02163c045407b94f201643e28a770e7601e407c8a77007629e402c848b0abe1f0c02380bd079608b401f8039019e197c09282bf057204c416a87390c42108403d40f984720e641ab84c1082600e432f82bb14fd01ee284807a817b122c53b873b087610ac20a82df0456061c2478177017902ae00c8a79005e225c22e80ab0b02163c07c803f007229e453b80590f82022a07cc3db00f20f2c1e983010f8208da069c769096d02ae00c8a79005e0f6c03c80590156034c00c8a7908c200bc24580790f6e00fc2458a770076087c3db8367038e08b406740d38f8206c41c940ab94ee00ec00c8a7908ba38cc2308c0f020a0ec4085800b0c1e2fe40de807719be1474688848108fe382401783db1be6225c03c8e831dd602ac1aa835906b608dc6d18db705fa0c9c29483cf06c60f2c297822d007e06cc0ef85611902189c66d8cf5065e1d841dd8dc31bb21c6c70a8e2b05a2033c75f85c2819f122c2e9408b94f229fc3428127025a0f82017c335005d01ee10884c880ef1f3c03ac6170ebd019e2d78243063d00be03d86070bfa2bec301801914f20164033880912521bbc0d482c701fe19441c6839f06ae01dc32684d504da08a40e28a7f076602e411c831106320bf4069823707ce0f8c1f4831f0baa18840178a7900b21cec390824b048d00be03a812108fa11ec01782690566033c10781c10405019e03d801914ee29e453f82270e420aec39d8afb00b2019c53c87c114fe0aec53b873b15f6030c35b813900ee15fc0be8163037e0b540c0803d098e0d9c07c406780ce118c328838d048e01dc125406794f21f0453f82bb044e29dc39d8607111217f457d860300b2245c1918553011601dc2bf817d00ce058c0b0824707221164086826b04ea175413b83e1007a14f203ac13d00ea126c12a424b8afe058c0be424794f20e0c1db82b282c329e415d86b70eed022e53c87c114fe0aec1138a770bfa180c02c86e5072611641ac839f07421ae40b0810d00d60c3c2ea82b30c42022c150832082c329e453f82bb14ee1adc09cca7f0576089c2fe860300b2) (q (ReplayFast.packedGroup 6 0x1ae01c8a790e7602f4033890500d61bfc54287010b0e29fc15d82270916065416c82030f8611540bb87690aba15fa035ce990dfe2a143808587018629fc15d822719ce34444448c0f020a016400c812b11da02cc209809f0e42197c093858508c2177c097806b04e20e6c13e8141089209744ee809504661e0c03e40b3921e38cc37f8a850e02161c48283dd111211fc7048e830f7e1f0c023807d0cc60ee44218da301560512051ca7f044e17540af40858842130203ec27b05ba23944748a850ed2115408989b7101603dc05d4067807229e453f82bb044e01640518a7f04fe00e460781050762042c0058ce70a3e29e415d8227150a02f41ee8d111112183c39d805908fe382400c80c30dde1e5c35b8bf903361da40de80771dd6337c31a8761052e019c53f82bb044e222400c85db03ea02e404286b50142013c48d82b305f6080c492825d115622b425c40679d3204b4303860315f617f471981610142027c0a8817d11da02cc6f981231236108c32886e503ce0e7c1ce807d025e019c54a412d950a00e453c8889017a1e5c3b4878303361bfc380858714fe0aec06186b70e76016401d812d02c2028404f8151082623ac47388e911ca1f0c0238455136e055c40587ff0d860bac52680ba8147058c32f809d0286181c30185fd01aa19441cf82b307660fac2ea80a2828729fc15d8227111200ec0a18651035f0e7c1d0839b05660f841f585d50bb2028e31084cf0145050e39d814d0285058e231845d01a904ae53c8a7f057601640a882fb02560274231811e82473a0c49286c11b4632041dd862709ba3afc0914161818629e453f82bb044e222402c80190cbe049c231841108b21184097891b124a07ac121815f84fa09c20a8ca7f044e0a9a0a6c011002a0c42096c43d0259050e06a8625025b0b7c1624111887a10ec16240bd807229e4543848b14fe089c18a82bb0bb6065416c8307061201e43da40b38b7a024422582c907ed021624580590c0e10f422e82c50f861efc02382b1017900e604282b91b461ac45fc82630762042c00580190df622244a589170d8232043e78cdf0a3a00e4248848b150e18d42918afb1a221d841dd8503150a0f7474c8e3308fe382474181e11d7e1d2c05983cd0a563baa059ca850072122c54383dd1d323a0c0428e3308fe382415c8da30d622fe413183b10216002c00c86fb1112252c48b86c119021f3c66f851d092218d429184811a221d841dd85270a0607843a58dab0c3214b429781b30a823afc1a081610f1206bc70a8df31c5637f41688e110cda389c75283611d6e3a341574039810a1ac45fc82630762042c00580190df622244a589170d8232043e78cdf0a3a0ae46d18e3308fe38242408d11064e02cc01c850b0d260f3453f8ce70c6a3bac37987610e960eec6d585270c320d8c75f834102d100e6240808500321bec444894b122e1b0435882b91b462fe413183b10216002c64087cf19be147468883270c6a1d841dd85271c6611fc7048ebf00720f34246836302861d2c6d58619068205a47754039810a252c37d8889122e247c00c86c10166140c75f848100722a1435882b90aa618bc53f81510142368c5fc82630762042c0058c810f9e337c28e8d11064e18d43b083bb0a4e0f742fe8603124e0444719847f1c123a0c0a68dd90a5a14bc0d9816102c6161c7758185025a26ac1748a4d14863a6434283bf076a050c12e874b0ab604746f988c10b7a22fc18f865b02be0b220b1c47f010a38cc44486fb12960ae46d186b117f2098c48b80190d82320405985031d7e1f3c68883b10216337c31a87610776002c28e83270902149c0a68dd91d063824296852f036605840f0874b1b560d040d78df302d23baa096cd110f9e11fc704838b02c626b40a18e990e9615046d5846b068204b20b0ceeb150a0f7468887cf1c123a0c2be86cf02861d2c6d583410f12385471582d10cda150c235825b0a1a117c75b8ea502c23a620f0cce714fe1f3c54286f302861dcc51e85ed0d9e0b4c0c141af918222fc3274161935226941c541518572368c3588bf904c60ec4085800b19021f3c66f851d1a220c9c31a87610776149c37d88891296245c1b283cd06c622241b2848d0df6252c48b83cd0572368c68886b117f2098c64087cf0762042c66f86350ec20eec719847f1c12050c75f874b1b5618641a081691dd5050e67384dd0be60e3a059c0850572368c3588bf904c60ec4085800b00321bec444894b122e1b0464087cf19be147468883270aa618bc0888e3308fe38247418a85150e3a6c059850b0d92334466c8cf5065e1d841dd8a7f19ce0c542ed81950de60c34183874b11c20f841e68653017207142548eeb0e7a3afc08e40b3950e021415c80190df622244a589170aa618bc06a8111150a29fc18a82c10bb60654186830707c2194c05c8685038a02842cd84a90946238436880f3115622b4327816502a100e604282b91b461ac45fc82630762042c00580190df622244a589170d8232043e78cdf0a3a00e431a8523090234443b083bb0a4e0dcc0df863114fe339c0598365014209fc01d81111c6611fc7048e831dd61cdc34f8df306c614bc0d98db704be07d415e81f70576303207bca4d0d8502ce15c8da30d622fe413183b10216002c3e78cdf0a3a148c37d88891296245c24088ab079a) (ReplayFast.packedGroup 6 0x85c0af80631516131454484f5011e0aec53f408f86ae0d742aa8a7f011e100c05a864b02aa11840e8408f811e16542c2814e80c7057c031809d14fd018e54485f5195232ac088815f03e207bc0f681bf00c6008408f8a7705aa0da43388497151505863008a7e823f2a04377857b045229fc1f0827480c72a2465481ef03e2057c6558217098215541ae835702c2018c02e84030c96118408f4161837e070454582c9011f16f404783f682bf32a46558111056505562ec823e82a72a240df849909e9054604382ac828b0c1c18a41439c2e14e40d9854108d6096c286845f02833adc752866d05a204f63bd8e2c826b06d4262413393c22a12098c42909d1026627982db09b2024c04c83ec825f23cc47b8a96825b2104271412b81ee1d2a094c2bb0d6d02c61a180a78f820fbc05880a7072d049e1d286b8824b0d2c2634123866a187a07dc08701f504762e8828305122a52035c06b1515046e53e8059048d01de1d88a7d192e327c03b4111842629f207bc2630762327c3af86cc81af3adc065c45f0a2902f621c82c481771ef425340b394fe088c1f08300815705f41a680ca81471b1425340998886184a044c00d059202242654095995232ac53e85f5030d021623183228107118c22e85b080130cd4004406b8bb60c7a033c3b90da500fe1c88099071900ee40487a480731bbc2bd4033838a00fa017c0bf006100a60c4808280130024545401986c614ba004c0190bfa180c303800914ee1bbc4448929122e19441d1839d073e1ac453c8059058e2bec5428a7f005e00a415d82b30236067c1b78a790576016453b86ef12520b1c4048a850cce13cc08a844d0c3e10dc159842d00d100be53f8a790576089c0a7809d0baa047c09a8a94803329fc113800914ee202454286ef1252006453c8059058e0aec32a86e507420e8c1cd830d07c202e4543811b005e124424b80330c7e08cc216807904f2027c2be868504ea0ba401c4033892229fc53c82bb00b2089c1f080b9150e046c4448a7712522a1413d836f0cce13cc2d384db0eb61134049811f030202841f581510ade00cc1d3402f94fe006453c82bb044e002453b86ef12520b1c32a839b07420f8405c8a8700b21b9418683a31112202454287bf0f86011c13c803b033e09ec0a982b30cc211340178586806705dc129402f8d521a0a00cc889001229dc49486ef14fe202454280190e4a1ac44a5858b00ce1ecc0178491092e1264019855b13ba276c4eb863f046610b421d807904da206c40e871d02520924218841906ca024c0924067801229dc37786b1101229fc1138019150e122c2af8293032a176c13681c505ae1eda017c00914ee1ac453f822710122a1400c87bf0f86011c01785ab029a18c416f829b037205541748661034a161a019c27b05ba29fc1138a850bce0bec17486c7030608dc423843b00660b7a01dca7f044e0f8405c8a8705ba0dbc0ce818107d60c3c174865c805f09ec16e85e705f60ba4363802e8073065c26f402f89da10a410f400980fa00e40048a7914fe118c02c82bb0cbe195404e806a8013019c01c8a7914fe0aec444873b00b200640048afb092e126420984f9007619c404f8323122e049c32f80a30aa604bc098846103d500260338a7f04fe00e460781050762042c0058ce70a3e29e415d8227150a02f41ee8d111112183c02c847f1c123a0c00c80090c0e17f47198323122e06a46d185530d822fe41938c810c4e1f3c26e8cdf0c6a1b5c3a583bb005e23b41e688ab115a18b403581411d7e021405081f51d3204747754085950a0f7423f8e091d0618ec775811d1d32080c4d5864e805f17f43018a7914fe0aec11380590256028432f80a308b207ac06b8277027a00bc342818f0ce2160417e4009807229e453f82bb044e016400480a10cbe028c22c8461010a0a840978277059e04f40f68372801300e460781050762042c0238c810f9e337c31a8a7f04fe002c673851f14f234443b0829700ce02f4444860f090204ac476809514f20aec113805908ba030411c811103ce18ec2a3812f05d21cdc0048448812b38cc19189170352368c1e688ab17f20eec05586270a4e3344379836308e61d2c37a8dab08da18643ae83cd08fe38247758ebf02d101f62fe803a80d729fc15d8227035d019e033803914f229fc15d80bd11120164542801901862414480806b0c062bec2fe807d0142197c09380a3016611640978133005e108431081a30c9a050412e88e30c3e277404a887510fa2934521876909a21b0c25b407d817a00e453c8a7f11121cec02c812b0166027c07b803914f229fc059809f00d617f457d8603017a1bfc54287010b0e0aec06186b700ce241411388890e76016400c819b02fa01f41cf839d0566048c53f822705660e0c05d83ea82470fac2ea873880fb1e0c542861f00fa156c4ee825c81ef198c000824702f902ee2c082e0816701ac2fe8afb0c0602f401c8a790dfe2a14380858700ce24140618a7f0576222402c80190cbe049c0518459025e1884210814104ba19344ee80950c3e01f2035c0bd007229e437f8a850e02161c0338901120a030c53f82bb044e222439d8059003200ec03580a10cbe049c22c8461025e04cc051802f0c42108404281a30282097420989dd012a21d443e852104661e0c3b4807d09a212dc12580f711c5))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2a122c24519b90ed61228cde80170914005410b821633721d9c10b19bd0ec6085800a8753189c23843a78c4e11ca1d2c62719b5098e131846e865b098c1d84105820a11ba031c06314f10b4e1968a7e804f009c53e40f781ee0b4a07fc0ff150903ee0e184ae8027004c07d434d869a2a2a129caef04a502ce00b80b287470e8c540436b86d629f21ccca39096509de06e827686d30da453b42e3863e2a2a03bc94b05c5019e0338bf904c60ec40858d1100ee29f41a08a8a80ef32043e78076871f19d403d438990d608fe44c823e80cf1bbc1c58da300ce344403b8c97048901de1c4839880cf0e940e5880500ee04146068067071e1eec1d387bb0fd61cbc2cc8674874f09b43c28674871f201426a83a30f0619d2033c077020a3034402838f0f7a1eec4a58066871f135c1c7872b0b6d0e3e40284d509ae0e3c3c1873100cd0e96607810500ed0e8e3758656855f29ec40182ae87331b541cc876087371d8436a439999be18d21c7cc0d020a01da1c6c10507610e2e68883270716325c122430194fe339c13f8300850f0a2c00e86cf050d0e2e6738a7f001609fc28f43898016337c28e4385848a33440058cdd0a39063e004818e85af24bc37782d68707139453d40898022022215fc87710fe246a0c4c18902f9074615f846103a104ee2a4813b08ea07f21bfc54d0c45086e0e2859a809b29f410d8a7d05760132020c043008212da115c22b151509e66fa854d04f103ee53b80c701f5051e53b866b028d0df6216831686ef10b4262436f9d5a3abc4e88513053629ec2f48a7c869f16f418f433d867a36dc2824315869e2a0a187ca7d00b20c3a184ca8905de0dca015ca8706120c52012c02b004a07ea1b6ca770d5a0c6a1b5c05905f10da6304841e86cf0544209435f8012054c1648a8286bb29ec06f80db13ba199413a418d89de0634159839686b7156c2ac8a8514f620542df42f19d7e2a2454582271dd60bc42e1422b891608aa1accdb7090214a206bc66d01ad0d5e03083570ada09c21abc06500be0fca1aaca7f0bb6106a1a7c44b03110d36444889f150616f418f43478c0e245a18fc43f15f60c7a1a0ca8903be2bec09143378dd22a220f3c1e703450cbe53d8661086d0cb653e8a8705820c540548026825f04bc70e432b95060f0c2b243218a4a36dc6e143198bae0932147c263051d0c4e0ca81dc86232a242ac84c6861f29f40ca8646861b0eec2948dc306c61d3216cca85108a26ec0b84173993e1d7a0b8c2d9150905b60b9816d02e22a5a185c6ab150904de2228459026e0fec23b430199e63422110ca3d04410a6e367829a84671acc38c41df95120cd4119418b83be29e2024c20d0999009e53f8195004e02e40fa804903150ae615c8a7a85c72274171422b9516176c11542fd8d3a2a2a172c2e506090bde26982bc841b08343d78a7a852705fc1dc829285d738741fe8e1e83ab32040ea8c8285d31194120408b8736022a0c4ca83012216f40c442e19c3a101c1ca83d5033e121216cc4b5163212fa16bc915165a244a169c2f704fe1402047c08f09f904be0978e1e850f0a1c23a8324859f29ec2c982c793ba1dcc3144215842a2a52162c6a709b508b6124822c82d329ec3c18168857b1a9c2c642b98cd612da023c33514fa011c3df8a7a8563080c2e68372807300e454042af8ee609d206bcea50a86035a045c2ed06f9014e53e81c100a6022a155ca810df6166a153ce9909de3a6a07fc13301fd09de06d83b904ed0a86544834306e5095e1138256853717b436f809483b70e5400181a28317076c0c58180826b156c09a8a7a852b156c1eb42938cea08fa01ac34f00690a2624c82de85071564020847884fb0ef4303813084df0284137427b8012011c53d41419bfa385c29c81b30a82050428842798e2a38a213bc7850b2109d653d8593096d09ce54483490c610996544823304bf002453d425388760e12126c3bd0179092e30d8a7c8493011416d4231845e08c41a141b789aa135c53e81c500b2077421681b714f5091e1558a4f150d052613f8a7e827f052409f81c6848b0914654810b0c2a320c6408ad91955090e5418a77089624fa11dca77008608ea088c11114f902ce00980b2836306c453e422d86ee29da07bc29501ed02ae03c80aa82570a54095408b811629f2094c12914f102261168088847f2574096414d829a2a22014c02914f900ee01d8a80847b1e9c540423384662a22023c335008d069e22781a684731e64545414b82962a1211bc707151108ae545835f09d502d605a8a8082a30f0c0a8412382462a220e3c1c714f108961a3856884471ea4540421f844a1c820d1c1a31c39007600e80170129007e011801f0129083e0e2826a840f0aec322857681471a84051420395120dcc56b84c083ef08a421484aa83e30a7c7138e2908fe37d428b418983122a0a0f5c079070902be0578a8083cf067c1ca41e18afa12fa0edc201004e09920e4ca810b2602ba0d7c4f708ce08f20d6c0eb0335069611a83ec8347387c20381ac833729e421281830d8e12820c7c1b514f5062617383ec830f0d1434d4177846a193a0b4ca7b0ece18a20b1c207042e07220afca830b7a0ef41f6414594fe089c0ed411f828a2a1a088c1ff0402014418540278402009c0ee40b584da2c74127408f832e0772031cca91956) (ReplayFast.packedGroup 6 0x325c1bf838d193e017c0e2880500b6181c2fe86031c6634447758039047a36dc1a0848105f20cd40278a7b0c9a2a0c6fa8e830ee604cc2a581af02de05d664b800b076a1474193852906c614bc0d98a7f03260c5c3b08a871d321b741ee82b882df387470f81e7080a0ff410a408f8eae0ada019ca89007200ca031ce991dd63a0c6db84810a5237d41b18a831d7e368c53f81930ec21b7439a8e150a7206cc2e182d11c56387413f8df51dd63afc67381930ec20eec1b186dd0e6a38540a085390eba06cc6df82f11b560b441fa8e2b19de387c203875708020252019ca8b03be08cc543806315120cec54281c500b629ec3b9826b001218fc0478a8309ea00cc21a83bd092e0c440648a790e5a1ca415e8a7f02b20c0c123832882b329ec2c981f280c72a2c0ef806304662a1c5428a89038a016c047c899113a29ec2c987730c7e023c315867480c7077c54484f51d0612445428233150e3bac0d48df502b20f7474c86ef1c663afc6d1837f192e0e3464f805f100a29ec64087730f1a36dc240863f035e018c48b89111262248c079824108ca11a443988250efa21540ae81d9097e05bc0b581750b2e206c688822080c72a2419a84811b6e38cc75f8da31c12325c1bf838d193e017c1da800b038a016c231872d0ca200b4031840705161d5c68881e2835f043c08384ba83532a2400481df14f50566377880515061acc4948a3d1112042416687710fb6056437786b1035205e60bc81ae86ff303c3978c0c831b0f1c0c6415f846a057a162c66b058a0722110ca8707ba3a6464b800b076a1474193852919ce064c27b876102b2146436e8cfd0eae0f1467783f51b5636fc3ae83c9044205066fa814086ef29ec3358805023a2a144ee835d059e12ec2c38841021e078208cc11914f50946240876484672a24245825082331dcc08c41098212041c11942b98a821cd415c429589220a521b0c2bd04bd0d5670b820e85d30ba4339433992be13f2188c95f070107e606e80df03f10bfe53f8ce704fe1db2161c4810e6903d613f80f48573385433780ca856f33bc143c27f07e9035e70a85331c5606cc16880d6816f334405b420f8a9a083c716829f0522035a13cc0910b8109c62a4809484d72a241a2814c84c736ac1df4233900a08ca12fc17f0cea21542c1424f800229f45fc8bf70e7619d43448a830236090e0a8817c84631bd414381e4845f36b4236420f86fe09e20f5cdfd1bfe1ccc6fa89251b45076e303891083772a243268afb06ed06e61a58345122906de0e18a7c83431b8c2bd8a7c831b0f346db8dbe824f2a143b98a3913b60c2a08ec7731509046653d89dd057101de1318717192e0a3a025c04b00ed045e214843e81ab17542ec8620816f1c7c1fa83b704fe0f4203bc36103b6389a032ca79181a096414e405f8ebe185c082403b8ea6185c1d3401194fe00445448a8b0076089c115403b8022124401d8373150629f4544818f150100ee19a8a88802301dc545803b0b0e29fc0088a89030a017c5408491009e29f202fca830662046c0be401194fe00ec2c38a810922017c5448a8b002206141eb405f9506013c53e405587720b5a027ca890246097a01dca7f1516089c5458a8900aa028403b8199022e25744af81b91502198c06a824f038a06dc2ed81a10232180c2fe849104d609c427780b700ca017c53b803b14f606ec02782c90d122a0a032ca8b1512015403b895d12be2a043318199022e0354050824f034207142ed826b09de0b8c301812680bf13bc1cb818d073e0e7402f80650239049e15b8396816f2a2454580a10332045c5408663049e068426385db038a09c430185fd072e02dc09341b7845e0d520d0c1c5068629fc118835481ab0664544807701aa0d0c08d8a7e81ab015408b895d12be2a04331807701aa1f9453e81b7032a29fa06ac055022e25744af8a810cc612442cd867d14f501de4d689ab14f2035403b858681ab29e454581eb037225744af860b00aa124458781a110da035433f8a8315120d3c53f41a195162a045878a89066a068429a82ff150629fc19883d500f229f20d0ca89066a2a2c30185fd030a036c540860b01420c442638a7b0a96164c53e800915060cc453f85db0ac6065413781f5041e125413680b50e8e202c40487cd0d720d3416181a104860d1a0f5ca8915160ce419a81ea86732a0424883db067107ae00a8011151207ac53e43db95120cd40c28a891516080c53d8a7d06be08e453f4339830a2a04545817d14fa2a2419c826506622a0a0dcca89068a06e21e9ca7b13ba0f4a0dcca891516181c2488373037210ec53e41b995122a2c303849114fe176c0dc41f98c7220240fc405580aa29fa1ebc2c9069d0f561e1834e80ab0f5453d8a8100aa2a240048a7c87ab2a2424883350c3e29f217fca890b8a063c53e4127824e0bfa15bc5db073e0e7415b40559516089c1ea889f135626b45458a8311b2252c53c85db15120f041e1846300aa194c19a804e83270ecc31a4055832613bc1a1805502f90f565448a8315160d3e2ed8227069d0f4e33282ae87a333943a943cf94fe339c13f8cef0f1504160828717192e1e321cdc3b10766147431a839a811f257c04741bd871a06f21e6cddb0e350f2e6ed852c879337643c443218bc20c821e3c5e11b890eee1dd8320877f0eec6e243b79a0e)) (q (ReplayFast.packedGroup 6 0x1244ee8134809329fc53b8a83068a10e40798a8700b609ac02480db01be06141e981b5028e13140ff8497039e074c165404995060ef405e8a790df6012417787bb0f7a0a4a024c26b15060ef405e8a790df60d1402d84c506e6124409682d909a601241a283bd092e031c306845b08ae155c00581fe809329ec07888030ee6086c0d781ff03ba065c188825f0cea1a642c681830afa1f6402440f3951203cc53f822a81e72a0c245827a81e32a0c21c8a7b13ba1dcc1fc809102bd02f61a280bc811b023409e8a88811b29fc5418007011a08a41158a88811b1bbc00380251512127411940078dde0234003802501e62a2407d880504da135c07887bb0f7a0ee408140fb8c0e2a2a079ca89011a063c0038a8702110236545808d01e6181c54440ab867a37f202fcc9f00bd023654580f3150603ec3de808d057a29e2046c6e70d4e1ef40cc8007004a2014544826b093a061c18c82a1125e023426d80450155056e7418e09064a0e541fa852f0f3a0b0c39340fb800e2a1c07d87bb07722a1411f82cf06822a2a07dc805000e2a140128a87151203ec079834506e6124409682cf06822a2a096c86b113204b2079c007004a201437782d701e621ac26984d681cf039c0748588811f339c0478a7e82b30e9430b8756810730340828a7904b20a34038c38d032600cc2f48c81074a0f3a037c19307361d84186400b8b66082c2ea843e800f2a2c003833302ea001c545800b0c0e2a22005c007086a2a2c1de833302b2325c0788ce714fe3bac74c8a87004a201402d8a891d7e09ac0ef8265036e011c5428e8314f632046fa8491092e131419b81ff07ba1dcc30a80c90aaa152c0d78c9f14f2303402f83b30c6a056c2408db7192e002c30a8333086a0ef40648c0d193e017c1d9851d1b46148c294836314f209640ff86ef100a067407580830722033c01f802d1a220e741598bf70b4a0a6c15a87610ad601bc03880f703ca03542d6831d0be200e43b581eb1c3e05a20adc15b09a60af42c9417595062a24303826482d314cc1aa415b950a15f42d184bf085208d441e80610306067c10682b306b601141ba4159804a1bbc05a400795162a24003815915f6013a0acca89000e04f619a826482331cec1b34007800e29fa065c57d0b45001e54483350682320430a8a8314f6047475f8e091a2212046db8df50dde38cc6d18a87004a201402d813d03fe056407881bb0f0619d409985550a9606bc5428e8302b61ef42698eeb0b0e001c301816f0196185464b8c9f00be01dc6078c0d1296093a065c175057629e44a586770b6205740f040079dd60cd41a08a7b03763a0c542854b0aaa04cc3c1867503fe04746408ebf1c1212046db86ef1c66368c54380470196161408c8855150a252c340891702ba24c449181d9097e26ec0b589b70afa1094526800709c1046653c82bb0c2a37d45418a79181e0744082816f02e9032e5438a8507ba325c30a8e330232303c606894b049e032a0adc025100a1bbc26b41598dde009405a413d8dde20140db826c819701dc14780ca82332a1c54283dd0c2a1e3408280cb8736018a019c757079d009602d81c5006608a43dd87bd14fe2a240658191062e070408c802507720b5a012c05b038a00cc1148a7f1512032c54585db032a1dfc0fd80b900de0c5c0da8a7b032a0024159833515060e4c11583070a6a0604012837a82332a2c245860705f9032e40280cb00661fac5458a8506820462065ca890196002453d83411515032e2408da3006634441bf838d192e327c02f81930ec236dc36e8df50e6a2a0c5438a8507ba0e6c1dd83c5038a016c5448a7f09120cd47758a8b19ce1fac3de87bb045220147048e150a723afc1a08a7b190214fc08e80cb1c66181c1de843502b2032453c881d1036096409e801d003e056c14d8181137616f43eb85ab00c212440bb40cb868232043c68ebf1c2a14e46fa8e99071a327c02f8e830366050c2a08dfd019617c475b82871d4a33bc336875705a2007400f81a31c55056e19a864301160114320413d9d061e346fa8a831d322a1c775875719de0a1c2f88dfd027a384410782910ed6170c0f2829f17ee389c70e8e1f03ce23cc47b862f046a0f7c09384e90922165a0acca7b0002125c3e18158829733bc1434147868a080a02acdf50e6900ce0198a8b1512051c58a872d00aa181c57d81a105ae0c8c37683d90cea17ec1a0816880ab2a2c1a08a8900aa0d140e2805b028e29fc019880514f62a1408c80f105620df43c1849106c22a1a02ac1470e5a2a2c0198341162a24bc15e8a89034206e402a833702d1051e5458341028d042649786ef150a04244248a3d11121a5416e868b052a052a0a3ca89151600cc0e2805b14f608543778221151229ec0048a83006619ac53c8a8b100a1bbc0ad8345049a24bc26d81470d4e0dda0adca7b0dde00cc3358805150a04644ee877301e21e0c0d784bb0cea056c0bc832284432a1c2458221068a0c22110ca8714f62a2c01982410442157a120c033100a0464542422186960b5a10ac8050c0e0b5c11e83a30dde24bc43587830cea164c16283230b6e118c3d141a582e210a40d240c3818613520f9c3a519dd078e21a8333019106a63ce82c2831b38742028e1e807336ac0c64033951200cc01c8afb151500e65458033150a3afc5448da31c12) (q (ReplayFast.packedGroup 6 0xe3c33a86630646118c32f809d012d00be53d8a8900122a0c53f815102360d0c02c8803006e1dcc1ae805b0712134c10389dd070612dc0618029008600bc20982c902fa0b9416a8069071e19d43318085024101ae53c86fb00f622740e4406980b200a40618339032e013411181290301016e53d8a8900122a0c01b88030ee60d7453f805b14f20e3c3c187bb044500be02c81c1069200ba02dca8700a6016a031ca7b0cd216e202dc11b02a200aa01bc0371511010653f81950bf100ae5438209005605f201bca8b068200dc53f403d8266131a01bca7b006e2a1c245803d001200ac541815100f20c3a01eca8b068200dc543848b066a29e437d894b14f6200c3b98009150629fc19882c1023e00f453f85db032a002454183310896200c19a86fb038210b40df80790ac60b2411c831f0c0617f429a826d0b5a07143bf80b901da01cc324403d8082011c0dd87830f0a156c33a81db007a15dc269816502ba1f5c1fc404194fe29ec4018a8709161bec1368227038a0b4a01eca7f0626009c02b8562806f2a2c1a08037007a29fc5458a7b00122a0c198815100f20c3a01eca8b068200dc53f8a7b0ee6200c53c86fb12962a2c2458011066a00f43c18785085a157c326867502660d1c0ed8041038a15dc269885502ba05c409381d913462694385816b035e062a020c5db032a29ec0048a830662112c53c848b00220cd418b824b00b6015c2b1802703ea022c18380a1008613ec25184bb0a26206c40e87b9097a05b417d403d951629ec0048a8308961dcc40186fb066a00f42e2826d02661e1c0e280410116009a01eca8b091629ec0048a830bb60654198844b0ee6200c37d8011066a07040df80790ac60b2411c806b0c0617f429a826d0b5a190c0e2881b103a1dfc05c80ed06f2097401e8043008208d40c0843713b6275c109828100e613842648658806f2a2c1a0803700c601a2037c1a5097901a65458a7b00122a0c53f81510576046402c873b08960cd41b9811b00d20b240be82e7060a18bc0c0809d00c215d41ab4063806e1cec53d800915062a2c0df8a7f02a203ea01bcc81181a325c3c68a7b001237d42408da3071636dc2948363020a18541d9863501362a0c74c83351dd62a2c1ee8e331d7e00dc30185fd15f6131c688854b1d061d8436e8735028637f42f8808f19521b3c704816f01ad00de6408c0d192e1e3408283dd1c663a0c6888ebf14f600246fa84811b460e2c6db852906c6320430a83b30c6a2a0c2258e991dd62a2c3b086dd0e6a050403185f106be023c01b86cf1d7e36dc6fa8a831d32120419a8eeb1b46018c1708e0900dd026e53d80091bea368c1c58d11190230340828615076629e431a876107760d8c53f81c115062a2c0df82c9085a1bec2258e9909020cd477583dd1c6636dc36e8735016a089c64b81c50f1a3afc03185350c86026c2f88dfd02863a0a04dca7f011e03ec654801d012a07b404d816080c7382403140fb9506112c164818881f317640e840f38f0a06aa036c06d099103c62ab81a680eb0cb464f8075053a05640a540ef89c205ec2cb40ed81f20aca011c5ed0d9e03b200dc023004203ba00bc017003603ba016ca7f044e00b203ac07500ed03b635f8094819f24b41cc40bb8d8a1a8c05d402d805a02c6544833504c900b60168a89020e043c0ef833514f6200c3b981af086e06dc19b402d816200b40ef8a7b15122a0c53f822b1d0637d453b80671b6e1204294836302a62fe4640807707ba112c6d1832d1c12033c0db81c106be34440c987610dba1cd470a853901da125c298841302a2303407980631c66031c04080f1072a079c0cf8408819f3824058802d03be29ec5448a83066a29fc1158e991dd63a0c2408db71d7e2fe4640807707ba29dc2258df51b460cb402d8c97051e033c1de835f1c6600dc68882e100dd033e5448a8304560f740338bf9065a03ec54481ff066a13142aa854b09ea125c541822b1d0637d453b80671b6e1204294836302a62fe41968571018e033c209808108b605bc0c9852f1a2203c207dce331a22018a079cc970f1903b6544833514f6200c26080ed0c8103c62408db71d7e2a0c2258df51b461d8436e87351c2a38ac14880fb053e389c7088dfd0be2023c04a82ed04f103b607682e9047502c65448a87150629fc115402d805a2a22024c15919dd00b6016800903be29ea016c1df14f6200c4ee8773035e0d7453f8049150603cc5438a7700b600b402480f3150e3bac6db8bf903be320453d880313ba1dcc0d7835d00ee29fc7198df515060cb453b80b1037e06dc0e084b705923444673819307361d841ac836301e21244209812d05b23afc0cc815109a6097c60685cf0f2207cc0ad40f18ee627740988883061502c6024894b01e62a1c7758bf903be320453d880313ba1dcc64b828f035e0d7403b8a7f1c662a0c02d81ff09ea124416c8ebf1a22040c0788791093236dc6fa8bf9065a29dc2c2856f19ce064c1cd876106b20d8c0ad8cef0eae056414d8c0d043e02c2078c329113e01ea016ca7902a20aec08d83430212124424b8413025a0b64338807909a604a434881ff005a010c23182af0206227437f81830d8a03c2084c11b0212070434f410982360544150410394f6200c2f2820d03b21e0c25d8675057d03ee77585c281e31a8c2534049868a) (ReplayFast.packedGroup 6 0x21c08c41099b6e06a2061c291022901a62e582d10dfa03c4033825b00d215040d98481010902ae055802d0ec2382436e87350185026e01c85ef0b961d3c1688e110135030e2e582d10dfa042406185ef00d6043c0954117951213d4262833f0825026e31e809a822b15043cf8116821f0dbc087409b854a1dd404d8114823306cc1688541022f1bf408ac06b021f03c4033825a8213172c168804b1c2212043a7402b8056027e39a874f01ce021c04f409d9c123a0c54280871c220b44025c04b0dfa3ab4061809c820f1d44240874e81a30344545402180420a4a082c34b1221040e108818081f729ec33385b881e718f4079402f981e325c5fb8c81051e29ec0178a7c81e7023407840d78dfa03c2054ca770cce02a205cc5a106d1027e0d982d1013d02ae05083b4813f1bf404b809e81531d0c16d40999c1201c203ac5cb010e11fc07d407180e2021c70881f0808b0ccc21a8a77004602543a082ed008a022a032c0e30359014e0ae81708093339c03a8a7e808b011404c403b845e02aa017cce714fe2fdc0508a77011e035c03a402b9b6e17ba006cbf7065a29dc5438e9b151600ac53c8c0d04b2004c1d98a7f0c6a176c544848b020604143038a811a2238cc3718761073629f464b84e70582019405486b1129637d40068a85005e00ec1a783211c12227c1918da3007208bc07280ab010e384416882a51d06012a006ca89151600ac53c8a8714fe040c5408a7d1296122c16085db09ce02a40ca8c9714ee34446738259181a2fdc4028107023a0424640833506622a1402481e5003a1b3c14d809507c21b44006834f044e02e41378079113e014c0b384c70fae12e2024ca87151600ac53c8a7f1512041453b8a7d1d062a14704848117ee09646068013065a34441cd83b30c6a1d8464b806519ce012414383210c0e1ac46fa848b058238cc74d80ed0e6a03946db87510e9e021c70882d1054a012e37e854500d6096c03380f101e63abc2f5804b0bc504265458a89150e29f42458122820f2a2c5448a8714fa122c0918a7a820b040c5438a8b151229fc53e823302a607041eb409d81e201a404e410395022a0c5438a8b1512122c0278a7c813f03c4034809e820307042b140fd85fe1d4207dcdf50e9d0126009804881cf382407340a1865a028453e405f94fa0e3402f40f39d720402034ceb700d103c675b810081db36b41e3406b9d7e01aa042c3c50109039e1e5808481cb0d8c04240df878a14ba016c02d0e1901c63ae8dfe80a71b8c0e287f68087004c038402181be010a006c021001900ae5458a8914fe2a1c53e8041150e014c53e811b0055036e245827a805f334453e8bf7065a325c0508cd9181a01940174013802629f2052ca77102a19ac49780a481af007c2f6813a816f2fdc53b8a79181a09641d3402f816e17a401740d18b5a175417140a594ee1a9c05240cf858e29ea043c77b010d032653c894b0b6100ee6688a7f19ce09fc01d86f4805f3344640802f02920fd2032cbf700ca29da061c0970a8a0f7474d40c1876a18d205eca890a961312050c0a100ed02d60688457086500ee3a98271007502ce0d18219000500160028a848143185c0b9409d80ce096a001c16f0006027204fc0670509004e082861700250236746808c813b387470f81a3080a0ff409c409b8532150a04bc66d0a8502363368ea6810f385c71640859c2a14da039c3b10a3901be28d851c80d73bac23540699dd6143a033ceeb0a19018e22a806e80b709e4541404381b60f4a01bc6d9150100d61298a88801b003405940338dd603ca018c1f914ed00be1d4802d80ee0e92002c0051511004e0de875e80170d8c2994005805e00143038a8a800b001400481df14f50016545802f068a016c5418439006e124401a8a7914fe00b424b8499077a031c4a5842f0df6115c22d8031036a089407884130ac6002c04081d70142071c25181c50402044413480050506045c19b80e7084a11040094031806a29e40178a8308720d141de86fb006e125c24c80c71296016c016849114fe29ec40187730066033c1c489dd04ee07a426980670382015c0188043097609d40ff820d113a1a64031406794f629e420980670332207417a406794f61dcc40184971506124453c84130ac6066404381d70b2601bc0508157136e26e40344033806a30341c68a79006e125c0178499018e2a0c21c83bd1296016c0168c81020a064c53d877310063bac70486fb091637d42488a7f00ce12043d684130ac60664043808103ae02840e384a3192e207440d878d1b6e14a41b1806b1b460d14741855b13ae276c3218ebf025e0254688852f0066023c01c85f11bfa1e52035c06f137626f4212844101fa010c25d8275022a22642be813f06c9018e031818280d317dc0e3405b806e2a1c2458a8a806f09ec0178237151600bc53d877314fe2a0c13e83bd0676016c21e8037061608d413c405b8ab6130201bc02f14fe2a0c1de834f150d00d6545802f006e00d453f82bb0182016c24b84990512104c04f82ad068a117402c80e50191016e01b8203068a00ba01bc037001229ea01bc02f15062a2c1de80bc805b0234016402f805e0d04545402f951629ec01b88030ee60d7402d838900d629ec40180370ee60d7402d838909a629fc1038a8900122a0c02c815102360d0c01781c30f06)))) (q (q (ReplayFast.packedGroup 6 0x1cd43a7810e802338cc0154003951229ec0018a83001229f2001ca7b1512000c0048a7c800729fc6fa8a8515162a2401d8a7d14f62bec30185fd066a010c02c82bb002206dc326837d06d6152c0018e9915122a2c01d8e830042368c3038e331a22120470480d48023010c7418bf7065a320403b83b300e62a2c544803b1a2200846d18327001a29ec3038e3314ee1bbc402848104da08f431a87bd0ec20eec01480110b0e3a643308db70dba1cd401e8a77100a1c8c3ea82da807b00bc2f780e70e9e011a014cbf7065a320403b83b300e62a2c544803b1a2200846d1832714ee201437786350ec20eec11e87bb14fa010c15d80591d0600341ee86071c662bec53d8335090200a401d8a77100a1bbc11e87bb04da010c53d811d12961c8c40e881b008a276c4eb80610cc21f5416d4029805e098c01c8049007a014c19780291b6e17bc073874f0366018c20381a30d760274153804c80a73a0c5448a8b0c0e38cc24080af000236dc03c85ef0082039c3a78e99008d01265458a891a222fdc1968c8100ee0ecc31a8761007201cc19383bb1d0600341ee8a7b023a0cd42408113008a19446db83a10bde079c3a78062808f06cc04e4045801a044c2be804680872fdc1968c8100ee0ecc0398a8b151200ec68880211b460c9c64b828f14fa29ec08e8afb066a003453b8a79181a09640248043064200e404181b70f0a193401e811f151229dc3778a7912961e0c3c2867503b62014006808714f229dc3f58025057a01140298592810f0aac269815d01fe02340b84083951600ec53b8a7912963a0c0108da3001a0f7453d811d0dde2014240826d047a009440e881b0f7a011404385870c5636dc4ed89d7010502363e980a90af9021e5458a77047a1eec3778e830042368c00683dd14f60474240804713b6275c6db80838bde1d3c09780639512181c719808705a2002c0d9809700d6096c03380f1011a18f47048e1080c32a2c544800d14ee19d4057834703b6248c0ae84e0808f2a2c5448a7b14ee18ac0b88675015e05740ed403b94f62a2401d8a83001229f201dca7b151200ec0048a7c80772a1453f80211b4600ea010ca7b14ee033c3c1802080772a2c544833514fa053401d8a770dde011c24b81191c66122c74c800d150a0f747418c971bea2fdc1968c8100ee0ecc03984811a220c9c03080c1005e1d841908263013e36dc2f740619a222a2c544833514ee1bbc53d880500c6020c53e803b057629dc377804700b229ec544811d100a156c298806101f60be2041c1bb0faa1352031ca771a221bbc53e804709222a2c5428a89007629ec08e8805066a0034054857d00c206ec136881d0e46206c11682f3046a24c4491817113ae1382030ca8b14fa2a14006857d129600ec15d8a89066a053453b86ef008e125c08c8e3309163a64248805914f6156c29885a302e207740cb84c300c21e1433a867702ba1f5c15e817e80c329f454580f91512152c2aa82bb00b20be4001800d150a0f747418bf71902325c1478df514f60474052403b94f62a2401d800914f900ee53b86ef01322a2c5448a850916126424b8491007629dc53c8a7b0dde29f4003804500c20f0c164868100f2061431f817102ba134c15e83ac80c329ec5458a89150a122c53b8a7d000e01143778c97007638cc19a8083012602e4544849114f604742ad806100c60dc46d140b9898a1f542bd408394f62a2c5448a85091629dc53e8a7904b232045fb832d00ee0ecc606802d00e6020c14b8c97001a0f7474c8e83007638cc6fa84810636368c1dd8d110092098c04f8db70bdd026653e8047951629ec544811d066a053413982c9008d01860068a8b15122a141ee848b1d323a0c248855b0b4605c421482351a2229dc53c825919022fdc196807707663034016807301060a5c1dd8ce714fe37d453d8a8b09022a2402480ed03ca32a46558023042e0184194844502a900ee5458a7b023a29dc37783bd01322a2c5448a850916124421a83bd14ee29ec08e86ef14fa001c01d8093008a018c31f87d50af500ee53b8a7919022fdc53e8a8b0dde020c6738a7f151200345428497092210d453d8805066a0c6c054857d007606ec26284d500f21f5c32782350655026653e80479512011c53d8a77100a0cd400684c106122a143e187bd03ee18ac08985870195011653c894b14ee16a4377800d137a26ec2be8427084a199c40e80b8807729dc53c825919022fdc1968077076630340168073052e368c1dd8a8b15122a14006857d192e124421a83bd1bea29ec08e88050ab6168c25f8429046a0184022874901ee098c01c803b1a2208c201dcda31512003454283dd09163a647418df5090208bc01d80e7010e0a442a0806b04b6019c07886fd0ed60262090c0eb01d229dc212873e8147003453b895d12be161c2698675014503565fb832d190201dc1d98073064e00341ee86350ec20eec00c81b30a8201ac12d806701e21bf416885cb0e6a36dc36e40a597ee0cb46408077076601cc1938a891c12089c2aa855b14f629dc31a8761077600640d9854100d6096c03380f10dfa0b442e58039011e32a40118163029e055406a8136804329ec00680a50041047e4ae82f70b0d04065448233066204041154119877a078a032ca7701d2019208aca81000a29f2076c0ed0e6a08bc01d810f81ce) (ReplayFast.packedGroup 6 0x5600c81b3006a0b442e581a9008a017c0078c0c800b00c40018001005e0c046888761052e0d640048013150a004454383dd1d3229f45448db714fe38246fa8e83192e33447198057069207fc26281d5002a02fc606805f0f1a01143ce81a9000a01a46d18e1d1c3e101c01f848111f229ec010802301f900565448a7d0066004e5428011150e0f7474c8a7d000636dc004800114fe382413f802f0602339c6fa8e830062325c6688e3317ee028424085bb0f160a5c1ac834114f63204147802b0f3a06a401080690ea2387470f840711f2008c68882fe8023000c719800915062a04544800114fe37d46db802f060234443b085db044e0d3c1e083c3004a29e400b801119a2325c606805f008a368c2f7801305a23a0c2408031052e00b40d98a8500520f7404b8e090e9e38444a58027002900a60048a8300062a04544800114fe38242ed8227069e0f041e1802514f2005c2408df51b6e33446888c97181a017c0228da30bde1d3c7088e33005e0c043b0801100260b447418031052e00b40d98a851d36012a013ca81151200245418a7f069e0f0c53e83c100f206542ed8145113e089c11586030bfa122c70e8e1f05d606342008a95004e0aec53c86fb0a9600da007c00915062a240078028803f000c000802f060229fc13f8ce719a2325c02f85bb0f1600c414b8a891a22011419086030bfa3a640048a831c1237d47418a7d1c66368c09180ed007200b464086f503661e343a980351952007c16880b30b9500fe0048a8914fa06d42ac84c5022e0d4c1a8832a807700041518a7d044e07fc0e6820480132a0453e8a8900120d0453d402d8776098c02440139c12004a015ccd114fe339c13f803e803736dc008401780062a241a6807a8027120403a400b81220eac1d7801b002e002a008cda304a100160018e330bde1204010400395120d140028a7f0086181c0018001044e004c21c83bd065216f404885ab01a2176424c84970a62031c016860d002204340158a7d038201e401d808104ce09a400381fb00a20e1c03681808057000c0098001000a181c53f82270b56125c1de83290b7a095c130802b00f229f2009c00515022a0c0c78a7c800b0014541801314f900160028a7c805b000c154802c800b181c0018a7f077a001411380d1068a16ac24c8497018e004419485d9012216f403e80bd0219004e5408013001229ea021ca810006004c53d8043001229f201dc2df007605f2024ce09009100d674c8a87150a3a0c1ee80348093037c042847f00a9011e6fa8e0901c9011653f8ce701e900fe2dd803e80872a0c04885bd077a10e40064041981a1e3417f403f9a220fd201ec11b150605441a185bd014e0f04014400b87c2002c08640358a8200d201dc003018a01fa01ac0d70069005607980348023036406680b4801f003c00a8010806b00d40354037890e0414263402b8056000e0018a88806b019c12d403380ae124a018cc9714fa00141c2402f992e29f40028cd1048900b62ff85b4801b00341f8402b818a0222014ca7d02361cec121402594fa046c15d81b080030454000401394fa0d0454540038c0e000a008ca8305920c52006c0ad00b5001600280008017024415485c704a9001e10c8102800b001454040039512000c19d8007006a29f2003ca81000629f4544800715120d3c53f400781b62a0a001ca7d150202c47418a830b7a0ef45448a7f09d2125c24c811915060ef41a08bf7065a0004668810b060201bc6888761052e29fc13f8ce7181a29dc53c8259002616ec1fa83211c1237d474c800d150a0f7453d8c81016e1bd408480e51b6e12043a8810700ea384414880c305e2387470f840700e223e40118c970a0d0006540800114ee000c3568a8311d624a4444840d150900065458001068229f2000ca7f000629f40128a8915162a14000833102360aec02081b0800329dc3778003005229ec015800d07ba29dc377800301d2038c0758a7d000e004474c8a891516000457d804f1bea29ec1b68da300521ab4402800b0e820b6c33080a3039219d45458a89023a000c53b86ef100a00342d2894b024224c449181db103a206c0ae80ee801703a40718395151234445fb832d190201dc1d98073064e18d43b083bb090236dc36e87350016181c719802f1c12026a012c0eb01c603a453b86ef01920094008402b81ba03840e44001951600041a08a7c802329dc53c894b0335000653f8bf7065a320403b83b300e6000c53d836d1b4634441938a7701d603a40fe88050dde000464b828f14fa02c46fa8a8b1d06003454283dd02023a6401585530022303c0168761077638cc0718395090236dc36e8735001606cc055401197ee0cb41d980731b4634441938a770d5a0674544833509021d04124863501161d8404a83bb011e098c008402b801a29f454283dd1d0602c46fa8a89192e00045fb832d190201dc1d98073000629ec1b68da31a220c9c53b86ef005203ac07481fd0d5a06744028335090216940188a79181e072402c802d113236dc3b089170a521b742318011007e0254095400194f629f453b86ef000600a45458a89066a05340008025000e157c01b4029913a02ea000c00314ee1bbc545802911fe240c0328033000100a653b80030d5a1bbc4028a8b0b4a00c453c80018392000408c400380062a2c1a08a7c8043)) (q (ReplayFast.packedGroup 3 0x89c01783010b7a3a0c0188e33000a17f457d86031a221d8414b8359000e000c000802f06021d840098011150e29f45408a891b6e002453f8df5192e2a1466881a9003601141c481cb0142017c4ee8bf9181e3034404866b05ae01ec02c803d024a21b444e86750076034a003c047036600d416885cb1c3a387c20382eb031a1004086800b000e04440ff81c50576014453c8c0d03ce1bec4a5801f0952234c1914005802600446db80090006000453f8e09005e0c046fa8e830062325c6688e331a221d8414b8359002a002454182eb14fe2a240048a83000200142b385d90baa004c04882270b7a0cd403e80bd0219) (q (ReplayFast.packedGroup 2 0x40048a830b7a29fc1138013151229f400281c1037e0b2417185d901a2002c018802f060234443b0829706b206d46408615150a004454383dd1d3236dc6fa8e83192e33447198173008a1e740108751001e0102003c05d02c100160048a83000600040098091150a004454383dd14fa2a045448a7f1c12) (ReplayFast.packedGroup 1 0x2a2c0048a830026024453f82270b7a2a2453e8005038206fc16482e301a217640008ca91956007410e81ef03da085c223800d07e2001c04a40018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040400088040000040400000000000000040100040a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040400088040000040400000000000000040100040a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040400088040000040400000000000000040100040a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 100, 110, 174, 182, 206, 215, 219, 234, 242, 250] 0x4040400088040000040400000000000000040100040a0000420000000000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j8.mp hpred)
