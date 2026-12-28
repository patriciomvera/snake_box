import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6789f)) (.fork (leaf 0x104a07) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd9dac248)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbbd702de)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc7e881)) (.fork (leaf 0x1622a452889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12c828)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x128820)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcad8e240)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x145683286))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc357f2fc)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x6604c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101f7)) (.fork (leaf 0x1171a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xeb5cf252)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ba2744a81d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd259d338)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x106605262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x18622c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda19431845) (leaf 0xdcdb224a)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbfd782ee)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12d8aa)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe7dc8250)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xced96242)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x420740c815)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff260)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f821) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12789e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d638c658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc758723e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2944682d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12f8ae)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16224446889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xeedd63aa)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd5da4346)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021e434859) (leaf 0x10960b414)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdbdb024a)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbdd742e6)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023f460881)) (.fork (leaf 0x1d22e454889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xf4de2258)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da39462865)) (.fork (leaf 0x10e18d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de3ac678cb)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe65c5388)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121892)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1025fd260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19623445883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe05b9370)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11f80e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x73066)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xfc5f13e0)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb4d62234)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e4748d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd45a1246)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2d452895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x106a0b) (leaf 0x132834)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12681c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2644b893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11e80c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xf8dea25a)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10f1a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe95cb252)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17626c4581b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd0d9a244)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1318b2)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba354668c5)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x120810)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023f4768bd)) (.fork (leaf 0x15229c52889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf0dda256)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2844f897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x10a60d418)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x20238440861)) (.fork (leaf 0x16e29c4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12589a)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbcd722e2)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22a452889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf3de0258)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3b472865)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1111f5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe5dc4250)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcbd9031e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1308b0)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45b899) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdfdb836e)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc4581300)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x6d05a)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11018f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x102151) (leaf 0x11a804)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12a8a4)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1181ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123816)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x620bc1682b)) (.fork (leaf 0x1722d452895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x107607262)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18624c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdd5b324a)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc0d7a2f2)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xf7de825a)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x129822)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x122814)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x103e00260)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc7d8830e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2b44682d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f47a8ed)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x148860))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12b8a6)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1be2844f89b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x124818)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xda19426845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c416)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdc5b124a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x128649276))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11d88a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xf5de4258)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11218d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe6dc638a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcdd94242)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x19626c45883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da394568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba372)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc658523e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb5d64234)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xee5d5254)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd55a3246)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x108e0a264)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19224444809) (leaf 0x110619430))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdedb624c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc2d7e23c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5b036)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c718c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x138840))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1131a5) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xea5cd252)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744681d) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd1d9c244)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c457831) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x105e04262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x115623444))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1141b9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe3dc037e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc9d8c240)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb9d6c236)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf1ddc256)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd8daa248)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba16c2684b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e41a)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc53897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d88f) (leaf 0x142854))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12581a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbc5712e0)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12c8a8)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239452865)) (.fork (leaf 0x19a2744680d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1c629c51883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1288a0)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcb58f240)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130830)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc54839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdfdb824c)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc3d802fe)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61d439833) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xb355f2bc)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x112a23)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x12a824)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd2d9e33a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x106e06262)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202384688a1)) (.fork (leaf 0x14624c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdcdb2362)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc05792f0)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x87)) (.fork (leaf 0x1762b45588b) (leaf 0x14a864))) (.fork (.fork (leaf 0x10a16f) (leaf 0xf75e725a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3ac728e3)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe7dc838e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d81b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xcf597242)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1035ff3fc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1422644b889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc758730c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f45682d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12b826)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d88f) (leaf 0x141852))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd65a5348)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8d9)) (.fork (leaf 0x2022043f861) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdbdb035e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11d80a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c460881)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac556))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf55e3258)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da39452865)) (.fork (leaf 0x10f18d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b235c6a8d3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcd593242)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x15623c45883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11f88e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x79072)) (.fork (leaf 0x1da2b45582d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14224447889) (leaf 0x139842))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb5563234)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xeddd4254)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd4da2246)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1328b4)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x15224444809) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12689c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11e88c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x5a034)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xf95eb25a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb155b2b4)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1111a5) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe9dcc252)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd159b244)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x105603262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2b44688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da394668c5)) (.fork (leaf 0x1101b9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xe3dc024e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644a889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x120890)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf15db256)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd85a9248)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e264)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3785f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdb5af24a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbd5732e4)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf45e1258)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394628a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1da3ac668cb)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe65c5250)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x121812)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x101dfc260)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc4d82302)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x72064)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xfbdf03de)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11318f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x109151) (leaf 0xb4561234)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xecdd2254)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x123896)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x10760740c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdd5b3364)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc157b2f4)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4f01e)) (.fork (leaf 0x1762bc558a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xf85e925a)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1298a2)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122894)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc8589310)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xfedf63ea)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f4768dd)) (.fork (leaf 0x1101a7) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xf05d9256)) (leaf 0x10d1d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x124898)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xea1942a845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 6 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdc5b1360)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbf57723a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x85)) (.fork (leaf 0x1762b4558a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12d82a)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11518d) (leaf 0x13783e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xe75c738c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xce595242)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c71863)) (.fork (leaf 0x1962ac45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12781e)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x114197) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc6d8623e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x12f82e)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x14224446889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb6565234)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xee5d53a8)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x10960b264)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15226444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdf5b724c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc357f23c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xfadee25c)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb255d2b8)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1161a5) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xeadce252)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1da3946686d)) (.fork (leaf 0x13a2544681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c336)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xda19416825)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2744888d) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3945a875)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe45c124e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xca58d240)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xba56d236)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf25dd256)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd95ab248)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x102a03) (leaf 0x133836)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52410144198ee2080a0acc1591331059e0b38187040d105e2728a2509c5105636489a888271b0439b4411982a066c60b43ed87da268a207c3bf135501be0378497134510364cc856b0b89102e106854b0b221512203c295052208120a9c1531331101639d8a410e7d1006496893104e10fce418883304050fc6274899487d71f141f543ef934a0b6416043ed83ca1e9c1f5c7c9040d0f962768994876715ac419854487630f8c1dd43af8d5a220c42843ab8ece1dac101439f85b226520f2c9a30f4607943d3439d934226541cd82e50402071c110439b932a0b941ccc069018d0e5e4d282ca872b092c1288204870338d472242b9857231da1bbc2b918e90d9e15c8c7286c70ae46384361857231ba10ec21d17190d7e10e8b8a86b708745c44359843a2e1a1a9c21d170908ce1198b7e86a308cc5be434d84662dea1a5c23316f10d061198b76847f08fc5b0433f847e2d7a19dc23f16b90cd611f8b5a864b08fc5ac432380162d42190c29d15fd0c7e14e8afc863b0a7457d4313853a2be2188c24115b909a61348acc85ff09a4565426b84d62afa152c26b157908f655782a5047a2a8217ec2a515390bde4c786b685df263c2ab42eb931e111a038c98d00e1012e4c8804a85c70b6c4d241d983b21ad44d342d38d8e21c2165c2d105810b0e294852b136d0af664486c919150ae6635800118d9053e0a78998856f01a4032426f906a20dc101402993420884014822884ab2b5456b8243892a266a03fc4ab00fe267211fcb55041a2d5a119cb7316ea04260848571135104264cc8109133a15cc4d4422d96c627845b2421d970208445c1421b89a6267a081cb4316822c644ee8b1a8017002c5978b3e80170adc081829d160209ec579826f15c609a4569822d043a08cc11f82430436002c7218e4114c5002e0058a708437086c53f424384862a2211fc23f152d08ce1198aa6843b087455b422d84aa2b12081c29d04f60904134826b162a2c5c5828aff15de2bc45738adf159a2afc15c823d045a2a7c5508a9b151e040c54642b9955e13fc55542b7853a09ec1208b2b165a2c6458d82b316222bfc5788add15aa275456b42b396362c6458189db16090a961528a8b04122a32152c22d151d0a7657a820f15ed09ee120826f15c1090613d829d048208f41168ab115662aac54f8aa115362a3c0808a8c853b09ac560427b84d22b3a137c26f04d60954561426f84d22b42135cab900062aea134cac704162b2212ac21d04822ad210ec233043a2a92119c23f04662a5211fc243047e2a1a121c24304aa390471f8a6084ab002c5374243843629f2120c21d047a2a8a10ec233043a2a4a119c23f04662a1211fc23f048238fc71e8a5e8483002c536423f843629ea11ec21d045a2a4210ec233043a2a0a119c233047a38f471d8a5c847b002c5354233843629e2116c21d150208b41198e391c6e2962119c00b14cd08b610d8a74843b08741168e3b1c72296a116c00b14d1087653b821b932229ca005c98d14c900260048a0f001508660048a0d0015085e0048a0b001508560048a090015084e0048a050015001e00489f10015001600289c7000d084600289c5000d083e00289c3000d000e00289c1000d000600089bf0005083600089bd0005082e00089bb0005082600089b90005081e4c9898f136508164c8898d1361080e4c78993135d08064c68991135907fe4bc800a83f725b400541f992ca002a0fbc90b001507d6484800a83e7241c00541f19026002a0f7c811001507b6407800a83d7203400541e98db6001a0f3c6d7000d079636a800683bb1b4c00341db8da2001a0e6c6cd000d071634c8002837b1a5c00141bb8d22000a0dcc68f000506de346800283671a2400541ad8d06002a0d5c589000d06262c28006830f160c003417d8afe001a0bdc57d000d05e62bd800682e315e4003416f8a82000a0b5c53f000505a6260800682cf12fc00341658976001a0a6c4b5000d052e2598006829311fc001413588fa000a098c479000d04be23b8006825711cc003412988e2001a08bc46f000d04562368006822711ac003411188d2001a087c42d000504362158002821710a40014103884e000a080c425000503fe0038423000903e60038421000903c6003841f000903be003841d000903b6003841b000903ae0038419000903a600184170001039e00184150001039600184130001038600184110001035e001840f00010346001840d0001032e004840b0015030e20380088183101400440bd87e2002205dc399001102e61cb8008816f0e5400440b385fe0022055c2fd001102960fc8004813f07dc002409383ea0012048c1f30009023e0f78004811b07b4002408b83d60012044c1b90001021e0898004810b04440024083821e0012040c10b000901e6074800080e7039c000406b81260012031c09100090186047800480bf0234002405d8116001202cc0890009015e043800480ab0214002405381060012028c0810009010602f8000805f0164002402d80ae0012015c055000900a60298004804f01440024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x198e43889a8880721e44d442198432100a163c2c71349193616289a489cb13944ca464b89ce2652324c64b133d191e323899e8c871ea44d1462b8f4a268a2bac109132615d20dfc001037d18963d389a286670ccc4d34621841a03ca139c273134509d613a89a284f309e44d1430184260c0213bc2771345187e1058064818b03144ca40cf819e2652063c0c7132903260648994819b03344ca422184422682018c209006105560aa8998843f087c4d041fd800a07f219cc339134d0cc619889a6866f0cdc4d34119842204620a8c1511331016e001805a836b08342a24193832626720cac195133906460c8899c800f001c0da4197832e2672114c2291341089e11389a08447088c4d0461d90a6269a307c855134d182642b89a68c0f08644bd4605923a26aa301c00912fd180648b89aa8bfb19344cf45ed8bda266a2fdc84d134d17e648d89aa8bd724644d543bd877a26aa2f4c20b0901178e327899e8bbb19244cf44098c8a267a19dc00908110c764d380fd02e205ac177426b86760c745a58b4d020609ac18e8b4b16822d0c290426b932a2cbc59a8b1f04d6176e5818b050137026c4d2431d965e0c7223bcd2d08ee34ba2ecc99f0c8e28dc32545d79356254426e45d3932a196424983f08ba32664082815b02b1173e5e185d11789173618382008b971f5c3ee89b68b9300b410245798af22ab218ec31d16710f461e88e088b8f0f44703425584aa2b622a4c54915d1171647388be8b83268401e802f044516f64cd84910b73266c30b85f08b6f378c47a8de48b5b33741298cde8b53305430d8c168b4334b43e58d2e812326841108091044516462ed8173040e163600282048b1331441598c4e8b0f308c6128c15182e30244f78c008b0b1f644db45838c0e26722c0c9a5057e27641634225844a26822bfc6790c8915f647f89a88af7268411489cb044913c6467852a89b7268c20389a305a209e20abc157133110c64938923136d0c8e47c84b5116d0c7e3e387c3136d0c461c6811f06d10ace4cf867c853b12a428542938b4a169c101427b841210c2120c5a10b32080a11fc99b0bea28bc2f84233933624ac116c54d0bd90876149828f1369002e116857b043a08cc1348b71047e0c7c188800b048209ec14e8b5116a60acc1918b0516062d0c5a08ad515ae027426d899486472b745788323160a2d0c57384f086472bfc5768afd16262c9c5978b3a86230c44586832302062c8a18fc32302060c7c5938b3d00162d4a2bdc55f173508b65d68bab0af608b45ce457b84d22db41a8835f067f157c5cc4269867e15ec18e8b3d04d20c7c594457b969e0c745978b38863b09a45928b23056609ae11e8b0884d308f41888b0e847b0c742bd857d04d209ac2bc823c8afb095456d457b8a922baa2bccaa908c22aaa2b9cc5d000e317a2b8cc97000a32622b2cd67100635a2210c9a11bb20e146ed43d187a2381425f8e0287a3269c2108e0507a2380a210c4211355158671282191c4d0c8671680091c5d0c7e1888b130642152413d8aee86230c7c2b08255062115862a48aec84ab2b544cd8ad704aa01bc4ca455f971e267c2d48b90857b0af44d4418f831e26722abc5530bd91526572807f15cd150e66b8ceb19da337466f8cd1140633222a0c9a3038e09e229fc43709c914f6103853b841e0812297c0010a5d14e63ac89b68a6f1cdc3a084550a66081c3a889b68a671d3c294452f839206fa295c8bf149222e2236c5f313350b6e4ca82db05a211b41f8433d9b720cf46dd45298eaa081a28bc8cf1179140e260842483d3269c0f481dd10a113de3b78489090113d6084807f0c0a063a12fc25f134105e6247820b0ede12642154131933217240bc8131040d13be4d38853147a2152276c7a1134513ae2f5899a82f3266424a81790b9113a613082590409138e4d0803d04c2088a270c07b0409137e6968d2f052e1f7c4d144dd9356245c526891c833306644ce43d187a212fc4d344d3878226aa264c9ab129e20a448b408f850a023c14444c39042208c10144c1934a0b644d044bf927e266a25ec50f029612ee28d8206810f26841148029134e0ce419980a5010e081225cc6590cba265401f80c8896f13ac4ca44b58dd61bb410144b3861e0c3410044b193461e9c51e87a88297143c0a5850a895f0e5411144ad8f46268a255c3cf06060f12253c84f134d12866dc88871b75125e3ed87e1040d12562e28998834730540d18c1688ff10fc43d447d9c160f9c70644219c063814210892f134511ee4cf86750c9511e632f864688ef1f543e8820688eb278c0aa447393521afc2178471911222344db446f905a20ac101446d891e268a235cbc917b911a628e851f087d119e3d589a288cb0f244da4343868626d2231c875148221e222ecded042a37ba14bcd2d052e34ba22ccdb91b76224c44a820688af33fc68a44519aea084c6bb44439c1e110a224c60f1339111e18183bc837726a436181bb0875111635f8206883f107c70c4443883e385a211c42313451106440887f136d10fe4a68947136d10ee43b89a8887318543074435929a19ec4bf442f935221cc52b8876885b165445f442b898e1202214c3cf077d109e2a78206884b0b044d2442384ea27dc13b44219c060f5c702441f9c26085c70a44198ee6106220bc417132910762ca88be8837) (ReplayFast.packedGroup 6 0x20bc4d4474d8b3a23e445b474b844627d4113474980f6064a3a3c995091e14641f84439933a159c21c47458aa2081a0f3c60f03ce129a39fc5510bdd1cce40d881d04051c9e32b85950ca1182e24e861708931124518860a8e430f8c1f386008e3f220c44282068e3b12642404715874e1c5238dc24313291c6615986488e2f26740cb89d7033111d64cc847502a51c561eb85ea8b9b0c142e64713835e06c44da471193461bf4379806d08451c3e03f84a5050d1c360e381be8e1700d404c811d00611c2607d813e80e701e403983ba8737197432c8995012e0e6a383c17702ea0802382c9a1006e12fa381c1cb037d1c0615984088dff19c432986488dfb056c0af84068df7048420446f98352192237bc1c9040203dc18581750c43041c31046f5826e279409c46f382b6057c10244bf934207541bf822087af12fc1eb89a68de32674082819d03251bbe01e815f027913c62ca84f08dd302441118139005a03d410246e789aa17a2372c825104e080a371c6c10ced07660ec89a08b6734ec69e82971a42340c686458b933e162c32b85fc8b5716cc2d585fc819f265406789d301911b866cb8dae8d73365c6d543639b1235741b146979a66351a346cd091a451a2e6848d1c8d13338c67b42bd857a3332343ccb9199915ce65c8cd28ae315cc2b84685983630ba341cc1b18691a062ae8c048c772fbc602463397de302a26cc4d917b90c961928bba8beb2e845dd45d5864a2ed22c4cba1176916162c2868d1a6916161b0868b1a3d0d861b086891a150d861a5868719f10d2e17f868519c90bfe15e8589199d0af615e82ff06960d8464042bd857a32ea17fc57705fe1a0c62345778ac21a0461845618abe18cc60e455f8aba17d4603455d8aba17545f8455d89b216145ef44d986a6157c5e54353864a0d4c5db43418b3613642bf42b784160ada192c341064a2e8a29ec2610ea61d7412c853c8ab7267c2cd867909ae19122a2c597103a08342b5854d0a89113e402844e88bb240c2ae442192c61ae21ffc9630ab50fa64b9863a85f725cc2bb426785f6099a027c2fb009d01d61f4807484cb0ffc132423d847a1a5a152c23d166a0a942b08b48868308f41a0845d166d0f4621083d08d271084349468f8d1e1a4a36fcdb71b911b766db8dc68db736d46e346d99b22369236bcd911b451b566a983768da734ac6a046d19a523502367cd2b1a7d1b366948d3e8d9733fc68b46c99a02345235bccd919dd1ad666d8cee8d67336467846b199b633c2357c35b19890ae661d82b88d5730f415c46a99826309a352cc11184d1a8e6098c288d3b2f945fd469b97ce2ff2005c00b17ad1a660058bd48d2f2cd41a0423d8d2e08f45854697960e2c82190ce1d06410d7e70d832086a33874710433f9c363882134c269177d0bf61348bbc801709a40058bc084d70bf45d242698d2e0cfc1af835104d609a45b7469785fa2ea234ac2fd174d0c8670f8320883f384420f43d19c020f42349cdff07a1171e6fe85c68d2337ec2e344219bae1082347cdd5084115e66e985788acb37442bc45499b9a15221bbcd6506ed0d9e6b1836688a3358422885651add11462288d7c8d1b346c345cd070d1333d4343cce10d0b332c2c4c2bd196d0d6e643835a86b332141ac434d99060d322b8cc7f06950af61b085890ae231f415e8c8c8ae315c464d4589994a32a215ccc4d05710cd66258334862731241894573988a0bfa1b0c68306c215cc621858918a515ce2b98c608d0730b4340cc190c67300c2facbed0bab2f6c2c2cbc70abf2ecc1a9c325173d0d065a382a4864b15842af835306822d9c5a283248abf157c5c94561966611765838b1c84ab2a6c12a438195320952190c381064215847154321864238ca1c0c38108ba1584714445d864238c2210c45d1bd610846f0445d88ba37d22bcc5791bd210846ef457988ba37ca2a4c5491bce10846ee454988ba37c21bbc3770aca35ca1bbc4511b010d9e1b385651ae10d9e2288d7e86c70d8c2b28d6c86c711446bd435b86b60d8c15e8c9486c715c4651435b994a32c21acc35906b60af4649435b8ae232821accca5195d0d361a68359057a32421acc571193d0d366528cac86970d2c1a682bd191d0d362b88c9c8697329465542b985720d2c2c48c5a869715cc634433586ee0cd42c48c58866b15cc633431386ce0c4c2c48c56862715cc63242ff86c60bfc2c48c5485ff15cc63142fd85fa0d6c1358b6b06990bf62af8b96854b0a941ac834b066a2da2152c55f17290956189854904aa0bfc15282fd0af115562aa899a8a73209c2a681b48a6f35641718d5689bf184c30b86190c2a14dc35f820708aa1cec299853881e70834093810701e512166968d2f09be1612240c20b090a1202109c2131a0634143bc87e5102913de10584f6898f082c26384f6885310a44d5443584261f5c40a4065841601a4032442b841610aa004c00908690ece10683b28b2317540b68b431682149c290859101a62652273c99509ce286c1f245f3933617d450e85f2898b124410786330fba13121dfc3bf1355193e327899e812b083c04a43bb877626aa1e1c3c313551836306899c8be317c44cd45ef8bde266a33ec5f51335182e305899c84e309c44d1467780021a6a10ac215121919be42889a68cd321ec4d44217842e25ba333c0050db9))) (q (ReplayFast.packedGroup 6 0x305a472c9a1044a27cc111489b868a26a410288931135170604885c10409237e69d88dd9b86353c6d883670cbb216c6cf41238cae197409188cc91b727cc13a48d9891e081a0e9c9a303a623522aac9a70aaa17ea46bc28913f20a1a0ebc1d7134123564d1827913a609ca3e6c9a311aa07543e689a691ab268c172827891a319d42c148bd917a269a38dc65909261392037c06f0e3523361b888a0918f24b448f48bd8cde28b430448a592a2247a451c00305420812450c03f0271227e4d084ae913b24b42f6489b8006081a44cc6c50ced225e495891e911f21d40b2488d83ae1a9c1384889933e195c2ec487b9032253c48f4873903221ca43cc5d90c920acc0ac487781fa04f243ac6570cba04ea07ec0fd0aaa269a20dc9a507fa0e5a087c10f037a106a439c94f0832247a438ccc919d232d43434601934200fc1bc822082e725443004059818e0164064416d97862f140b68173040912ee28c84ba880324ac20081d5134d020e09c8083027521be4d081cf0451019603e8064888f26ac1e784468ff32cbc08147d58422081a3e9c1d71341119e4d184670c550e061c087d28bc7132c2f14537870214dc3fc8ced19fa339c3ea426b8b6e2ec44cc8b9d0f7a09ac5dc8bcc8c330e0429b87f90c311e3e1c0878e8dab14dc36a43638ff214dc1b1454987021522228c53708a11a562db86948ae31e9c2b8434d8f4e0d322b0c5b704aa158461a43598f4e0d62357c7a70d5d0bf62db82fc90db16dc135432584aa16dc19242698b6e09a21b0c2550f4e16dc1b08d1c85ff16dc3d3825505fd0af612a85b70f4e0af2340c5b704aa1a022afc5b704aa157a1a5c2550b6e1e9c1a58cf68bab09542db85d48aef16dc12a857690d709542db8561185d13662db825509b10d4e2db825506a5040e2db8255020515762db82550aba302a34ec00b0d391a6e005869a8d1f0e0434743d187020f42349c3810d2515e61c085788acb0e042b246d98ff21b6236bc7f90dad0d9e29b836686ef14dc6aa837690bf1fe46c6485b8ff2363a42bc4cf09a2080a328c6590ca1156e4cf855b0cf2167410184d5081121564d181d505a209c22bfc57f133d214e2c38be917e5214646288cb136d18c631a8631040d213e4d482070e3e1afc21d46518cf21674328484d8fde181a421c76d0ede080a41fc8270126081241cc9a3080e108a41bccdd0a7a337a419c8b30c8d20be22f88fd0e6d209e14d82a3136900ee4d082510076089a037c06f133518364ce89510ade1832412c9a305aa108a15fc2bf1349176e5a18521168113365818b050bb613344ca42a59346341414b82a48c8b267c23d86751466191240ac8190e3e183a34cc6e50d32080a409cdc31b8a12846d48dac9023093412789b4901f269416a82c48fa30e046d987d10dbe1a4c2b2880d883e1a4422187f490170a4c45b4809910e26a2403c9a505b20b02402c2f105091a664d389290d4e129a005c5b70d32002c3de8bae80170bf400547f99b061d3c6c245b796c616dc5b180fd16c916de4d3855516c90e062db89a884ab26841c0804304a91e9e3d389a08a6f14dc4d047f785ce26523face2306411fce48a89130cc51c260ad87088fe31efc3b182048fdb2544414891e83b7076c201440b840611bc2b6840a8f471e8c4d247eb8a22044c28542438486124c13b44679436119a3f4c2430926108a24ec20708aa12f2098c99911f2117c1208130808b146424e8510806700cc02280308e7f266c30a873e8fcf23e422f8736830f17b40c385f085cf1f9c17389a08fcf1fc44d147e3806e00c23efc6c30405076e0ed86628fbb149429189b68fb326943ebc2f10b011f5667d86199a26349430c4077933a25443ba406780ee019a3e9cdb30dbe1e3c3e8cdc51b4e36b234fc69f0ced1f3e130821e8c4730543118c16854b34346908d36847b266c2f78a2b0be1040e11e8103054907de0fb89b68f9b24ac4cd47cb80da1bca3e1ccbd19a11efe4d1806d052a108a3decbc302c62f123ddcd2d054e34ba3dcc2050de600e43b247b797d62fca3dac1290429189e60a8627182d125e69684971a5d1ece0bd81ab085d1ec660a8631182d1e86401840508a9186636985b30daa353c36b83670f41184e30986188eeb267430a87748f5f1b0c21d47ab80de124c06340d396862d0406980d904091ea60da82028c3f062423646198c3226da033c0670c3d1e9e63c81d718f51e96024870a8f470b5421247a18db6363c3c7879d9b3e1e566d88dc28f271b1c47887408f1f1a3c2b2841f0d220cfc221835e8c2f185c103478b891617a23c4c4870bd11e1e25381890c111e0e1b683108f0312942f4477f8a36059a1ebc94107ae268a0b2c5ed02ca11b231bc75b0eae26da316c9950a3212341f8460b880a26a21cfc60b13390b6e1cf82d90a320b6a0ecc097013208020ebc1d903ae268a294c5290c6218d43bf45298c5a18d431b86310a5226da3bfc759040d15f62be838d0e6d0336030805d01991df647488c511810c6618c832b07851de64d08371007e08823bbc19313c606523bac5670c191d9609d89df02811d8e4d181d3052209e23b0c0910de604ea3afc0dd01b626d22cfc59f08111d562cd859704051d4609182008e7701fc28545938296143c097871e88c7118c4d441318e6e1cec0e681308b1f164c2c782028e9f) (q (ReplayFast.packedGroup 6 0x1a0e3418312947f00fc51d45d79052175a51ec9ab125617aa0e0c9a1040a0e540e08226947703dc51cc37f027128de04287168e4f19d439342f985f20cea51ac9a106fe087a519c903199111f623e89a91c162574706447d88fa267234dcbd917c61a6a2c3cc0f0b0d28b64d588290c09187e0d5861e8c37186c0d0899c8a07026c28184cb1329059e2f285d309ca045c0b345a38b4604844cc4a2b8bda059c2f84a2781ee1882429c99d1802303442949fb93560f8c4d589fb077500ae015820493bb34dc4ee4a25807a09444724a23807a227a50fc1d5124600941104a1d8cba36c23a8c9a711061822092c1250ea1286e3438a198d0a15c250ac04309c9275e0ea822885170a2c4eb828c8e930f8c3a44a13982a067460b4a11922e034c3798a0f81f604f2506c2e7058d282e5028b2f0bb60d4a504c7f9140b2c0c04d8b0494072fd4604898e87830f8c1e04a018cda3352223c3cf0606111c4f683c293ff08044fec07d050927ee50384d293f326941fe896c93eb03f446649f38b4a06d24f8c43b1486100a4b0c2cd12c11f5615087db0fa9033e01680ce93df267c32c85d889d333742748cde93d733ac2a18cdd19be264465e875311d2279e1898c1f1865278666e89df9272337a4eec9191b35276e152891893ab08e411249d38ae624ca4e3c46104761cda2dcc2d1097d12562dc849492df09c402f8278866b268c24989c68627216c18942b990b61a8c60782b918461abc61b86b7066a115c33686cd19aa1b5467586db19fa25bc3c7457190b615c24e8c85b06691aae42d86aa9397216c15c42ff90b60bfa15ec85b05790d2e42d834a938f268c49684ac938b268c1028407039e09da4e1c55109751f563ea820493830e144d041df83be06fa4dfc2e5134526f641488f1118126ee6d389a908a236c41c086df1b361e3c6ca84a11b8526e64d289a105a210923e5c27904ea073c3e549b387920f344bb46c9879a0862067c9950072033a02bc28d00ae0a12313ccbd19ae150c3588cfd0d9234443668d250daa34ec36d892f0c4e1e3a4d8c82312491fd66868d270da61b5436d868f083e1fd422186910aca370c6d8865d125e26be69d85b30b4234623dbcc230b0e16a43db49ad904613c24cbc6311335177e5e185df1789264e3d8899a932333743ae8cde931f30845f4863a86e70dcc4d046b99b7e37042508d950d71226e6dc8dbb112a226a43dc92910f5263607e83329317266c24585ec87db0fb44d148d9894a142a1f6c8d907d91f160d485ec88cf268c3e28466931315b40da4747930a0d2445f453587ae0f3c30244b7932a12dc5088746886b14d421a485b988206a461f426990b609a44c38bb884d309a45e8498797862f145d889eb175d226e6dc889b1b75261647889a89307266c49585ec8f531b943d44981933624b424980fd0cb217b24bfc3fd0f4517ee2fd8a51094d123e44289a30e3e123c1f645278a4e14b410343a187ae0e84302497d903e269a1ccc995040207641cc497b93420dac0e4822092f3135426b820292ef05840ae89b492eb12242f44973918228d445b497193420b440ea802892df34446e18d251b6234ec497865c92db2694178896692d72e741bd8bcd179e1ef45d785888c4b18944b4c2e31341259e4d2895e92af255c3014495830e081a120c999048212524b2c675099614424b1cd371a72168468c868a88cf1ab4233496185ae26d24afc2d1058d12de4ca848f0a3212da4adcdbf0af124ce67385ad10e11aa633a8408842f24cc10b46a38d521a8c60a8c17181a30044f78bfe9297269c49584a6928b266c49581649287078c178828484df135426b826e924f026c32344cd965e133408146d9825e045428946d7934e11044db89330cdd0dde1bb86d8869b0ddc36b431386260d3217ec2fd17a1216e1348bd28db3216c36c445190b636821adc4511a6635321acc3590f4e0d6c663485f86b2330a336c35919811146228885e86cf35441b341a9933619b40d48994920f03b4493483581ce241a3e9c0e9106a12d43e98676902b20544d346998d32269a328c4cb0ca11f9e07387e685a70b4c4d447cd87ae1f322f1c99f0cf2178a4a0c9a505e219323d0c2f10f411bfe37f899e927f122c37343af875e269a10dc0e9043524e63a984e90eba1f5244dc34711351d2e24c84830dcd17d63a589a085ef075c17b407180de01c21bdc6950be90dd61bd8375136924de49685f8926306fc100492f9a9e0d9a493c927134d1c0e3818200924f1c7c2a8866e924b15340da47e781c21d9c36289068263266409887e68857122421541318d8204c2303c93b0c0d248e184830b040123d647a89a6881710cc13d421b81ca035c205409b8136086c4ca46d58daa1b5a48ec35309b211ac3de8bae923734dc48cc85f1a9611423bbc7771339245e00f801d01a626542ed4813934e364c6cd8db30dbe1a3c20f87f508861a444098564921b24dc303490b848e3322484ccdd04be337a483c4c30d4e19da482ccdf19ba096c4d0490399ba280c66f46978d2e0d8a480cd9d0fa123fe2d2882d116d23de0a089cd027d0f5e1eb899a85a723c416948f58aa6233c25348ed813e0812475c99d17fe16a43cecc09183d189e42d879c8c47068c20889b48b0f30942c38bff18110d0e3118627040d0cf66dc8dbb067a0d0a474cc150c62) (ReplayFast.packedGroup 6 0x20266dc88091b752b9632c864895c711444094ae1934200fc54a4adf8526130c45f402f80ae00bc4764add979a29aa529c8bb14a622da4bec9c106fe25f445f4adb99ce29ba24dc2110a4d120624d848085870b0c38f4ad988aa1ce256bc9c115ab2a544d24ad390da09a45368bf90b0e2fd43138ad18b1211aa4efc05500d6235a3ebc7d7134907f612581fc88fb33543588457196a268468c8cbd08fa33443dd89df0a6d2af668c8837114633ac3668a670daa344436d8d2515792b3e2358bf492c325841ec4acd965e176c2ae4a8d8b4a2a3414948459092211425648a59352372c4d38ac3114a37e2565c46b0c752b2620384e0958f11a42734ac5888636fc2a485c68ad734b469787bb0ad52b0e6d389a9134e364c2508ab28baf175c4d54ac18b8e110a50dca1b0d111f5634285710d0e2784344456b8fc21f52120c6eb133212d42b582408303339c5378d0c82ff05fc0c08284957f05e41034abd91be1e3a559cd191a262aca270c28d051207842704abb98660c4a55cc1e305091a0658c8995165e176c3404ab39a4a1b4c2d986d5125e1b6c32e8db1017b370c2b2880c816708bc14680bd01650f6655989a0837f078c0df40b3816626d205ec3d9017a0a3255bc07f09ed2ad607e8140956708a44e682268aef15dc2b84ab18db619743cac7950f1d0b0616089a4955f36e44048dba8ccf343c69089630cce34da556c1df04012aae0d2813a955315b44924aa792f2080c22d827a914b205c45246b98be217bc0d486b88a8f151c2b189f2944f05d45134aa5934a07344ca834a8fdb24b43f648a592522292543ca87134d2a8e08481909543195c4cd4a9f92f215fa54ec20311b3129449f4131933204c422f87fd11b12a6e414894f118d2a663438688952f1d4c3484a9593420b6411048598d5a2162549c6370e812a464d5892d0bd5263625a898c888f111c4d54557933624f42ab4a8f982a186c60b4a8d896a2882545c7fd09521442528ccdd0c6e337a21ec43d0d77146c273469f8d761a7a19cc339066e0f5c52849f18d7e1d4c39c412f825e27c2544c4bb09cd2a1e107871e950b0e4c133c26704c529e65188a789507045c1f842339336124c119422d892624f41164891912226a22ccc2e7084915a62cc856913611b8e25a86a710421b8a540c6a70dc529ce36d865d14e529fe2bc880c8913122425286e694fb186c1024a7b90021fec2204a75815e29d243dc7bb040a0a8669682a11a5d1ffe3b4887a8c071ffc3014a7981de03e42314045808a127253bc0ef093929d6056813894e736c46cd895b9b8636b44ad880c914734b469787bb1146125a538c0ed01e2118a40ac9a701da03c42a8881494b7269c356875094431a9c361867687db119c1f64a15854e0812502c6a70959222e44589a093771d743d0491d94421452205c4b5025e044c205873d8d861cf2229c45308170a4c205820288c726a438f866908c61afc2b38206826312d4098490189760fc2448c95905a5177645585dc9117139c021885a8263266422f87fd029604c242dca5b07e10af615e86888ff3222c44889b68d7303f409f41cd839a267a348c73d142e1d020fbc753040d07c60f881f684ab1a5c12a8667852e340a238c4710ccd0d564d48da71b5a1ae21a4c69108850736265899b092619640e6892d06aa0d241e385ed0ff21dbc3b682930c8d1fe61a489a50696297432c8493142a24b43fc82e70fde191c0d98357116a22cc2ce891f133207e41c689a9058e253431b88030c1613ec32447f993420d2c272861700860b4411047f5945a26a2313ca050ff111f6679847d0c4d1e9e23e87f48b6f11f44dd458597b2281448e436388fa240212accf3140a2f6442d83630f4e09542db85851a8d0ae6679847d0571204e23e8812870311f41c047d188fa1f4229bccf308fa14da30cc47d0c311e3e23e878e8d1333cc3444561940a2f642b046cb99e61b2a22bccf308ad0c96502832486c333cc5028bd910b60d8215eca0517b20af2340ca0517b21a022afca0517b2157a2eaca050ba915de5028bd90aed21ae5028bd910d513665028bd909b10d4e502835282072814081446b97b211aa2aecbd9140a157234ecbd90d39002e5ec800b17ca2ff220fc47d083d110e23e844294df33cc67d4a6d97b22f8a535cbd917c1299e6798cfc94c726944b089b505da0b1a530c9a114c608a241ac4b51069285611482e713420d2c50a8224839b132c4cd8a6b14c20d541ab83bd07ae132c4cd865906ae124c0c38a670692261432489a513360d2c52e81cc94d7267432c86750c9129a6249865914ba045c27241cd94be13ec27e8a69039a182a52ec9a10cb2174c52e84e694d313ec27e873694c30d541a48357062226642ce8a60931b1ff422d8736878f08fc4c643c393560f1c1ec83c294cf22d42818646877b26ac1e189ed077929960f28a2a94c70b9c50a461783ca059a30ac6150c2d29864cd86590bc5297e24986591342132c25d83e50ba629760218a5b85ce08824f8c1130e7926362f885f307ae26320c4c9a9149213ac0c4817113e129661998a5181fa17b2524c17b035610ea1a5c9a105b21de217fcbd919e6281417f868914660d2a406c47d0d2620322aac0fd0cde294c2aa4a47919e165445c4a45938204ea450c9a11382233c4504a439256266a520c54d1295)))) (q (q (ReplayFast.packedGroup 6 0x1a1c2b88685182a305c474861b033a000c23e8204818726144bc893f0e96192403f85070a0a081c001875d0e721054142828701860bb404f8a85072102ce4d082d9007e261417882210c020f644e0837f070625f4117824b046e16742d185a50b4e0a1402b899900fe0e54379838f127e17440828699035e05fc07e80b3023100a605c89a91052267c4cd892d123e25344a38481130a26544d28659092617c42f681870052266c4ca8493125a19642f680fd135220a454889a1130a0ed41d283b7025e0dfc199884b046605a44de8a8d099e13e2097c99b132a124c4968659030e17c44d48829123e25344ce87211342269c0b4859d151a266426784f70e3201fc27a814d032a1bc4077820703de186c00182e3040a11f41ec4029857e059c4d0837f132a124c32c89850996222c0d9812f05c61fbc1ec82c7005218dc05d80c305da0e4452f8393000a099a0b3c99b125a20a44ca84930cb217c42f68187123e25344a389a702d22a3426784f7029a059c4e089a713362654249865903de222c3f281ba82cf269c4ca84930cb22534414892d1342296c4268167040e0b8c3f283d9058e1d74401849d0ce21dfc21f84410f6a0f92097c995092619644d084e5025e185a15fc995057e268223ec09f011a0a1a210c6bf152d10460ce8a7c86732c644ca8b9d165e176c2c241a39352220c35f8668817326844d280b903460dfc57041a39352269c25088171b2626844d280b9007e267c6fc89ab090230044ce8cb51b4e2e7443682690d3629b45f48bf70d46266c4c28dcb15ae16744cc8bb104d61ef45358ad318561aac61b86af13a219b40d142f78236289a166c817151a2b5a0fdc74509dd068e1358a6b17e6302461589a105b232d41ec86010472332466a86b113d6299c36581a3099a240a0d1ccb50c76263c61981a283df266c4d3893d132a124c32c89a107e213940218117059a270411082d10c4a12b40f7884709d606cc0fd8850859b266c4d3893d102e296c51541bb8366214205cc995133e132c4cf80b91336265432c864683470c4c65e8cd10c3105a64cd89950926196449e8a530dd617b42a688570c8d04be02185b8817326544cf84cb130a12044cf89a5133a32d45ce886d04d21a6c5368be917ee1a8c504896b14d6214c35586af18021674481863b17e630244c78c3913a219b40d189a106fe25846ca89ab185630cc1898cbd1336265432c8493082233246688cd70d62150c53386cb1352169c6fc8da71b9605a43a788b108de25d419c83c7029a02e444586191b76116442e812e82d32614240899f134a32d45ce886d04d21a6c5368be917ee1a8c504896b14d6214c35586af18021674481863b17e630244c78c3913a219b40d189a106fe25844d5899b185630cc18985a70b4a37e46e584f91182365465a8cbd133a265432c849313420dfc2088cc919a2335c358854314ce1b2c6a18da7135205a417183d9017618646dc8dbb1126225452f4169932a124c32c888b1b2a26744d084e514d2010c17582250442112c226844f059a0b5c16882fb0842238c681847d01e203e40b485750c4a190c49d82f711c207cc0dd46199a86268430c8ab301820fd45378ce7126624142b886230d0911f605d8cb5197a334466b86b10a86299c36589a11b4e26a422c847d156603045378623143224ca27cc37f133626542498659096a222c2f4864909f125864cd8995092619644d48817151a133c2f48649111613e2208c9a1047227541ec804305c6105a0d1c99b135212044cf89a5133a32d45ce886d04d21a6c5368be917ee1a8c504896b14d6214c35586af18021674481863b17e630244c78c3913a219b46a18999132a124c32c8df91b4e372c4d38d93102e24f42508a8d099e17a411f8187029a07dc35a8c2b18660c4c65e854319ae299c3658ac30c3229bc0608ce713a633442b88cc90d0a0e244d0841103462bdc4b040ef81fe03bc07c884e8f6315442774619934234646a1861914de274c2b88685182a305c3d8819d106e2af429b8d0319a225b46644afb982a305c47481a1033a163205ecdb10fa21b7c6cd8d95094202f257bcc15182e06840ce839482df05bc2f6448195ee12044d08995007e0dfc56a44818902268457b8995007e26a44c289a7102e2b5a57cc92f0cba1f4256bc8bf15ad120665a8b9d10da09a434d8a6d17d22fdc3518af70c4e25ac5358bf30b0e1aac3578c2b186e27443368af91992335435889a1132a00fc4cf899b0b5216744818633183e27ac6198a6706261b2c65e8cd109020dfc56a48a58d860a4a240c99b1352269c40b893d151a122c39f8d43114a29bc6738cdd19be26440fb8753092a19042404af995ee26844ca89a505b208e41ec4aab82ba2aaa57bc99f0996266c32c86490ce90afe249865905e225b43eb82bf058e026c57b44df8c261fec26f4af785c6185a4eec4b514a51d5e66e875719bd0cde3d38d0d0b6636e46dd8d21125e0d1c44a865d114627743e84331866e281c19841f799ba337c4c881f695eb1b0c41749d3996a274c4d04a8395061392568c99917621ef42af4665932a124c28e86651115240e5ce899917621ef4568487194de240c4384af3968603745a04af18cea2bbe04d840895db026c2044a39807e28e2575c21d05192ba6497856b1a75164623585850b222f0a573cc3713a1) (q (ReplayFast.packedGroup 6 0xdfc27c88c093fb19a4518843a859b26744ac82cc90bb19b442e49eb9352205c470479789961e5a4eac03f05b20322224c4491339272e3b7876d0526272a167c2cf05da19324e9c9ab12a228b2468cd931a32349436988d093a324bc2d08d3a9397245445b498f96362d042c2498d8032005c00d87b892ff33ac3654361943216a44cd425586c2095234dc92f06ee1a6a4b5c15b11ed25863b288770f89257652f899486a30b644a04167965e059a190c351064125266868d268afb11842be493b89262652483c907133520be1eb892d07791c2638487b88d07128c285437d8d8e1ff44174301813a0c02189c37106f905a6341816906250df601f837c9267196411f491d8caa0fc210bc949042d243642f8cd48a47148c1034907892619640c346c9834e1b22313c6d50c4d1cce10187330a9a129a2f9c6150be52416319844291d7020c102435f8d4e226219fc33f06bd238e43b85ec91c326a453c80ee91a31b542d9862691630f8c4fe489391d62aea410cb430a4e2d02116c99b0cb208b23bfc8210efd222e32c85e290d7040c2c4485d99aa213667587d28ebf2d0c3af8b4090972b6c25689910d0e23a450c48479a4e34ea41dc09b0c9920d65298ad70dda130a3e5cadb0f4d1b8e2d286e30525185e4d185e10c2d1aae4d182e50f950b1616289a48a8f20b42a343598d560d623fcc9cb06b11abe35586ae883f272c3574351883e0d4219fc41f067d1b2e53386ca8fcf299c68947d394ce344217ec2fd14d909a61348a6c8f9f30e44e847b5979e29aa1f3c9a912ba0f9c4ce47b1943e2682344c689135509064788240833b06744cf47ad833a267a35cca9f133d08f611e86b885970b2c4d2449b8936267a3cbcae5133d10f621e89948f2b206c510477f8ece2a023a7ca2513411d263a4899c87830f044d5474792fe269238ac0f1120d19ae07387d28c0f1d3c38a449d8cd6181a185c49d133d0bde18582f683670fd40d9471b903a2aa22aac555134d10d63f284348387070c0ef46a993821d1a025c46100950bbe07e82ee8ccf199c15245b98cba204a2b8c5b90ae10cc619889a68adb167438d42cd8ada0b3215fc03f05b20afa05ccb43168202e4069467f8cea1922244c7f91b750b364ce84a911a1045e08b82cd134a26844d48817134e0dfc01f8a94889f06a432342cd933e045c4d4882d1056265442b899b0cb20b344cf899500521222166c2930c8d045e4cf82cd134200fc08b89a9130a269416c867f0b4a113c46089c11529113e3758978859b267c4ca84cb022f00a44cf8117130a266c4d489a1007e2b541bf89a7059a2362205c6750fd5062601e87ce822f266c4cf89850d5222dc2d389a911fe265432c8493118226840c489a706fe045c01486c714ba102c4cf88d90051102e149840b0d3e2264515879712761a6402182eb089e238c47081f50d211aa6014899f022e06244cd898513521b1c4ca89a1134e0dfc249865914ba1bc446c84b50a8e1ff425d87530e7213ec32441898312266a229c7ef121906264cf8029132a261435488c113521b1c32c893d092606243f385f10bda20f4423854d0cd225544a488d90406114c1f587ad0fca21440d686488d5300a44cf8995127a196424985ed0a9a12d446c448f823a046c10043ed90d615c2171c99d07c6065208bc99f005226a44cd89a1132a269411c83d905a20b8c34c84930cb2174c354811713820dfc4d3893d07da123c3d846f18de22652330c6610caa11022bac16b0aa215d2303c7ef0c0d1d160c78055032d0b1617182c48e4303f447b471b8ce61022378ca6104491aa64ca823914c2275216ec2dd1349110e2218a028d3711441b1456182560f92098c9990cf204c2189c56106251a6638d89948d130f3c1de46858d8e263233fc9a10a76088225ec4bb123a12f2321c6cd1a4a1b5469d8627925e18666d389a9134e364c2508ab08b8f1b6c3ca446b88d618ca2dccbe910d5164632e8d9b1b6236b42c1cdc31b7e08662b282188a7727041bf874709f3205c4d344f5933a2564254867f0ade160a275c13f139204f2135c26b14d513964b58a6a899b17f45148646895b33a4537449d899619d4572449b899615fa240c5a7106a0a4a23ec84b10762302221c169183d0df616c822a868f26645d887bd05fd00be017828c868b269416ec2d10c990afe1ca822a84cf08043f14237872a0f620b3c46b02ce2f12119cb431682126c069421987a2152420f85c706a2110c19041ef85da26d20ddc6710c9106ce1be83cb05ba069c10c419d92f21aa20bfc39f0eea081a0b4c5a91801059e5ce8590825f36e46dd8459068e0d1429d40c38eca02dc49e89a68173001429340b78eca0504059c0fd094d00a64d08029007e2b544cd8481133a02e44cf89a910522a443908029134a02cc66489a105b224b448f894d128e300465a8da7173a21b4134869b14da2fa45fb86a3130a372c4e0837f016e25f44de881514b6269c6c9859d0b4a1bac25a84a113322ec413583d91a861ef45358ad318562fcc3558c3718121abc4e8866d19aa1ac44f58a670d96030c1358a6b17e630242458d190ca6196c32086270c6e17a44818cdf00fe18ec4c78c33062632f46688ce714de344c69286d30b661b5449786db0cba36c46e1856507a2107c1a883210886171c2a48dbf1b5a366c48c86670d12) (ReplayFast.packedGroup 6 0x207c2f541a3935223c40d14929933624b424985f091f726ac3b689288bd724ac2f548b3870e0e2c4da414382b603ec0a1484b80ca0802405c3fd162520064d38553119e079a3e2cb4b106d189e6c98d270da62c5c313478f9a1a349c36986d50db62c743c7477f905223c445b427b93421cdc3a1827b04a62cc22e6c0e101a2103641488f110150f5656d884b0ea6337219dc919060b0a5c69b43018dd61dfa167c6590e3107be53285d283bf266422f88fd0819002647d80088363132c167899480132004004413f882a1b1c14540a787ca01a602189a0806b0c142ca859d1332168c1b6826d1346269449889a505aa1efc09f859506da22cc2d1859d13320f5c1e783d313ee0f544d585350bd60f9c01a83e7134a16744cc83fb07160bcc19d81b1133a25444d440358f8a27dc4d282d50f7e0db404b80990b9a077c4d282d502b61bf40ae8839014e268c4d2882500d20f544fb83d305aa1efc3dc803502c225dc0f782cf05da023418041df89d603dc07d81d903be08123e2c2cf12ee13ac07e80fb1072081403780690f8a00d2498c2d50fe10c1609f89a284db03ec0ad84ea827f26942ca836d0b4616744cc815f131a13ac18280f7027e26944fb834a827f27a407b89a5027e01a413680a7101e00cc13e893093d30b54412827900d2029c0e58033040104fe42a89a0806b0db409f813b062a03dc01a8aac899326ac4218a90883326ac20c84c88bd3120c24c85e881e303e4078882085fb0bf45e1826910da2e744f48bc485d7268402182ea8c2f269c43b84a7127a266a2f3c5e70c2d297652e899494ab29544cc4a9f8cea1bea0b4c16913351cce39989a690b7216c4ca44d985262a9a221c4d90885262606b8988953713645844a85950a2692207c40f135517ce2f9899a8cff026c33f491d923a2652342c0d10d09293e54f899893ab2bfc4cc4905920a267a445c9d513290b3e16789a48d93222c4cf44f986e213e2174c2e90d9115b62b6899e92fb0dc44be48d98ed22a6a1c8c985072117ae4d58605149e17aa1d9c597076507160e2899e8ed71dac46c4aeb93420b4438241ef83de2baa5a6c01b002e05b25a5c021003a05b25a4c99f0cb207125a3c03f0de92d161598675031d247628e891c967f02fc09c4b3d880e0a2a59ac9a1007a2cd259dc81f14792ce625f89a694cb2a0c53247f79352269c44287f708052cb659689a2966f0f9c546891e966b09442fa4a7f838e0762518c8cf084d17e62fc89aa8f07163c51846bd86061e0a1aac9a71b261af202ecda71b3a0d546d68dc514fd014602e80510321256e0eb82708233056c08c42f5934a0fec17a82c68d7b366c4ad45138d7a1ce43a98228893f12ec103849f0a252cce49586049663010c111495b9352369c250895a965b071c138468591e21a12595c37111c91e5e3cb899e9503267c32c81c494ab11d40ab8047150122ee52a88ba8b7f16fc594c9e502a12c9e14a8274964b00fc4d04b239336154c32b894493af26841b589d6964326743098448963f349c36986d50db61a3c19083490aca2c766e18db10cba24bc58bc2971a75155e2ab899a962b268c0e3827696270f5c49583bc8c97139c1f2864b00de0b7c13849ef933e132c4f74b118dde0812587c4150d8e0a1a437c08d10dd2c3613e8d2c96170ff44d24b0988862aea583c6db0b212c1638a8206913b22744cd46f18af61bc2511c9a106e2005c00c8a229607009c1024b018dfa1aaa57fc15b020a055a372c92b0dca247a043c96f010d2bf607e8553027d167e08f859f13312bde15986f895cb266408f838d153d22262ec88890352020a10ccda71b3a36b41aa8dc50431187e0b2861f040d295652a88b891b7071c0df405f80be0144144406380c6014c14442739346236c1394ad78d2a26645d88bb914bd2b4e5f98853181e1eda553c4b5154d2b0e4ca89a1007e01643b0444394121a545dc8add17ea1574221899a9567370c558c56510191c7638e82068fef05c433741698abe05a23e0cc0107d912262448db886bb1ff424f87c0860f0a1c20a88f108750b7e16f87f682e705cc4d5402b8eca020c0154305860e0c141ae89a503b20b54212481b90362692554c28910061cda54fc15f008e11d2507c4070dfa283a54ec6c70ffa1cda54bc37f134124a64d589290dca17aa4c4c3f3131116fe15985be951b20644d44a8585b207644a0454f934e233c40b854e95030414102481b83b210922abc48b0aad153e4d3854f110a13ba17cc1b105f10d7e40d835e863f19c418f4a7d85b6200c1634a798926155a213c9a70e3e183c52d842694df26ac49685f88a1f143c0a582c294db369c3d3450d8a2628a42864a6b934e233c40f84a6926f24dc4d54a6983b21932124c205072a011c12442c983b20b641644a6787562a722dfc1090b7e053a530c6570bf9297e3de8adc932326941fe8089061e26422dccd0f1b26199c69089191a7a24bc1efc34d0b710b0e43f888105850be61ef82f89463195c3234a2797e61e763ce8aba86230dc4188429d8cea0a72207c3e3081d289641f84e08b23346433385b312320d9c2c8499183b20fba482c65703891ace5f48bf3120a266a2fcc5f914ae17aa0e2c647145217f20dec1c5037a23021a1ccc90d6e1acc66e8cdf132233543a9866d0686288660f87ce943f248c4d344f99382))) (q (q (ReplayFast.packedGroup 6 0x2682120c4d509ae0fcc26589951452026c4cc845f139626641208b5a93972c2c40389a0937f2694178864d05b226820e9c1d31345160e6cd86e10dba36cc2c149ad9396231c4cd41d38522074a475c597036a17842fe48ad8d1a258a2d5c5ab132a132a438c9a7124a1534433860e8b5728a426a84cb121e295c04d887112f20a4c0ef85ab01362c2c40389a08b5714ac4e084c1134213340d485af036a219c44789ad03322c940eb86f50b561552447c9a70b57268401f85ab10ff172407d86f48b5f06a407e85af168d21c604d89a110e22c2c4034871934a1bac48986c30cd626f44e08ae0881725e420546878b2a24122bec1d70695155e4d282f1101d145e68c82a4895b073c1b888ea87db28641f6899316b90c1668289a30d1a0c12222c99b10ee223a08ac1150e6d0ec64ce8675073d0cd64388ada802b0c2430c4011888a21f2006c015001a00444d584b307610b7e2ab84c283df2b6c2568a330d0d039607289a4837b01bc24589bf165903964cd83b7037a2684072899f05e21f5c281896d058e26544d182df090e196449681ee81cb03440728843141906f643f857d155a268c43f8517133e22b44538293037a06dc55c89a1076e2bb41db899b066a0b9c17882c695db2dac4ca457d9342267c1db857d132a0b64212881b15e205d44ce4ab982ea266c4ce87ed13512ab61db896d134121fe1db887f133e000414984cb0c8e19644cd487f8fae265228bc8b505e2145a2becb491335145e1db8581132a2d244cd42ad902e145a10ac87f04290aa615682a912ed0da61fe836882af26640ac857d02ad2906364899a87770f9c4a783ba932f03fc4cb493793561da449b4a3785a226920a7cb29029d255632e8aac86ab369c36d83548b9f26645d785cf16e50cae5698ae6864f0c9c1958a948f9325544d4435d8f920d7244bca371339220e4ce807b00aa065235ac88313311ace396877e88ff26a4220847e8d631cb44de45899482269a19cc819112d059e35886b514663352049c99b165e040c27286b30672240c4cf8b9d0b3a024c4ce828d1326284c36480b916dd024e5978103173a13943598903133e0ce40498ab91636059c2c48baf0b3a19e42fe8aed0ad206a44d289a7134200fc16c837f0dea03ec2e44ab98cf21e5a049cb2f020613943598903133e2e7455c809307fa2692049cb2f02061394359833912062e74049899f0cf21e5a049cb1b0b0a245c4d2811f1342201c16c8371007e024c3b04ab9975e16240b38b1b0b3a1b22549c8031525289e55c8200931f28242c4441387ea0fe44da42e18ed612d420942ab934601b415582e104ed0a366008be91856289a049cb9d015e02844c7408b8116024c1464b7397722b725b8cb6d13411a0e4bc868304052dbe58d858496db26945b5c2d910352da66158ae680c301844d346b38d6630ac55d4b679bf20ee46fb4b659346087446a41fd8042006c0fe45c9819202442e449dd846a088a2b4c99f0ada15a447c859d09aa27721cecac3023604741ce42f987f20be253bcd191a0a34346938b17069a0a941b3865d0dba16422fdc5fb134d25ee4d082d912f500ae06480590055104e3fe841314cd0ec64d583fd0e0e0ec2317c99f0cea1922314c9a70aa206ac317862910a2183a035cc0d1845015602a806b051128be1498b62940f03ac5034a0d92da268a499c9331335281e0768a76924310fc4db8921123d259603f807b12ca2672501c8511385255638f8930883b233c20e403b8076101a477c74f159107f620381cf03f922f60f1870c8c0b0f9c1f18604910704140ad89ce831f267403d818f13360f9c1f18b32808b220c0224823876226aa022c88500891fae01e815f02751e1e037885a8e83200c50646098aaa22f430489c10de905ae4d3882302d619ba08ac1150e811986084874488a7198422984408c3b092c5014523934e296c3048787088219c43f585230a2106664e08b25044101863048a2f0c39014e4cc89cf0de6014c030819882d32fa40b4471b8b4a1c6a325c0430c95180e4aa867b11de180a4e1c9a7127a296c4e184ee8bd717ac4d547b1934626840ea8a070f6201041384b63896a1dfa5b0c1d509b52d7e1788ac887430f9c1d04b5d942602e22c6ca130b1a23a2139c9a3080e09ca5adc59d11e622da5acc06f10711e063b98780946f041451b4b5793420b9401f84be96a70f3c5a94b5586d60e341b44b5387c60f1242dc0a710b5072e3798152837f072c0df41cd86d607341b44b5185e20b1a5a7c1d703aa18222abc99b0cae155a0bdc259134105c60b8817a88f3267c2ca8478964f268c1e787f09603268c0368b2682f705ec2364151960204ea096c151025a053a598c1d703aa269c38f88190cdd2c7603d88d69613267c2ca890495ff33441eacadb07aa337a319cbe90c662ace504890294cb2a3c5324aad9b621b745594a03839e089a3c1cad7133e266c5018783120519165d882fd15ae2fe42c3885317ea191448143559b620d52553c8030c990a763fe829c9543248c10081c9037d152e07e854b147124ee2bd893b0de12a464cf876f0eda163c32b81c4947b26ac40c8a3c94cb16a4474899d0006284c1024a61934e205c47a49cf9332055c4e7815893fb267c2ca867514c127de4cf8aa1038927a60298061032124c64fe89a88b9301642e485f48bd7) (ReplayFast.packedGroup 6 0x26941fe881a8c3b18744d0483d934a0764403465586e20da2274c4e91341177e4bf83dd0bbd167e265811f133219e42cf41bb899619540dd4811874a16022e7c37b0b9e2e723fcc34513491fd618289188fcf21342f383dd946633421d6c5851435092e681879b1a09067e4d0824b0759065603d83dd033e06522e3c6d50a6e171c68c89d10cb908964d0824b03a2089225bc995099612da3e9c0c915311ed625a897286f70dec56e87b5130e263a3e7c99f0b3a15fa3e0c1a910ea2704061414f829e26622c7cbe91336279c2c785a918022b2a3dbc87511c51e761bf896089a729943ea440f831606340ac432987ae24ac269431783ae23c445b89730e9a0a4c2d189990d861bcc33b84eb005a0ca418b840e87c30f6c1f088108f2f081c38f88588f070ddc48c80bc8eeb2cbc2ed85d48ed31ef456e40bd88a202f20f0c2f10036078459e434585e20d12372ca6913490a7e0af815b16bd0a663798299053e25da352cd0d0d4905b6664816d13c215c454c465f934624f43154631800a18c229fc8570cbe14fa365c58d10a51a966c98d051346213454c86cf060a1b546938b17123224bc57146879a6e1a1a309c11f0c2626622cdc99f0b3615fa34acd930d1a34f44b186948d3b2a642dc4695925e1a1e32e891910251a1665a89a1109a179c41b8cd11696284c65e8acf0f39040e0818add0f6a261c435432b8d3a0caa280c5890b1a1a8c03585008cdb16242c686a310a61402322ca771345114e22989948c832064490416f82de267a31dc8eb133d184e4cf859d0afd0c9627f83248bcf33b43e945e599da1f9a2efcced0d95171667587e682cf217c0b345bf90be335a2d5c66d02cd165e61087ce8b1f308455d42fd85fa2fe2005c2fd001509a61348bf68b1b09a45fc458984d2002a2c2c5850c750dee504837a8887282434a410382060dea183c307135105a622181688af717942f340df861e037a2b1ca79133506be1f181ae823320ac08c42f9871e0be22a1cb331355039e07388fa8363026c0d84539967626aa0b9c173135514a6343899e8a2b0acc03f851483fb07840fe452781ae1a121afc76706bd140e07689968937082c23743618b3a126a0f9cc2b17620bf44ce8bff03e628243fc8ad706c113661358bb105fa13645048902873f2ec417e826b073e30ac3fc8ae715661362272c99f0d0e2e74436826918562824272839f17f21fe45738be915a50cae351832a8a032b9c3fc432b86561fe21b0c36115cd13fe081869489b32fe45fa8586890b207c278406b933a2ffc2d4806a87e72a3c5a685df0b190eb60e8857a873f002c5fc86a2870b0dfc0a14173905205ca1b0cbf9181a1eda1a0c99f041319d43cb41f397fe267400586a50d4616a45f58bf683bf2a3430241af87ce1fd2016c02d1351010e0d481c4805b267c0d78915149a1dbc3b6802d1086266c26c80430b4e0672021c99d0b4e2d8c25a88f111862c2c01889a10086077c4d289a106e60824227880706960b642c080970682249c0eb8223133216bc4dd811f0dee1d84543866e83bf2d244ca41b59332165c0ef416f93362d24249865902dd00b6016899a805f0234017402d933e1db43b78293006206bc48a8769149a00b41b08293134206d41c2837f12fa269c2a6853910c613ba0dacd1915021ef44d2829315e2300465a89a1041a00c45ce886d04d2002c6a189951636249c0ec844f15de276401f8a090cb6194c615857f165e1bd433d84e50f0619145d88ae10446024407e8bf90f9e2aec0eb81c7039206d435183590cda32f468189a71b26162433783af02ce150c22b87d3094207cc440886310d208cc69284851b4e15c43698d3b0ae60cd436a892f1a1a1b6c32e8d211b6234dc6e189191b3636b46df857907a20c8456085491b962c2c032858111522a4a016c9a1006226941cf844f05b200fc47881df12fa1c0437a8b490812222c02c86750582088c04883b7005a225c102439f950226521b0c57f1331077e4cc867903bd0d4656d81ef106e2d2c2b842418dde21ec34b41f59336124c44e41af8ede1db44cf858f038a195c4cd40c98abe03220c9ccc919a20cd208cc6eb1131038e4cc82b3021216fa06fcb0b061a2dc2043c9a71342268c0ea808681930d843e040c796ae268a03ec547040501d646485c48063026c2658995006226fa038c3511349019658587d8806309044d284d509ae0fcc26589951452026c4e588f1006216942958503098226844e0864d076e0eb426682ed035216bc0da89890212158c4ce888f09e22c9441a809104460e74063805901921bd4197802d1346290c10283af112e021429381af0326037c03e80e300ea01c2018c9cb11e209044d284d509ae0fcc51484cb0b56026c5178b63096a1b0c32085950d22168c08c8b630b4612d44de89c111e228bc3618691001226944ca89a105b200fc570864d04460b043358803138e0edc3b6803100c9046608c89bd11e200244ca89a105b214044ca89a1007e07d44e0899b073e1dd42998b211196269c13681d509fd14064d689a289ff14f410f41198a0213fc39b4065933607d4361800111e20fcc4d180650402041c17b89a712561b9446581b9023220f4334411993361c544d3816508da17b433781e90a6614a4309806f0e3e221c3a48003138a03d408c49cb8996265404d8b0b100e)) (q (ReplayFast.packedGroup 6 0x1e282800703b6020432c8a2909f6115433a899d000e24f40d789a9102e2cbc2e18bb109fe2ee43b48c010a0a1424338867b09262fa42b1822d047e17b44838bf3173a03f460487bd10d62b2c00885c31762002c59784ff17721da417e86a30cea1b2c65a86af0b2e16ac5ce886b0f7a37e44d289a109f628a46a187d7199230ac22d8a010b1e32f42ef8aff19a2179404381010ed6066c6e588d08203269416c82030202000408d881a820323c425a84f914ea0e5a008c3f109ce1f943f7810105d6110422582fb0aea23c400889a106320dfc52e4011802223c422088170d4e1b0c291887d03f22142008c20308561dec291885103f2131400841db935614e4263876d05262d220cdc11f072e02bc4664087934200fc16c831906fe0882040c00713521414263822d169212d442f8292800f14144d482811b2a269c2e18bb100162cbc27f8bb90ed20bf435186750d9632d435789a11802267427d85db145219c433d89a90926350c4d282b30cb2118422a800716320fc427380a705ce1f943f781010912066c6fc89fb185605dc5b485ab058e0bc466488f11402020465a8b2f09fe19d42e18bb117721da436589a7134a267415989a90cf619c451484fb0cb21154249800b05fa1a8c357800707e2139c080819b16d20b9c16382f1199228046008be917e630242d58c2b1bf21fbc3f284890bb62c642ea8d951a860fcc65e85df19a2076c49a878d049620bc5288d2f109a0c0c6d38adb0d9e372c04341db892628a432c84fb056619d459785c3176213fc5dc87690d96002c17e86a3196a1abc00384e70b6217b2040cb9d01261ef41bf84bf0d0215c465e8a5d1a062bfc2b985df03921664686848f1a4e17443698081126a20bc52883031b4e372c2e3408185d611341ff844b07d226844d3837f133a17b42f889070f3a0c7404085c1105a083c0d082070c7207e40ed42819356131c537876d05262d220cdc92d0cb207d4483819b125a05ba0cdc52901030bac17783ff0899001e4ce83e3134a36544d38cb51342124c6a186590fae0b6466480070cb207d407e85290f11001e6fc89fb02ee05d45b48b6d0b56280416382c1001e0c2429781c905da0bcc05780a3015a184c6d383c3077a1a24140828312f62a542f889071a06372c1ba831b08ae066c6dc8191000e020455e4795805a1fb23c7c22d0bda12d423e478986fe269401f82d90dea02bc16045998b7e1f9a05fc03f131a097405f43978b320e5c4d1474793420dac4d182d116ae07544b88b5910b5166640385990ba51c4e4d5884314dd07fe36d81fe8e0b1dbc537466397d22b2a1f9c58f07e6279a2a1c9a31a0a1e3a211c8f111fd100e3978cdf19922172088c11107c910064d588190a8502fe4d180bf0802108a04ac99d00f6186c4f4809488032aac0d3821c80a326741f180508357268c0ea83cf04f105364d48829130a268c32c837f0f3a21dc488890f13e61004201866303b606ac103814d0f121b0c10145b58b6a10b2350c03f167d19f640e892488db268c0ea83cf04e1100633e846d00de100233bcdf9006237da30fc9750525184e49e8a1f105d14fe59589a089bb26841b8834b10b5134e58582c68957035c070853e885f19e42c58b9d06f5106e26e802d123d0e9e4ca8b190bb60c921b9cd2d1a5e1eec04f87e10fb6134a1a8c3fd088d07fe46f8ab0836f30242c741a38daa24bc4aa41579b2a216434689191a7a366c57c4133985626643de826b159e18cc2c7412786da09b2059c52101b2265202dc15f008e016a043c9490b8d01161818b54804b1b0c4d28025134e0c0c4d0836b008a00b433589a106d60c0c4cf8031154a184c1b440459342269c4d183cf05a2021a01acd250da61b52012c6eb10be268c05989a50d862c2c0eb81b70d4e26844d182d108360b1c4018af506e223c41108691004a00d44d083a7096601044464035933e00d44ce8001134a1a9c4d189a108360b440eb83710442009438383d904be2c2c0938869023e26841b889a506d20e2c58586a713460b4416381d707b202ac1a5899511e2200c35081b7008a00d44ce86c3079a0f244d9899b0e2619640998afd0f65049e1f183c4816721a401a89a5008a267441886c30002055c37586771226049c4cf80b307c626841688b0b03461c1438384aa83472684478899500620b440d186690fee1c7c25d842e83e332d44d08c01173a1ef42b8835102d207a665f8572824f00d44ce86c3106226844d282d1008a21a4585830f024e05d407988f116a603f4348899b03d219bc2fd861f11021c7c1b981a903fe083c535899f0ec200c40048653164a07c4217c20f132a26844cd8b230cb21234053811f06e2024437987b682af20c436189110dd619da022c8f1008902ce00081d90e8d011637589a50d862c2c08a88031342217c4af89a2806b26840ab802d134606e448889a510622c2c16882c7100601144cd899f061600c433a899508f610240918035115602ca022c00110ae267c022899482af267c0ab89a513421b0c58582d1058e200c02289950cd60d2a0abc9a30dd61e52022c675006220c4361804511e224c2099c1a9134204543d98841085e0dc408482210266055a3d9c99b1256251423687b3040d21a64cc899f0b3a00c42bf4857934a0b6442b486390061ce242fc02d0f292166456830490af) (ReplayFast.packedGroup 6 0x268c16886fd03560a5c68287bd18560ff46e58cb51802196421d80c1110e13a437981fd039e2fa466484db15960e9450c8aff1bf21a92109c5c31762002c59784ff17721da417e86a30cea1b2c65a86af134a001c6158ae70b5619642668595173a21ac4ce8133197a16fc2ef808b1a0a16644d1801113520acc23081210ba20ff46e585050a1213ec5148d4302a605640848985102e165409085a508aa04bc4d082d10cb226840d08985021a3344664872f0472084a141c92b10e5084e27c88e4825f1234243871f0f5e0a4a086cda711e211542508817134219640d084bf1b2603042748adb1a1a2c7c6fc892b11c613e439584b50fe61b9a060c99d07c6083c4b28295109e2c3c524823e81170acc2e180110cea269400383f507f21964266810d0b4a16540908213145213ec4d08493034224f44ce89a9102e0f8c28486710cf61154478812f01820a6437988f10cb2268424981a1134a0a0c15a809109f21bac533828b011602341ec4283934a193416282d90ba5084e32c8a2909f626844d28007099a165424981a1002224f465a85c317622cbc5ce886b0cea267427f8bb90ed204cc65e800b05fa1a8c36586af18562b9c2d585bf0bbe26a425088170566118409085d10b4a0ff46e585050a1219c433d8d4305e20ac4664845511e233446d380c109d22b6c2e2812f0b8227041bf84f9093a364c39286eb096a187c2638df90f4e340c10987850a4504be49e84930cb211840ac88e3021223c440b89c109f21274392872b087604bc38f41a1807e029a097c435088103064ce83e3041e2594483823f109e068455140958602299a028c99d07c6209c0288095047d02fe1d586e28023170c5d88b2f09fe2ee43b48cb50cea1b2c4ce84fb145226844d380071a862694159865908c2116c141845b08aa170c5d8800b165e13fc5dc876905fa1a8c65a86750d961abc4ce850509f6176c51489a11b2a269c0038d43134a0acc32c846113520dfc00889a710520dfc263898116921694149884309921b0c33583b5074a0cca008c9a31a0a0a5c16881d50a522e744358b490b4a048461581330ba22b9c0b38cbd0e8e115c2cc8dcb0d9e1b546d380111bee106468c8d251a7624bc32e80bd1b62246436f85171562370c6dc8dbb025e22540af803d03e2054c51a8b19018202fa141c9ab1bf21334615847906fe2b9c5ce812110d617440998cbd0b7e26a41418bb1001613fc5dc876905fa1a8c65a86750d961abc57385ab0bbe19642668121133a269c3de8b9d13420dfc2d283fd1b9630042ed8a290ce219ec6ca84931b4e0a0458c85d3014e15c417387e50fde15cc0f784890bca1e9c68184be8507268c0ea83cf09b625c2140c9a115c21c2c033849b0ded019e0e481d105ee076438586f70e0e082c03384b5062d076e5708a5c837f1e542eb419b861206fa080c121023e1dfa003c0070b862ec400582b308c232d427d86750a12115422d8b2f133a13fc5dc876905fa1b2c35186af03b60404265847882031ef40cd867518021ef45d884ff17721da45ce886b159e302400582fd0d4632d436586af133a268c4d0896d1992269416884cb1a0a350c159865907c60a0433a899d134626844b68cc9134a0b442658cb51a860acc4d48da70202364c141811f0ba2207c49589a112da26942658659004a0dc45a488ab0526121c26e81d7039e2d3c2fd871f01fa083c5884283894224ac3de86751802268c14b8d051b962d242d28c2b02662b9c0b38cbd08ae166466886cf0daa1b6c4398d191a4a34ec497865d1b62370c2b283d1067e2b042a48dbf1b5a366c48c851707aa2fa456542819bf22fa456585970b56115c4d48da709420a042e8811f1856372c0a68d9303aa11b41bf80870f0d0a062508675180221ac4d189a5133a2fa45658df9134225b46648cb51a860a04250886b134626945f48acb1bf2176c4d0896d19920b4465a82971a0a350c32c800d06a20dc46c98c2b0b1e32f42cc8aff0d9e343436a8d27162e1b6c497865d1b62370c40685791b7e36b46cd89190a2e0c140e288b50f26138c57d82ff16320d2c0e3883c8503372c14089a313420b440d5837f080e25c2140cd93185605320cdc9ab1bee17ac4d4819b010217420cdc4a1134626844b68d1912562ec45978b9d10d619d46008cc9134a0b4465a82971a0a350c0cd8d19134626844b68cc9134a132c65a82971a0a350c32c87471b2630ac5a4813315ce22ac0b38cbd102a115c2cc8cd1106e1b346928adb0daa0a020cdcdcb185604cc5738167197a115c2cc8cd10d9a349469d892f06ee16dc30c89190a2e2b6c0cd83d4850334ec28b824b925e246432e8354829b34142c7814c83f3057c4d186fd04f209cc0e780510de5076e2e18bb1165e13fc5dc87690cea1b2c600899d000e268c4d0896d08b6115427d8cc9134a350c1598461134e365429481db1342269c1bf89a513460b4426583cf02020ef43d882ca83b726a46fb8b2f176213fc5dc876913422e7443587bd00160bf43518cb50d5e268c16884cb052e341432c8c2b169204cc57381210b4a059c65e85d10832115c2cc8cd10e8e34643678dcb1a4a1b5469d892f0cba0e046cd89190a2e2b6c57f819b89d21efc340414d997a166457f854282030044040c12116910046236806f134606ac37e85d102b2101c084803d0299))))) (q (q (q (ReplayFast.packedGroup 6 0x13e40b187250e5608543e4893111021f721a1c4b50406230436188a106861f221ddca1711e219d44ab881708aa116c38d89a505b2206c1608001061a022404d867f04060664329865b09462304288872b0f9224c42928440868706a42de433f91c2185433a83b108921f2425187de8673214446043298e4a1ca4529421591ce231410a42619b26369c29b86d519ba337c30c826115d10ab66158be902e10046008845482fb075c5b241719636263c4ca8acb07d905360ec884a802326544d189a9002205c41f189a5065205346e589a112da117c6d384430f7a2ec45dc8add0b1a23c41728b2f19920a5c68c8c2b1a86205c01f84a11a0a139465a84bf058e364c179817d16122e744c78acf0b0e2b9c2d584570d9a1b5436d81010e4a084c66f8d251a7624bc32e8db11b8615941e8833f158215246df8dad1b36246428b8adb19a204cc65e417d9b26372c58d844317722b742c689a3052e34144ca8df907822fa41e683c915a62b9c2d58a0108ae1b3436a8619125e34ec6928213109a044c4608909119e1d7c0be4101934213e40808221044602440eb843a82fb2e7454d414d934a268401f82e5023e0dc41a58b570a7e0ba40eb8991058e02ac53083ff078a0bcc555838708c900464ca89a502e2268401f89a913460b94478845b142e112c0be80111256253c19c87710ee621cc149820d106a29fc4dc4011932a268c4d481711342285c172803f11e2112c0be8dcb19921ef458d844308be2ec45dc8add1b4e30ac6a184a11a0a139465a8df9002237e44ca89a3135205c44d08a1705ca00fc478844b02fa372c6648b1b08861ef422f8bb117722b742c68da71856350c40b84a11a0a139465a889113d6159c41089fb165e2fa46c985d515a62fcc2358ae70b1e0d0c65e811308ae33442a1814d15b6157c66f8b9d0e4a1654156401198021b2c57385ab08ae12fc1658d93165e026c5f48bf3002221ac2ea8b9d1686195c27d864882fb269440b89a1007e0b941a58b570a7e075c0e3899110360eec58980f302fa03f407a84a70a7a22a43c9444b93421cbc4b3818f89f227720b8c99d13520ec433a871f08b605c20a2c145031e170221dc7150842081c10786f3088910d64e088f1102e268401f81990122088c0eb84210e2a081c10786f3088910ae3978735118110664c78ace88071c6c14143ff823e19521f9c4cb000e196432443a389661c2a1cbc9ab1052108c2e684c8870316942644171933a26a447888170e3624c40b887de86eb11ac2c7435783de34321a8c12108110b4e6968d2f0f760a843f0816c81173004045417d93521b1c478866902fa0b4a022c11f00890cce2d285fc865b269c4d488f11802372c46088cf173a21ac2c78acb197a177c6688aff0bca234218ec66314310c6e4d38817146105c64d488e10c2a1124251416582e205941034319836e268a18bc9df0e910c261e488b285ff06542d48a20829f041c0a742fd8612236a17dc92f0f050656567819485d70ff435e424b9a3226a44d384a117d2364c682858f159632f42cc8aff1a4a145c2d9824a858b025c55042b58b4a10620d6c99d035a104431c42b195b61792139c06107ae256a11fc09b0c8d084e392840283fb2b6c69d8d0d125e348434340819b4e1b6c5588dc31b6219744978d3b1a4a179456d88370aa202020dbc9a105a2075409f81ab12e223b41ec419598023024331859682b3268416881d5079e2d5c32584be827f07541e7896e825f00dc1114113997a1662088c8f10f69043665a89a119a22bfc56d87c5159503be3b3811881172b3c0db4081949217da008cc0900210146089811080232b2c0a6400b82420712003c0810b8619d44ce8461000e004451484fb134201444d589a50a0a022c4d185291352128460087bd165e2ec427f8bb90ed22e744358acf18120b4414b8d05103e24ac30285eb1a3237dc00582fd0d461b2c65a86af1a86196422a80ef053e057c37e8cc915f628842d584570d9a30ac0998cbd0b32349469d892f06ee04343f489a1034212fa086cb2f173a21ac3de8cb51802364c32e83551232145c57f8be9159503be47882b30cea26742e884a113460b4414b8d05103e24ac514865902a605646d383570212372c07788e9144216ac22b86cd026632f42cc8d251a7624bc1bb86db1562370c6d8865d1b260dfc060806f1072215419686ee81830684471408b935614e427b876d05262d22028c5c31762002c59784ff17721da417e86a30cea1b2c65a86af133a142427d8011000e350c4d282b30cb21184266859518562e74573812110d616ac2e88133197a16fc2ef89a9011601444d289a10116268c16885c30566196400384cd0cea267423081210ba20fe41fa82bb05da1f8c060815f0dfa25dc4d984db0a82073c38381950409030665a85c3134a001c32c84cd0b2a2ec45978b9d10d619d44ce84ff17721da40998cbd05e2332466889a100160bf435186cb0d5e30ac57385ab0b7e177c4d488f108aa022c682859913460b4400888170566118409085d10b4a0ff46e585050a1213ec5148d4302b20424097810c80a3084c4d186fd02be26841688817133a0f8c22a88f1027e0144037848d138a09cc38f83a30cc210ea028c15d02c226844d182d107f20fd432c80c1021207e402883a30de61c5c318823e818326740af8afb1342) (q (ReplayFast.packedGroup 6 0x349436989a913a6300456a8571065e1a720b1c4f309f60d4209cc4851355021e4ca87d7001a26ac4d4881902c6110c4ca89a508be2ec45dc8a5f08b6115466487bd125637dc4e985eb145a346409c89a305aa021c29481bd04c1021e00689ab1bee26943de8cc908aa116c22f8bb108862ee452f8163135224ac4e98a2d0bd6346409c89a31a0a1b2c6a18dcb090a2e7465a898f09ca06542d58457010e26544d0803f13462a5c0ea8ad4810f021c099811284c326841a581d705bd06f64d18b5682732c6c22186cb135223c440c8d4312562654548876d0ede210c0b28b9d052615342a38867131e268465a804312fa125c0ca84e5007e020c09c85ab140220dc05c897f165e05a43668cbd19a22b6c2f28d25037a15f41a5832f0cdd06f64d089a90942372c41a832f04c105963b6876f10860a4c4924163801a14e20a3ccb50225037e1078b30815726ac4a8840081270c7465f40879b26346414b864280e70aa43554067934625dc4d986f300da0abc13a400d932a00343eb401590a20182006c9a108be2ec450b845b08aa350c4d2800d037a05d40bb89a90f7a2654230803f07de026c0ec8b2f055a00541b883a300ce2c4c1b8899505b200fc615857d00e6180c04a854d102e25ec11185fb0cde232c45488810dfe18dc3c940739b4e2c4c68c89950afa2c6c2218be904d21ef45d88bb915ba2b4c573832b02ce332448682d9007e205c2508cb5069625ec65e81c71b261c5406f8cd10bbe340c24b8b9d0bce1b3469286d51a761b6c497865d1b62370c16f8df9101a15e46df8dad1b36246469b8d211a1a2b6c1ea81f701e22b42033c9a3038e2a5200ac00d037a30ac2218be904d21ef422f8bb117722b745698ae7065626541f7809b02ea26a459782ad02ce26942c081d905b22fcc22d8d4311e2332440b84a10b12372c0398443001a06f45f4826918561ef422f8bb117722b741958ad315ce26a465a85ab199228044ca89a502ea0fbc0ec8001165e0b6422d84551a86205c49e80670d8e1ffc04a876b0b4215342d2871b0a8e19f46008163197a33442ef80890bca1b3c00a8d03038e2d5c0cc88710e661e5c3c2835c802b37e449e8cb51b96265401f8be91a1a349c69d892f06ee00541de8327075e1a544748165051a0512033c443001a06f45f4826918561ef422f8bb117722b741958ad315ce26a465a85ab199228044ca89a502ea0fbc0ec800101360b6422d84551a8623c440b8d1900ce340c0e38b571b4e0664460872519be25fc49e8a5b1b26372c250841d15be024c65e8cd10a6e37e401688150e39019e221800d037a2fa41348c2b0f7a117c5d88bb915ba0cac5698ae7135232d42d584571a3233246e58995134a05d42308581165e0fbc0ec84551a8627b44788817094210745ce8093197a044c6688d250da6019c3928cdf15b626bc4978377010e26bc4978d0d1a322fa461587bd07721e54600817115322164345891908a21b746d38db10b2208646c98697161a14ba043cdf9010e2342033c8f1102e107449e82d909f223fc46088b715c20484033843480e732d44d18d05197a051c0e38b5708ae044c668819907b218046c988c101561c9466f827d15b60ae4000807315bd0ae66868df90c4d09f64d18d051856346417982970c46369c15c8df916ce0ea4386827d0a810b7e08f803f11e2040445a88a90583010c4fa85fa855b024c0b186570c5d0a3632b8b9c83df024437941bd935223c440b899d0e36115422d833e82f72864119858482c730ac58d844317722b744ca828d0116284c4c980b90ba9051e1c182e8828b2ec458d898f068e2b2c48b80f10fa9037e16f88f481132c6c4ca8adb07aa337466f8acb02f61d4c11985d480e70ea40de878080271be4062401197d20d1a006c013002226a4039899d08aa24f44fd800d0cae154c18d84910bd9003665a8443132a26840088b2f08be2ec45dc876900e61b2c4d2899d18562b9c3eb8cc91402004c4fd8d93104637e44d48da709ca16ac600845b0f7a205c2508d43173a263c567808b181232f42ef8cd10112083400680951b96346429b8cdf0e4a2fa419640899b2626946d388f108b6205c25082d91a86206c000830d0112372c0cc88c10e4a337c29b8d190ed62b7a009c995002226a4039899d1b4e139465a8443165e117c5d88bb90ed21b2c6158ae70b56300447887bd102e12846a1802d11b200c400488c70a52346437f8947173a263c3eb808b199232f448685df19a2004c17b8d93055a07bc2f28d250da61b540a280df1b962c1c54c8cdf0eae1c9419c4013934a00444d48031005a23c422d8455102e26544d082d9127a118440d870b002600040a280df124602240cc8a5b102a2b7c2f48206828b26844ca8011135223644d287d7199232d43de8b2f0886117c5d88bb90ed201cc4ce8c2b0a522e744c7808b197a334427286cb15ce16ac48685df005a205c68c893d166e369c60088f108aa00fc25082d91a860f141938d93055a04040f787250bca337c6928a990da61b545838dcb06e2047c2be83ff1152185c0a3815b028901ce4d488f108b6115440b8995134200444d282d90f2a1c6c19f83e310460eec08d800d00e6058c32b867f0581058e38d88f108b611544ca803f102e24f41a18a1711e219d44ab8455102e1354251862f0a2206a432d86f50282) (ReplayFast.packedGroup 6 0x1bd200fc995134a00ec4d48a9704ae007c03d82610dda2b844d081c90056010c2d280cd0e25098601d825700f626a44d28397019b0bdc018801f037e2a5c4ca89a105b200fc57081c9005607640d480cd0e320b8c1db8b6c84af2a5c4ca826d134a24b411786eb15c226840e8803f0f721bcc021879d09160a4a117c9a900762a5c47888ff0b9a0e5c0f7c9a105020b6401f85f501222c0a0e9c803167905ce28c84990a1905266928b06822307bc47140938982193201dc03b0b2a241201dc99d061626a40888829133a024c0df89a5134e24ac05580311346265416a87a505e2268401f80710fae204430e867f076a2c043798a9f035222f405b81410732075c07a803b11a904464ce89a9132a06fc4d18b56812726744d48111012626741854093973a21b41bd858d00d61ef44ce89a9037e268c14b8d0511e225444148cc91b963464615850115ce024c018856d1b4e2ec44c78acf1126059c0a384571a4a1b3469d8149133a26a40df89a3012600c44ca8a970cea2a7c4d286f904da0b544c68b268293269c6c984a114e20d3436d8cb51a8632f44978cd10cba36c46e1856507a20c8456085491b7e36b46cd8919054a2b6c1d881f6812730ac3de8b9d133a26a40df88291b9637dc05581731b2a350c0e9814901262ec4339860d0ade2d6c31d84b483a726744d489950156269c0df89a3134a0b543df89d307ae074c54b8675153e1be4384409390da0dec2c6806b15ce14044d182971a0a33244ce85a917fe34644c78acf1126059c0a384571a4a1b3469d86d5125e19743e88d9b12320a9433a83b100ee07dc56d809319a1086e12b8976816f291405b41e18b4a12020e1ccbf19a20cd206fc0df000e1964265864881bf037c2ca8904834b165432b892700e22682088c8290e4e086c26a8110816327240d381a505e2268c527838f07120874412828b016208bc02d416583c2081206fc9a101be30ac2218b9d06f616345f48ad315ce13943de80430b3a2ec44c78bf30c66163c0b381651a0a115c68c89a3052e1b344d481c3134e364c2508cb50226349469d834d04c2265406f8c2b08862e741bd858d17d22b4c57384e50f7a010c2ce8bb1131e2fcc319858f02ce059468284571a32268c14b86cd0386364c4d489a7196a044c6928d3b069a32f409c84a1134a06a400582af05b211846e58031074a18bc38c8b011b4e2cbc60085d109d21b6c0b8857315b60a941b3865d1b62370c2b283d106422b042a48dbf1b5a366c6a1891884c3350c497865d0dba369c13a421393460b641bf87bf04da075415f41c3932a26940b289a3007e0b6425f4165932a037c02185a70b4a06a400589a513520abc414846110861324130829311e212d442f84f90502269a06fc995007e26944d4846104261c2c0b289a301be046c146821881bf05944d189a9134a084c4ca82d908c2070c4d3892b007e20a422a88f10a5625f40cc88a10ec203f406f4219807e23c44be8ad482cb26944d482130432046c005865b0ca620a4496841b129a2654230870b007e116c22a88f10a5625f456a86f50b5e075c14682b9134e0ebc38a8609118a081c43384910b96059432f43158dea225c25742b9932a00fc16c81c901f607642e442ad85e2265401f83850f7200ac0f1805684332c6c2218b9d06f616344d481bf10a6300449689a50426265401f84e505b21ef46e58d1908be1154478877f176225f46a187250e5e2b544c78cb50dea020c3f587610122337c664819501fa21ec069820f0d6e280422c8b31165e30ac099897f1a0615c40a38cbd0d9a2a640c98d250d16199c2d9869706b60d9c6ce837708a236cc36e8218842711844d281210572070c4d38139135212846c989a3052e34146d38443173a0dec2c687bd0b3a2ec44c78acf0b0e139468c8cb5055a11840e189a7196a23c42508d9313460a5c6828443173a0dec2c687bd1762263c5678587132a20a46e58d19074a30ac57385ab08ae1b340a889c109f210ac39282131a86332466f8d250daa34ec36d892f0cba36c46e1856507a20c8456085491b7e36b46cd8919054a2b6c668813319790ab605581951a8616ac22b86cd0daa1b6c13a8d3b1a4a04cc0894151934600fc0a841c39346265401f82d9147626341c28a39055a1fc4385831503860e6215cc5a50b4e26a438989a50572269c09c83f507f226541578031105224b43028843024200fc16c84550636058208bc2050de6041423a88790f82075c08b4161827605844ca8aab0ec22b0c03d882705760a2218dc8f1125a20a44e084f9102a296c38e84b4857326944d482af06fe26544d285a50b4e26a4389812108c20a02157c99d037e268c41489510762265401f82d908aa23c42318b38855b1c443b242a9908624fa146c99505b2071c1cc427d81f203b411942759b9637dc5588d4311b9098626a893f0a0a1be20dec99513420b6401f887e8057265416c803f06fe28fc0ec802a8187057c52787eb005227040eb80c281ff305c2818c1481db008400f84e881d703ac07681f681f303e407f81f682c7005c00c84e88273021c08f8137810e265400685eb027230ac4f281210f7a2e7468c89ab1256207c6e58df71636268465a84e5007e2cbc0218d430fae332422f852b06522ec426c89c119be2b9c09b86b7140225fc0b18b43153632f46688adb0bca))) (q (ReplayFast.packedGroup 6 0x17d456a8111030e075c03d853d02de09820f3c9a71b2605ac25089c112fa205456f85a50b3a133c3b784f7176209ac167807f0b1a214c6158b2f15ce1d2c18d886b0b5628040fb80030d0a022c22b8d25197a1b4466886d515b634342d98d21125e197436e8149114634dc48c8d9b1b66370c2b283d106422b042a48dbf1b4e36b20b6c9a91052268c496841b128e253400f84930cb223c406f877f137a23fc2e68397108600c4324810f134e217c30f86ff0a0e214420287e503da12c20a4c021020a064420885f0821f007c4d48397006226944de89c111e223fc414892d0836251c24981bf0cb209b4117820f0dfe17c40c381f50c3618e423e82ef08ba18f200fc9a911e220a406f8995003e269c49589a1007e043c08e8121023625f429582190982088c4d288cb03ae002c02186530c1229ec15f828d0836268a087c9951352007c4d389a1007e139465a892b0076077c2508d93173a21b458d837b0b1a1ef447888291992037c6e58d1902da0a5c17282590dd61bb46a18257138225f440a8adf0b3a2ec44c78acf0b0e2cbc08784d5003a245c03d8295106e157458782890d6e0bfc4018a010e7225fc29e86cd044e1b545a785930cea300461581f10ae2369c2e28148821f26540b68259173a21b41bd858d0f7a26a400f89a7134223c406f803b04ae25f42ce8bb1131e2b3c2c385a50dd61bb44e08adf1256350c14b84e5196a12846c988291992372c68c810f173a21b458d837b0b1a1ef44d4801f134e268447880df007626540b6825904ae25f42ce8bb1131e2b3c2c385a50dd61bb44e08adf125620546a18829052e139465a84a11b2633246e58d19037e1c4c4218a5b18020654018878b0b5628046158b2f093220840f8857113c2171454c897f1a4a1b3436a8da7160d043e682810f1a0a2e74436837b0b1a1ef45d8898f159e161c4d3892b102a350c14b84e50942364c68c803118562cbc57385ab08ae1b3436a82af0042284c0ad81e6855f2e744368b1b06f616343de898f159e161c5738a011a0a265468c84e90172213454d8d25197a34ec668892f15b6197415286dd1232366c6d98dc30aca0f441908ac10a9236fc3708697055e1a2a087c9d30bf2065408785ab1402115c36686d505720084509815b03cd0afe4a689470c6e219439c41499532052215ccdf71a0a167414b8cb51b2633246e58d1909d221346928d3b125e19744098919054a2b6c66881331979079e5ce886d06f616345d8898f159e161c6158ae7165e34146c98d1917d204cc65e814719a2349469d892f0cba1b740f38cdf01f203ac4f0872309061264285850d0c7e28aa0f3cd051762265401f8d9316362e7468c8adb054a24646cd8db31b8615941e88321158215246df86e10d2e1a2c54c814501923004119867503ce1be455a42af97d21f4a12bc829134e24ac4d0803f03be23c456a88e503ae1c54157801d00f60a5429e8256855f268401f8ad503ae0b9404887610de621dc4a588a7008509664d4801f134e24ac0b6803b03be23c406f81b9132a007c4d3816d134a09644d488f1003e269c4d084f90b9a23fc495816d132a00fc01d81df01be0e5c421803110be1034245878b0f6e01fc37e81ea84b334145ce886d06f616343de89a910522d6c5d8898f159e161c4de829709ca32d44958d93199200ec06f8d19010a37dc4e98c01032a350c60485ab08ae1b3436a8c2b049506e603d829503d504060dc8554810b269c49581df105223c44d084f905ca00fc0188259020a056c2758875010a03d438c847b032e04044728199076e26ec0e382c884b3268427c82e5007e0abc0af86f3039e087c12c808d03a61012157c9a109f20b944d3892b007e1edc03789c5000604020f5cb0f155105b64ca89a9003e269c4d084e5196a12844958d93173a21b458d837b0b1a1ef44788829199200ec06f8dcb1a32268c68181bf1802214c0f586eb0dda350c0b589c112fa205456f8a5b0b3a1dbc5d8898f1856065404585ab028e115c69286d10daa2cbc3a588210ae207c42d9816d03ee2a6449787bb0cce1a2c32e86971232160a0b6c9a9003e269c4d088f101be00ec4ca81eb02d625f42ce8bb11256270440a89a31052296c37586ed15be20846158b1b037e2cbc0f8876f0e96364c6a18d191a06139465a87bd173a21b41bd858d10a6263c0ca85ab08ae022c0a38d250da21b5460084a11b960abc010816d1b4e2c1a157c01f1b2634644d489a71342139465a81bf0f7a2e744368b1b06f6163442988f112fa16745d8898f032a16ac22b8cc91856022c0a38d250da21b5465e8cd1125620a44e08a5b102a30042508dcb114620dc69d8adb104224bc686865d1a421b7469b89191b362cbc6d985711b862a642b2868b07a21a5c19086e1158909d657b89d482d71bb426086eb1052269c49589a30836268401f81df15aa088c0eb871504ea056c2e0853d00f609842d2816b0cf909d641489a71256106c275887510ee185c2aa898b114e219c3d4416b90ce05aa130c6ed134623c425a8843091618ac1538257961e218c14441eb935220a400f89a71256268c20d8947129a23c406f89bd11fe17341cb877d1196210c018885f081a122c37f89b70ff610140f681eb0961007e4ca801f13462d5a066c9a316ad007e54b8995134a007c090811b13422b8401f80430572) (q (ReplayFast.packedGroup 6 0x33446c98d43052e346400a8d0510da16241bd858d0d46263c56785870d5e2b3417f85ab08ae1b3436a8a010942372c1058081080e26844d981f90a82061c083853d025e0802040cdf70101029601d8021134e24ac0ef804b1352007c4d084cb010a20a40268a370dda1bac00c865911e2037c2038289161e200c39c809f1256077c4148407050e132c4d08a37059e1964060886f0a32146c38f85f1061610440c88109060d02361498b48800b26841028005039e12ec1ec850d011a074a04fc9c1139a205456f853d02e6089c0eb8b4f0ea21c7c25d8560802b20a44d3892b0996002420d8947009e174c3f287990fde06ec2208014809b00846c9804b1a86021414b8d19135223c400f89a713421bac376804d1a0a33245ce886d0b12006458c837b0b1a1a8c65a87bd0ca22ec44c78acf0b0e1abc0b186b708ae1b3436a84a1159a0bfc500884d1a4a34ec497865d0dba2cbc2ed8dcb02d232f46688adb054a24646cd8db31b8615941e88321158215246df8da71b59021600f89a90042269c02584cb00121bb4375892b0032196447888291346106c4a3804f09ce174c3f287ef0376214421f881515be296c0bc8207025604a410a404f934e146428d851f0a3a1c7c501404d8926269c49588290006057c01e87b71382205456f8a5b157d012e4d48021134e2684495803b03be006400f865911e220a406f89bd0efa13e44658029134628dc02588f1134213e447f800302be00f443b87b7088a2cc4243809f0e7a28ba025c02f0422056c05287370ff600244788829037611fa017c9a30996268427c840703d601fc03d8205138a00140e7806f030e12ec0d080c10a1a087c401802e8053132c4de88cb10521df449586590926106c23483f10fca06ec21f40218032007c32c89a911e220a401d80df152e00a404289a5134225c457581d505a208a411084cb059e1944080810d003a00842e889d5009602ec026804f04ca0e4c49c826301960e42086c4db07ae0e8416881d5080e20e41218187014e12ec00289f1040a200c02f41018a32123442d40cd93420b440ea822915d625c41e78159036e04fc0d587630a3217444ea828f1272012c05d826304ca0132052c4cb0cb21afc36184bb081a121c060409f83122682042c02913522a5c00c801f0cb220a44968493134a106c4a6894713420b440ea84cb097e216c332893b00d2146c28f84170f321fbc3c8863714561afc23840299352007c4d180290dd6027c01d801f1352268c0148981152e268437784cb059e20a4496841b129a18140df80190cb223c406f802d010a24a40fa8907082215ec05287e50fde083c03d81910212191c2d286ff08e610fc4ae82070eb2075c13040a59352268c0df801f13022a5c01489a10dde00ec26582cf003220a44968605010a00b432884930cb223c401182050f1e2adc0a4409f8e0a0a4c5a440858996268454b8659000a07444ae893b0a8e023404f84b50e1e13da014c9a91052268c496841b128e00ec302801f1302124c0df8a970cb223c45ad88ff0b9a0e5c4218031059e00a42e689a311e223fc42189bd10521df442288cb0fca06ec21f40299342021401186ef041e24a40fa890705de156432483e90359008e4d086ef010a1bcc102813d047a04142e889d5004610440cb802903921c1a042c9a103a20cc4052893a8033007c4d488f1105200ec06f816d010a1bac26086ed16ae26944d089a704ae24ac0ef89c109962b7c0668019041e01ec14a806d16022c3c1448277162a200c0eb8b4f0e7217ec38f80fd0db204d451e860707520e943108b6a8033037c01d89a9003e05b404286ed16ae268412b88f1134e1bac4e08adf019a34145ce886d165e040c2c687bd0ca22ec44358acf0b0e121c495881509ca364c65a8d43052e332468c810d0202056c08280210032132c167892b03be268401f84c10cb20c2c4998983082203f40cb8141076e02bc212410193a630040ca85ab1402115c36686d5020104360b6808516ae364c6a182971a32037c01d89a9003e1bb44d0825711e2269c37589c115be03346828cc909ca13a435b84570d9a1b545ce886d165e040c2c687bd0ca22ec44358acf0b0e128465a8dcb18560c2c573808b197a051c6688d2515b634ec152892f123219746cd86dd1b66370c2b283d106422b042a48dbf1b4e36b2080cdf71a0a364c65a8dcb1a3230ac0998685197a349469d892f0cba204c48c82a517d20432066c48709960b3c478897d0b4a269c49589c1102a00240ef8659037e210c24e84f702f20c6c03f86ff0c92000c2838149080e2c3c39c87590a661902042c16d135223c401d80df019a269c49581df0372037c01d89a9003e05b406689a7134a24ac04284cb001220a449589bd164a077c4e085cd11e223fc3bf849308360e5c42187b7128e217c37e86ff10a2187c3fd807f161e1cda042c4cb001226f459289c111e223fc04285f9145a251c080821102b6111437f88510ff614cc202410185aa269c4d086590202006c14881cf138a090c4c180fd0d4104064d3892b0de6081427584450f6e000c243871f020228ba066c10f019905b600f8659173a21b43de89a911e220a4664803b01be372c68c89a31a0606fc4968493180218140b686eb0dda350c4d08cb509ca079c4d0803f098220a44d1892d0c0a124c32c8a9704da) (ReplayFast.packedGroup 6 0x26746648d43008e269c6ca8be917e6224c0b3814708ae0ec40018cb5197a334433a899501021bac0428995007e0b6468189a3000a37e46e581a900b2226c4f08adb1b4e1e9a042c4cd0c5e135414940039a06011c6a18d951a322e74436837b0b1a01ac6158ae70a0226544d38be917e6224c0b38457028e349436886d506fe00fc4d187bd135223c44ce85a917fe33240028df91b96108c0258bb1131e2b2c50c81c31a1a16cc690892f0cba1f446cd89191a6e1eec15086f30006048403a40818136025c37c802a80eb22dc415819c8097108c2ce874d10561ae2023cd43134a2e744368b1b06f616340358c2b15ce140468189a3000a26a44ce85a917fe33246fc8dcb1a32205c38d893d196a16ac500845700961bac25a820b165e0ec433a8979094618bc224843903522fa42f081f717e621344498d25197a1b440238cd1125e2b6c1bb8d0d00560ebc34a8821075900ae4ca803f05b20dfc0048091091e00aa025cc2b009626a440b8d03173a21b41bd85010b1a01ac5738cb50b56115c6a187bd133a2ffc0028df91b9634643a68bb1131e2b3c4498147197a3494368804d9762263c2d48cc91a322fa45658aff0b722cbc0a2404b9a32340c5ce886d06f614042c6806b15ce26a465a85ab08ae26545f48bf31126051c69286d1197a23c427c88171a8600fc4d187bd133a16a45ff8cc9000a37e46e58a530e9a04845d8898f15962bfc2d9892f06ee2cbc0a286670d16246422883630d2e1eec15086f3000734b469787db04da21dc43a887b000617ca023cb1b132a346469d85b31a5a34bc15087db02f6070a01dc52d101200e62b581fe805301ec14a88d6804700f412882d103aa0dfc1154021949e1aa43f5401f8f4a066c17b8707029900661ca805b0409002601f837f03922a52002c9a9105200ec00f8005125a1812002c9a9134a001400486590016194400c803b09960b3c35a8829003e18141d0892b134e2a5c4d0874f16c1007e4d489a5000a002432c800b0ca2006401d84cb059e1ad406f8b5f008e293c00f823900fe26945af82f1134223bc01e89c100b61ac4290850c8013265400c8039007600144d48829003226944ca804b00420bc4026803b000a26a44148019134a2654025802105aa037c2ce8121004600ec1598995003226a44d282d500960014178800901be048400a87190df200a432d86f9105224ac4d08b57007e23dc43a80fd1382183c358850e8053269c54b87bf04da26340b240238d6a008c30283a112562c044d3802902c901362958043138226844078ae1007e025c0e3848f027500e62428b57134d00a6058898c80471ad44d282f116be011c5278039003e0e3c1c48239048a01fc02d828b0166035410e850d034e2914358402185aa0a7c0af815b07422c040b2401f900a0a7c12281528033268c00c89a90096132c32c8829125a106c478801f0b2a01d421685b511a62b1a00fc03b000a26a44d1804b0996196438c865100161ad424989a5003e012c32c803b000a26a4005801909961c643288829125a18140148b490dda269417881bf0b4a0084389807f01ca0a140478883048e09140e5401f934e2a5c4c08b4900761c644d18829125a18140df80050b4a169c3898843134e0bc44d1892d1342008c377888309c20edc1538625058d006601d800513522694414892d0c0a069400c8005135200ec4d2804b0996196438c8829125a18144d0801f00e201fc01089268033269c00c404b800a26540d2803b000a26a44d28995105224b4302804b135200ec00289a505e22654026809b012501360268995010200144d282f113420b6441d803b000a26a458489a1007e26943d289e3056620a406f87010f9e1bec37c85a50b4e1c4c42180c3010a01fc39d82a90e620782042c03b000a26a43e78b09134a0bc4414892d0c0a06fc4a18285011e1c1c1238317022d02064d3803b000a26a458489a5056620a449686050df61be44ca89a1007e2a5c11282ac809b20a4496841b0c0a251c4a688f101be268401f8019003e01fc010852b089e1acc4be82191196231437a850d03ae1f7416185548097269c00c40218b4a169c42182a9114a078200fc9a1007e0b6417888f112860a1412382450462088c4be859d029e1b9200cc9a1007e0b643d282f1152e17d4570819f047208c40e48057049227fc08d826c802b026c4074005800a16544824005803e1964005801f00961bac002848705262d22002c0211b26350c04282971a32037c01d89a9003e00644d389a1099628dc02680151a0a2e7458c837b0f7a21b42c686511762263c567858712562b3417f8cb519922cbc2ed830b02d2051c6928d3b125e197465e8cd10b121a8c35785ab08ae1b3436a84a10cb2372c040807f00f6001436e8d931a32029c28c89e115b60a9448c8d9b1b66370c2b283d106422b042a48dbf1b4e36b2002c111138220540028a1317621ef4600816917d215dc0e18da718560d1c322408181be26a400f8021134e012c37586ed00762684414892b010a132c51b81df059e013418580190cb223c40a4840705122c3c4018739013e007c02586eb011a013401d801f0cb200844d3892b03be26a44d084cb059e037c4148085146e19441858149080e2c3c478828910061ce44d282ed05e602946648cb51762006458c8b9d0f7a2cbc2ed8169197a)))) (q (q (ReplayFast.packedGroup 6 0xec36681a280771ef45f48c01199234640458acb197a2bfc66885e51a4a16ca001cb2f0006268c14b8d191a0a265400789a71352139465a8c2b173a1ef458d800500662b9c2d584570d9a364c0258bb1131e04cc0a38d251a760d346fc8dcb1a862e745d8898f13460a5c6828d931856332468c8be9026632f40a38cd11a4a34ec497865d10262464152802795b6070c07c80ed004d000e597800f134e26944d4899500962ec404f8d03014a369c14b8b9d131e00146a18cb5199230ac3de803315ce28044d084e50b56364c6fc8dcb1a3204cc65e8cd10bbe1b3436a8003122e03c401d89e105623492052c995134200fc16c88170242047408d852b0332010c1464003999233445f48bb1134e24f465a89a1102e2c6c3de8b9d000600146fc8dcb1a32157c0648aff0bca34942dc808d1532300407c80eb0c2a029439f85ef092a20dc07e81a912d5029607580f9134e24f4248879f1609012e02587cf0a8a135425a409f965e26546e580051bf230ac5ce87bd001e2c6c4d389a1196a00cc5738d4317d20dec4c78acf09ca16ac22b8d93199234641ba8cbd028e334469286d10daa027c5a18b41122e03c406c852d13c215ac0fe409f9b261b546648d190abe032457f8d0d0b6616e4690892f1532197466e881306e6246a01ccd931992346465e814719a234943d386d115b61b5401c409380860e72047c59d11f2294a01dcd93134e2d0c5a080d9007500e66c989a702c603ac5578038811b2ec46648171153203b46648a99028a03e45324047963626540e18adb04fa15c2019c86d06f6163442985870ad22ec420c400f801e2682013c2330191003e6158b9d10da023c02389a9134a003c1b0826b0d962b9c1cf87bd1762009c58c898f0116059c664890d0bb6001414b8c011bf2372c68c8da7006600140018da716322ec426585db03aa0a5c32c837f0f7a2e746648df91b963464249885b0a36350c5978571197e070c66885df0bca1b346928d3b125e0ddc05e89190cce32d44b88afb17d20d1a019cd0508ae051c3668d251a762cbc2b881c3054a0d9c1bb80bd1a862462013c9a5001e07541bf8ae0801f023c60080470cb226944d48b9d10da1ef46158cc9000a37e44d18d03001e1bb46a18cb50bb60d84540800b176209ac1cf85a50d962b9c2d5845700662e7443686cb15ce32d4600800513560dfc3de8003199237e46e58d1905b200fc140826d0bea2fa4597802710f621ac366808b1596051c65e8aff1a4a34342d98d21125e34dc1bb89191b4e02f2019cb19131e022c0a38cbd1b4e2cbc3408aff006501d64d5837f05ee248c10086f70a5e24ec0ed83c7082a13f452489f112b9003e02389a30926340c0478c010cb200144d48b9d10da1ef46158cc91bf2372c68c85db06c22ec4135839f0d962b9c597886b0116059c0a384571a4a1b440078b190ae2070c68685b31a42350c497837717d201d46ca81570cba1f446cd89191a6e34b469787bb0542023203ac8f1127a11f42f640339a32349436885b3125e0ddc6818d0d1a42268c6e580bd123234dc4b18cb505a5003e68c8d0318562e74436808f008e0d8413586cb15ce0e7c3de8bb113522694597886b0116059c22b81471a4a1b444d184930cb200144d5837f00060bdc6fc8dcb05b206cc01f8d430126365436a8075001e047404c803316da1b941368aab10f60fe41768d3b067a24bc32e86dd1562370c6d38db080eb00144d580031352269402382f70996196447886470c92001c04f84150d8601d4149409f85b21cdc40186e50011024e478893d08fa17b2047c209008f26540238b5680eb082c491852f0401011e68189a318562e744368b1b06f616344ca8be915a62b9c01f89a9134a00144d5800305ee139416c837f0f7a33246fc8dcb1a32350c59780751802011c3768cb5001202442d581d908ae06f40d48043001616942ce826d142207bc5d880c902d21eec54781c3028e1b340a28d250cce369c2d982fa808f01d460089a51352000c4ca8b2f1a86340c6158b9d10da0dec2c68be915a62b9c01f84e505b223c41bf87bd199234640258bb1131e05c40998cbf038624340b381470bbe349436885b3125e0ddc0238091000a23c46fc8dcb06fe26541368d190b6624bc6868be9007e0b643de8b9d199232d457085f5084229940a286670d16055c48c832f08a209041b14047800a37e46e5812114a636546d3804680eb269400289ab00060bdc4ca837f0cea01d4375800903b206f40d48333009901d64d289a9132a00fc16c88f106fe108c03a8121012234646818c2b173a21b458d837b0b1a26545f48ad315ce13942d48bf313522694002804b0c66279c0b38457028e34943688bb1165e350c4d1803f05b20dfc3de8cc91bf2372c50880c915a2070c68685b31a4224bc1bb8da7017a246469b8667196a0dcc2fa408d8fc21f6c4f08a65057901364bc862e8007000c32b85950389000e4d0899d041230ac5ce886d06f616340358ae709ca000c14b87bd000a26745ff8cc91bf234645f48bf31126059c486804d132a000c5ab404d996a32f42ef86cd1a86332466889a717d230ac6e58d190ad22ec4026898f1a4a2b2c57f85e4810b160440186828007000c4ce8208808f346469286d10daa340c19b89a2800726845ce886d06f616340358c2b15ce140468189a51352) (q (ReplayFast.packedGroup 6 0x1c7c0fd4015802626844ce89950996000c32c883308f226944d589a900060ff422389a3008a23c44ca849306060ef41e583d7099619644fd864902ee0f0c1b583f3023e0ffc03a8387071600dc531815d12c1004e104899480171ab42764005840212cc07a80f28007000c2ca89f68007002c4d18003002600144d282f1002a1f3a002c9a9002e364c6a1800b13460a5c68c8d0509ca32d46158b9d10da09ac2c687bd17620014597886b159e161c57385ab08ae1b3436a89a7094237e46e58da70db62ac46e18db10cba24bc69d8d250266044a00bc013006a000c00289ab0016268c00f89a480272654009859d0d91004e6158b9d10da2c641bd899504121b2c573866d1802176c00289ab0016268c14b8d05006a0f8c3de80031bf2372c68c8bb1131e022c0b384570d9a268465a85ad022632f46928d3b134a350c1a282d1125e0ddc009837f05fa1ec457587070851004e6c98d19125e19744098919054a2b6c2b98b2f0ae1002e4d480051356269400182f1006a0f8c4d0800b00f6017c0318943002e1e94038803f05b22a14383809b020e01545a282090025005e00289ab0006269417889a100b600d417c800b07c6005c00e84e105360a8c4bb807b1286015c4ca86590996082402a81770c921c1c24786790092091423a400b800a26ac00189a505e2268401a83e300721e94038803f05b2026c04b87cf0166269c40b84a101822c6c05a800b0072268400289ab134a000c038809b0f9e00d405989a7102e02d40608b1b127a12846c982d9007e16b465a8c2b173a37e46e5811b007a2d0c5a080f101421ba429689c10e3e296c05e84ee8017289c00d812106a20acc00581a90a56270411183150dea08e411d81850259006e0018035000a26ac4d282f905e2268402d807103b2078c14582990166364c6a18c2b173a21b459781030b1a1ef404d87cf176221ac567858715ce02d40458cb509ca16ac65e85bf0bbe029c36a8c01134e00fc6fc8dcb0036084435a82b30c921f0404f86ad104207c200dc9a5134201c40ec80b31b260b6401f8cb50176070400d80d2817b154441040b5934a268400289ab000601c404b809b05b200fc3d282f100b600d417c83e30cea2a7c33f86f9017a00144d58003134a0bc44d0805b006a0be41f18107016a062c46b82990f8223dc0eb80f5046d02f60ec8a2703c6062c05e40c1800a26ac0018035134200e405989a500e2026c3e7809705b200fc3d282f100b60be41f18659015e030400289ab0006269417889a100b600d417c83e3020e046c38c80b48183076451381e305160a6406081210c8d03064d3893d102e26843b088f7016e270407e81d70d5a13bc1ec8885072a0fcc25d85150d6902ce4d287a505ee030201cc9950cb200e42ce85e2807300e46c98d4318562e744368b1906f6265410486cb15ce1ef45d8898f011632d433685ab197a16fc2ef80a70daa300405984a10bb6001400189a11bf2372c05dcbb10b5a350c3de8b2f0ae215cc56d80b1125e197436e8ab11b86369c6d840b19a3202c202dc9a505ae0fd4163403d9a8621b41bd86cb15ce1ef45d8898f011619b42d58cbd0b7e177c05386d51802346459785710ae62b6c0408d250b6624bc32e86dd1562370c6d38db08073265410485db0996196458c8003134232d4615803d007216745204039806a00144d580031bf2372c02d8b9d10da0dec3658ae70f7a2ec44c7808b0cda16ac65e85bf0bbe029c07d815b020a284c17b8c010b5a26941788d431a3200e46688b2f15b615c40408a991a4a199c5f485b31232095434d40b38006268465a8035134e365401e810502b603ec00289ab006a0bdc6158b9d16320dec4368995041219b43658ae70b5630042ed84cb0cb2000c2d689a505e2350c3de8df91b960d845d8898f011632f42df85df014e1b5405d803900b70484323403986fe04f401b8aa11162242c01c403d93420dfc4ca8493099619641ca86f103a2081401e8b3500b625a405985d2816b1ad405a89ce8183269416280708177350c68c8cd115b6020469285b3125e19743e88d9b1232199c54c8b2f0ae102d60af80ba804326841ca803f102e0814379801914aa008429d80b50445015603d80550eed02f6145828500ae063414c89ce81770a642704035806a26a2058c5b301023492053cd190da21b3469282971a06044a040c5c507ba179201acc2b173a21b44ce820906f616340358ae70a0226543de80031a3202044d38d930942268465a85ad0b56350c038809b0f9e2ec44c78acf112632f42df85df006a32d461587bd173a26741bd898f159e224c65e85a917fe2b6c2b98a1917d22b2a01ac5c5006a027e4d08003000a16b46c98df91b9634642e28d250b6624bc32e86dd1562370c6d38db08103267410489950cea000c4d289a100e2020201dc0d701c2169c3d64039848a0552007c81709e1000e001859513ed000e01c89a3052e3464682800306c20e7c0078cb518562e74436809f04d61b2c57385ab08ae1b346648a01176230046c987bd000a37e46e58d430daa2cbc435808b007632f4497865d102624641528aff17d22b2a04fc003041100e600789a7135232d46648c2b173a21b4001836104d608243658ae714020e7c2d58d43176212846c987bd000a37e46e58d191b4e2cbc435808b197a177c01c8d03052e) (ReplayFast.packedGroup 6 0x27c416f80350f42011612b816a807b000c1fb83fb023e00f2016c9a1002200b404d8070805b26840018037003624ac00a81df023e00441b8803f155626a44d2806505b20d2c1788705147a088c51187d705ea1db412783f7005a01140d487190d6a2892022c11f01062aac3bc8761107e2c7201cc0371342004401f800306e2047c4d4801b024e269416c80390996026c26a84d70062039c14980430b9100e64d080110006269408f8037007e00541a5897b065e28e40d4801305ee215a01bc003023e00444d08371007e2aac5ce886d0f7a13946d389a9002a006c6158d19134e36545f48269008a132c04d84d509ae00c433b89a51a86201c1bd83fb07ee00e45f98ad3037e1c4c57381b100e23004597833d199200dc07483b30eaa010c2a54037976200dc0b88375038632fc0b3890d016202042ef892f1a4a1b4436a8a731232199c65a808c808b26944d389a1002200fc001801516ae25ec4d180450036269c008800316ae268c49689a105b2047c01f8371002a2c2c1fd83f7002606bc01e4045907a0bdc07b8123002500f60d4865902c100e64d181d506260b6408f8371007e2aac1fd83f70072209446a87cd00de0f4c3ce821b0e2100e6507825d043900de5ce898e805f026c2ab402d8eaa15fa012cb0b0155005600d89a9133a00bc4d3892b13a600bc4d3802d1342000c08f899d0cea00544d4801b002200dc011802500761c6c042402f805a268c0088b56805b006c4d481bf133900562948011134226a4001801b1616269416c8d4309ca26741858b1b088619d403b83b1015636544d38df71b4e16a45ff8c2b1a322e7400e811f0b1a2fa4093806b17e602e4573889302ce005400d89a9037e267200ac9a31a0a084c14b8457028e1efc3668d25165e226c36a8d3b0b0a24bc50c801514e5006e00d859513ed006e001811f1356004400d89a3005a00bc4d0803f06e22aac01c89a5100e026404b858109660bb41ff8309077900e600189a106e2004401f802d1356006c4d1811f133a2694403867f0b0206a443a82f305da26cc0a84037800627e44d1402f86de0ba2016c9ab00060ff44d2401b934a000c08f89a90036269c0178023005a26841b88011007e24f416c857d11e2205c38a85811006088c4f88035080a22a445a82c0806b00fc3ae853d040e056c222402f800626ac1fe89a4805b00443ec89ab00060ff44d2402387e6021a00fc6750df1006e001811f00220db44d0803f1556006c4d2401d885e09aa00dc9ab06da0c0c08f83fd03660da41e183870716298a009c6471066169c1c04011934226540088659185632d400e84cb0bb2191c32482b308f6004c00e8c2b0022265432c89a10996176423d86ff0c92191c2948995134a000c4d182d109960dac32c81d50202275c4b882971a32341465a8b19088616245d88bb914be1634351841f0d962b9c2d584570d9a30044ce867b0bb60acc08f83f31b4e26a46a18b9d0f7a006c4c78cc9011632f40898d251a7624bc1bb801f06d6268c4d280cc803f37dc59786810ae22bfc152891908a236c436f805d11e222d434b868b1532337c3ab81f70eb610c410881af005d004e2948d4313460a5c68c8d05088616245d88bb914be1634351841f0d962b9c2d584570d9a364c36a899d134e24ac0ef89a9094230044ca8003134a0b44265811f07e619645ce87bd0026263c0458cc9197a044c6928d3b125e19743408aff054a24641aa8df7004a134c45788b511560a4c4018737080a205424381730d7e12ec2b08206803b26844ca89a90022196426586ff038a192400f89950cb20044265847b0c920714001859f13420fcc4d489a506d600744c086ef0046000c159899d125a124c32c8b0b005a0f8c18182eb004a22bc0e688b50c3e075c0ea81d100fe18ac0a48a1503d5008e3828a6f0eda0a4a00fc92d134e206420d89470cf6000c4d28371134e265426588ab009e12740ed85d303ae1f942208060803b11e44ca401b9346075417580230d6a004c26d83e707ae28b200accbf0326276a009c2f115ca1ad45644011935200544d389a5000630ac00989a116322cbc1d38a5f135626541f985db09960ff46fc8d430cb2205c00888cf003a268c4fc8cb50c921ef46c989a3052e346468284430cda1b2c57385ab08ae1b3436a8cc918022fa45f98c090cf22ec42ea824a802326a400a89a70942364c0018c2b0026268458c8443165e0e9c52f86cb15ce26ac3368c01132a369c2ed84cb1bf2350c32c8d19173a1ef4505808b02ce007c6158b1908862cbc1d38a5f00261b2c573866d132a2e7450587bd0116059c00a89a71352205c2508d93134a000c4d083f31b4e176c26589ab07fa37e46a18659092632d465e85bf0bbe029c36a86db0022265432c84cb1352005424980031342269c40b89a513560ff417882c705ce0b6c2e98a830e3e270c45586468023332400d8cbd0f7a30044ce8d190cf22ec42b881c3016224bc32e8db11b8620342bc8dbf1b5a366c48c86671532058c0758afb0021006e2ee801b002e2a0c3a08a06803f268c68289f9052e115c0a38cc90d9a349436a8d3b0db624bc32e8db11b8620342bc8dbf1b5a366c48c82a5038615c45d886790c9100764d38553132a132c32c893d087a13bc21384b700361f9433d867108a5006e4d28a7d0295005e4d3893d14b6))) (q (q (ReplayFast.packedGroup 6 0x300414e801f08161c9466f8a9901922d0457980f1013a006c38f8721004900466648005135232d465e8cd11a0a000c2f589a5007630ac3de8039102e13c45ce803315ce051c4d084e50b56115c4d1809b0f9e2ec40048d93165e350c6e580111802011c6868d27162e1b4c497834d17d2197404687f5102500e600289a9134200fc27280010dd61bb46a18cb5098223c46648003134a00ec615881709421ef46e584f1173a0dec01c88d91bf21dac3018033006e02540258293106a2b7c573854d1762071402181d71382232c46285ab131e194c0de839d01161b5c6c98d03197a051c3ab8da708ae33443e54039800a26a440b84f1134200fc00084c1134600e44e088a7012500e66648005135232d400185eb134a00ec40b84f1173a2c6c0258bb1131e0dec4d089a317d204cc65e8cd11a0a30ac221858d15a62b9c0a380a50c0613942d58457000200fc26084bf1b261e8c1fc83f50dd61bb46a188f10f7a372c2958adf0b4a135414186ff1bf22cbc0138d0d1a4e2c5c369892f069a19744098919060a023460086751516013400f865b09722b0c29880db01ba0de422089b500c20f240be40019352000c002800106be1dac14988f114a500264d082f700120762017cb9d17d205c2000c001134100b62d1848f1172071c0cc4001800a26a440b8b5b134a000401f80030bd6268c16a803b11e2029401184f9058e016c11183f9047608e4126801b08e9008e478818e803700bc4d14001800626a400285eb11e22a74006852708460a0c4d084f9007e205c46088cf134a268c0528aab07f20fd4363869105aa00ec6a1800101320aec0cc80910446071c12d825f0e0e1b94033841309d60f6c1e48079077d000601d89a31352000c1be800511e226845978d0509ca32d461587bd102e23044678b9d00662b9c2d584570a4e108c1418df90036364c5d8898f1992372c5f48133197a051c6688023199200144d48cb500060df45d88b1b102e23c446088cf173a263c54e89a5007626844d18133197a33445f486c709f211840528b2f1a0a139461587bd00662b9c2d584571402149c21182831bf2006c465803f0ffa045430180391b96256426f8675095218442b38477005a056c2e8840f10ea13ac0c1804d01ea0adc0008266805b341405c88370059008e600808d0112343c011403b9352000c4ce871b00761dac25a899d000626a433a876b0e360d7c4bc8293081100ee68284430f7a000c4d484f517622ee456e858d00d600144d18c2b15ce07cc4ce89fd173a263c567889302ce115c01d84031bf216a45ff84a11b96350c65a8b57197a044c6c98be9159628642b983351a1a369c58f4039902e231447388c0806f000c180876b0526269449e803b15e21eb402184c30a9a27cc2ff8b2513420b643d585ee806b115c367402f80ce26cc039402d81922b6c3524029934a2bc44d0803f05aa0824021839c8037268c5ab4011800a000c04d867f053a196409b4005934a001400183fd0bd5001600285eb0005001600289a5061a0c3c0ec8807134100164d2800313420b64002893d0ed60c443fe811f0afa00fc1b882231352004429388f100361b1c04a8a9d0e7215342a388a90a7a17ec0218142800b26944d082d90052000c4d1834b007e0c445ab81d7038e14fc4d480110bd6205c4c286c70ffa202c38a87a30e72206c04b80990a7a05d40024029934a000c01483fd0bd500a6001899d005a00bc0068028805f26ac4a98936805b268c4ce8003135202ac006829d01360b2c4d04029853a026c40389a0801b0fcc006402584e6183a011c3051a4e2c5c48c83670da60f7a00dc8af116a1cdc3608292802b2ec41a38571182a305c07f8a990c6a07da009c76b06020a4c54040038a52000a008c3f30271000e00889a10026268c17282971a0a26a400d8037103224ac5ce886d007e000c1b887bd09ca00546158d19003a077c2c68cb50052332401184cb013600c433b89a51a862c6c40380ab16ae0d2c597803d17d230044298d9303ae07145f98ae70e2a30242d584570d9a1b54125886b06a62ec45a18b4101e223f42dd852d109d008e4d28029199232d45ce886d003a163401b89a90026268c00889a1052e34143de84e51856000c68c8b570696364c6a18b2f17d22fcc5698ae70b56115c36686d50046350c00989a30022000c5ab8d93052e346468289a109ca32d46158b9d10da006c00e858d006e24ac4d48be915a62b9c2d584570d9a1b545f982e5165e00a4664801503be00fc1b887bd1616009401e8df7180217646048bb110d6092a011c8070132025c01680111342004c4d182e5003600dc49589a910320b1c40181d70e2a071c001803f0a7e00a41b8811f002a008c3838005008a14f4305402d9bee02ac6008c09049621ac3e78bb08053006c01b892b0026268c00a81df00222684172803f00060dc408f838d005e00a444f8761111209d2009c0391352006c01b881912562684008803f00060dc400a81df083600b4009809b09ae00c44d288070e260b642be803d0a9a2a9c1118715075e2514337820710c221943ae8ad8802700b400889a1134a0b6401a89a500222684001801b006e24ac16c801503be00fc1b88b0b007a004a01ac2c71006000c4d08371134a26a408f88f10072006c01b8819125600442be8715007e0b6411180150046) (ReplayFast.packedGroup 6 0x5c1bf896900ad005e4d18047002e292c02a405781a2035c47886c7096a1ff413d4053932a267c32c89a309a2176c65a89a10b5a011c4d488d90b42340c58c89a71b26128440b893d006a200402940358886006420f80210d962b9c2d58113006a1b545d8899900a207a40c08847125e00740098321001a00946d38a1c806f265421986ba8017268c01b8a4b001501564d1893d1352267c4ca84d10b4e124c34c84ed0216212445d40179352267c4ca84d10b4e268c2498699108a042c45d400b9346269c49e89a9102e180c4ca84930cb2174c541862d123a002c25d851f002e1c7c314821710a1014e4d48995086e153c54440379352269c40b8603132a268c24986590ba62a0c316891d0962147c00b87c710a100665f48018804f012c023899f1346265432c84cb0ed61f3c01b820300a6009a028cc0100a1014e02389a90d8a26644cf876b132a132c2498659134223c43fe84b501de0dfc0eb86f104a60fcc3a1403781d200da028cb9d0f7a15c2027c0210f7a022a013c9a3134e24f44d4876b08de26542658603092619641d5820308ce009c35387ef0e2a197c25d83eb07ca0144094812b097a085418f404d90560c8a025c99f008e265426589a911e200f402583f31539012e4ca89a30ed612d42d28a8080932654180822d040500f60da8130804f265426589a3092619644d4893d004e01f401e400b934624f40054047933e000c4cc89950b3a19642f1404592461c0a01ec99503ca240201dc9a516a100461588181004600bc0084023852e00d2008c6d5125e287400e8011004a008a008cdc3002100966e18024807332fc2df40139b96004a01bc037133d007e1ac801e804f268c49e8a0480430084013402d925600b443940378ed60a4c0e240338d1a0cea017c297108d00b62d286468057169c15a401984d20062014cb190eea2652013c4430b9d00966e585648047003419040218f7a008200dcd9b0035007e65a85aa803b197436e401b8cba36ca00cc5890d45004e6fc868e802337e4349400d9bf20d22004c01f133d001625589948003000c00289ab135223644d18001134e2d5a002c9a5000a00344d4801f13420b6400089a706fe00fc11081d70012000c3b580ef05262a0402181bc801b269400089a7133a003404b867f041206a432b802b1341003600180051352003403889a0801b26744ac82cd0cea1dac29387fd11e21b1c25a846f0756299c08a869f02fd001600089a3134e2d5a000c003000a00040094005800a006c45385a50b2a048400689a513460b540008011015a18745ab89a1015e028c05480030bd60c2c4ce8361099619644d488170e5e1cb425a8173094a1c6428686b50a36006438f8061004a075c07e83d904e20aac47b823513660fe4163401b8002004432c8926802326944d1800d05aa0bc432640059342000c00289a900022694008800d102e291c4d182d50bd6025c01680af007e268c16a88f1004613e4163805b044604ec1fc824d0035004600689a513460b544a0400d934a000c2f589a305aa000432c89a9102e23c436389a10022026c054846d0ffa00343758a810c92229c1498007094a05cc39c86d90e3e018401281dd0aa2127a006c9a50022000405780051352205c27889a1007e000c36388f10bd6268c16a84f914a62a743488121001a04ec1fa83f90036096c11140119352205c00186c711e226944d182d50002196400886eb16ae1ff432684cb150219244538293000e1294243873902e6143436c871f00c2075c0ee8a2b00060f5c13f8278802326a400188f100020fcc54e4001800626940008011003a268401382d9007e270411188a70ed600a404d87cf081212d411d823901c626c2014c01100e22682013c003000a26a4000801d0ed623c437586ed15bd00861928adc803b269400887a50002000c2f5803b1352268c16a801d1382233c59288a70332024411189a1038e1c1c01380970136076424787cf0812041c55582b30cea1ad4029802100da1d1406281a707c1009e4d080110ff2268a00ec9a31a0a00440008003000a00ec61584431352205c25087bd1b96009c5d88bb915ba163459789a1196a2d5c27285ad1b260074600885315ce16ac22b8029173a263c0458cbd022600bc2b98adb0dda14ac6868d430b4a0a0c6fc8da7163d00be3de802e805300144d4881709e100760088001003a026c001872f0539009e479859d117d007e32b8595038900764d289a300220b54178864c8023000400180050bd6269401d8c2b1352205c25087bd1b96332447886eb0dda268465a8d4309ca00fc01c8099013600245978d9309e21f3c5ce801d176200cc4c78ae70b56280400888d90ed600dc04a8df9052620d4600808b041a010c65e828d0bbe334468185e7008e29b2008c001000a269401c80030bd600ec4d4881709e2026c04c89a1007e13044d180a50022270445381990052010c38081c7051a1d84383810707c61d12008c0051352205c2788b9d0072026c3e78bb1131e04cc5f489a5000600142f589a900021bb440b852b0b4a0a0c6fc801107f20fd46648cb5197a3344682803b18561ef458d803909e22e740198ae7028e1bac4788adf094a268427285ab08ae268c052809b0f9e2ec43fe80091b262cbc6a184c11b96009c6868d27162e1b4c497834d0cba204c48c8305011a)) (q (ReplayFast.packedGroup 5 0x44ca80030996267a001c99f000600144d48007007900164ca83f31352001c4788003153a265432c8005116a191a003c99f000e265426587ce800f001400389a507fa2684001899513320024002800713f22682004c3110606132c00589690075001e00189a91342265400389a9000623644d5400793461fe44cf8659005608fa000c007133e00044cc89a9036a267c33c859d08121ae426a804c800f267c00089990b3a15fc4cf8001133216744d289a105b2003404d8425069e0d941fe89ab125a00fc57081d7001209bc3648043016e020c003400d818e26a4006899f000226644d38545011e1bac2ad400d934626844d2899f000226644f786790b1600fc1a5853f038e167401f899f0002266433c82e5038a2bbc021839b00b2033c09284ac800f01642e04003933e001c001899a800f267c4ca899909961f3a002c99b132a267c00289ab1352011c0158829129e26944d088d913460b442f589a70a6a075413c8659047e09fc3264005932a0d044cf89950996267c02389a5000a003c009800713420b44006899d05ee0dfc0ea8aeb045212fc0348017134a268416882350462004400a4017932a19643234013800a268400681d5134a003c168837f04522bac003899d05ee267c02389950cb2191c11a82310026005616e8045008211b2008c5a70b4a26841bf83cf03aa265432c89a909260eac34c87990f360464149820b12462962007c00d000e26940028047133e003c2d287fd1352149c47889a106fe075416889950cb20fcc17081590632084428984ba801f267c4ca86590c8d00364cf8995099630ac58c8443165e26542ed80210d962b9c4cf87cf176200a4003804f001e165402880390cda059c4d0800d0b5a26a432c8047134e00b42508d93000a350c65a81e9002634146d380108027169c2d2876b017d003e4ca899f0cb2191a006ccc9134e26a44cf8cb518562c64221800f173a0dec3658ae70032007c00387bd132a1964023802d0942364c60080051a862cbc50585db002e009c0458bb11a0a1f0c2b8814706ae008c01786d5125e00740098321001a009400d803317d20052016c031005a169c32340279352149c3b58048802f265432c859d0bc5001e4cc899f132a132c3e74005932a0d040238b191856267c0138b2f132a176c268859b17622664014804f1a86005c6ca804b134219642d3864f00a6001c4d4837f000a25a402b40059a06011c4d185a11632267c65a89950bb619642688037134216b44d488d90926001431684590069005e6a18c2b00962684013899f132a19642d384d10c9e2cbc2cd8b19176226642ed8029009e014c02380071352) (ReplayFast.packedGroup 0 0x1336))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080004009000000400008000000000000040008404000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080004009000000400008000000000000040008404000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080004009000000400008000000000000040008404000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 74, 82, 87, 102, 159, 178, 204, 207, 218, 235, 250] 0x400080004009000000400008000000000000040008404000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
