import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x153ea028e)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe615c29813) (leaf 0x6704e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10c16f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17aeee2a4)) (leaf 0x16e2d459893)) (.fork (leaf 0x109159) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10d1c7)) (.fork (leaf 0x1d21e434867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14c8e8)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xee1642b817) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d1ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043c861) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 46 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15d6b3294)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1aa1642a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61ec39833) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13625449883) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1887092ac)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x104a07) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14f86e)) (leaf 0x1822c4578a9)) (.fork (leaf 0xf21642b855) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcf597242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 49 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x149862)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xaa14c22815) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x181efc2a8)) (leaf 0x1e62d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x168eca29a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c234466891)) (.fork (leaf 0x10216d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ea1b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 52 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14b8e6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1a432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2b5)) (leaf 0x1722d452895)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x151872)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642b819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10f1c5)) (.fork (leaf 0xd219c32849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1181d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x87)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1566a5290)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1a61cc2d853) (leaf 0x73066))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437831) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e6f52a6)) (leaf 0x1762d459893)) (.fork (leaf 0xf617c2d853) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1a232463889)) (.fork (leaf 0x1d21c434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3584)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae15c29817) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19631461883)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023c4778b1)) (.fork (leaf 0x110197) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee2e45b837)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b42682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 47 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15e6b5568)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x1a625c49883) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x18bf102ae)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021f43a85d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12689c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x150870)) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4d88f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1962ac45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023c460881)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 49 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15aeae292)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa1742c855) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xda19431845) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1857032aa)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x14e86c)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1922a444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x161ebc576)) (leaf 0x1622bc4782f)) (.fork (leaf 0xb215c29817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2bd)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043f879) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3746684d)) (.fork (leaf 0x1da1b43584d) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1776e75cc)) (leaf 0x10e1b1)) (.fork (leaf 0xf21642a849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1722d454839)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d638c6586b)) (.fork (leaf 0x10e18d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x5702e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 56 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x148860)) (leaf 0x1762bc5588b)) (.fork (leaf 0xe616c29843) (leaf 0x6d05a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1538f6)) (leaf 0x16e2d459833)) (.fork (leaf 0xf61742d853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2582)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xae14c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023045c8b1)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4b817) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(filled h 44 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 51 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15deb4566)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa15422815) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15787e)) (leaf 0x17a2d459895)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61ec35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16fed829e)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21642b855) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1722dc5a899)) (.fork (leaf 0x10218428821) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x19623c45883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 49 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x159eac292)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1aa15429815) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439833) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219431825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1558fa)) (leaf 0x1762dc59893)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14e29451883) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1696cb29a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x103133) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc33837) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x15226444809) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1161a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 48 4 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1616bb296)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xbe1642b853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2b9)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x176ee62a2)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1822e45a899)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235469895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45582b) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 56 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1576a7290)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xea1742a853) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1762ac4d83b)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1548f8)) (leaf 0x1762d459833)) (.fork (leaf 0xf616c2984b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x165ec4586)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10a175) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19631c61883)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4748b1)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 51 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15eeb656a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x18ff1862e)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1736df2a0)) (leaf 0x1622bc48831)) (.fork (leaf 0xf21642b849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822e45b899)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15a2444688b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfe1bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x85)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14a864)) (leaf 0x17a2c45682d)) (.fork (leaf 0xea1642a815) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a228448889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x15687c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16c6d129c)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21642b855) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1101e9)) (.fork (leaf 0x13623445883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xee17c2c857) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x104131) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439855) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x63e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1528f4)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e434839) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15e2444788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x10716f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(finish h)⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1546a128e)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x1a61cc2b853) (leaf 0x6a054))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235462895)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x153876)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xba16c2984b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1111c7)) (.fork (leaf 0x1d21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x164ec2298)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432855) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045e8b9)) (.fork (leaf 0xde1a433863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2781f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 51 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15deb4294)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61cc31853) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x188f0a2ac)) (leaf 0x1722d4598a5)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14f8ee)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x122814))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc7c881)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1498e2)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xea15429815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc29833) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15587a)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x168eca592)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x101133) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c234466851)) (.fork (leaf 0x10716d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x110a1f)) (.fork (leaf 0x1111a7) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 52 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x160eba296)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x109145) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1518f2)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d639c71863)) (.fork (leaf 0x106a0b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x156ea6290)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xb215429815) (leaf 0x79072))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c428831) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61cc35863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x154878)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf617c2d84b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b232463889)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x165ec4298)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x102175) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023c4748d1)) (.fork (leaf 0x117197) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18624c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 51 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15eeb6294)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3945686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x18c7112ae)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xba16c2681d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021f42e83d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1508f0)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ca33462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15b6af292)) (leaf 0x1622b45282d)) (.fork (leaf 0x1aa1642a845) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc29833) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16228448889) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x185703604)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16629c51883) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14e8ec)) (leaf 0x1622bc56891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10aa13) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e1e9)) (.fork (leaf 0x11e23445883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1626bd296)) (leaf 0x1de2c45782f)) (.fork (leaf 0xbe1642b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439865) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2bf)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2d857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f861) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21b43284d) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x152874)) (leaf 0x1121b1)) (.fork (leaf 0xf21642a819) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434859) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d21c434867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1aa34c62895)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 57 0 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1488e0)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xe616c29813) (leaf 0x72064))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c437851) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17def42a6)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf61742d84b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x19231c62889)) (.fork (leaf 0xe21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1656c3298)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xee15c29817) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4778e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15e6b5294)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1578fe)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1706d929e)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b849) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19626c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f460881)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 49 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15a6ad292)) (leaf 0x17a2b45582d)) (.fork (leaf 0xea1742c855) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1a432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16224446889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x184f022aa)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3a473867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16629451883) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1696cb594)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x108133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc2b837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc33827) (leaf 0x121892))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19226444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x161ebc296)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xb215c29847) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e27c4c897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2bb)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043f87d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1776e72a2)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xc21642a849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43b859) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d638c658ab)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(start h 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 56 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x157ea8290)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742a853) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x107163) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14224447889) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1816fb2a8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14d86a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x116a2b)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233464851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x128820))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14b866)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2b3)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b435865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x173ee02a0)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b849) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf21a433865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19a2444688b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10f1d3)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7)) (.fork (leaf 0x1762bc568ab) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 55 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14a8e4)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1aa1d42c855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d432863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1568fc)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742d84d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x102a03) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16ced229c)) (leaf 0x1622bc56831)) (.fork (leaf 0xb215c2a849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1111e9)) (.fork (leaf 0x19623445883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14c868)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1ae17c2c857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043e841) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b42682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a6ed2a4)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x102159) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da39471865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba3646a895)) (.fork (leaf 0x108a0f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x6604c)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31dc2b3435b98020d5c63a83b886b31a745854357877a30021aac2070cfd0d4e1b4836303a50d4639a8c02869f07dc44787a50f3d0d36605888f17122dba1a4c1f70f4a1fe43cf43399232246c60b4335981633145bb432d945e0cb2199c18d141e0cb651981e686571f143cf432997f2215465b884e864f04c409981d6864b276c4ef81d486432ff413e8c5704f10a8615084ab17e506366018a0b031a283a18fc3c30792075a18dd0ad217909c61388f0c862f09c4785431384e23c22188c2711e0d0c3e1388f04843b087470e430b843a386a184c21d1c310c1e10e8e16860b087470a4185830a383a181c1851c190c060c28e0a85ff061470442fd830a381a121c2431be10bee1218dee85f3090c6f642f1848637aa177c2431bd1097612e8d8c85b709746c542d984ba3622167c25d1b0d03a60748d6a849b09346ad42cd849a3562127c24f1a9908a61278d4a844734f411182291a5d0b1e1118d2a85772fc44be42b197e21f42156cbf10e11061e5f7818681572fbc05542a18e6a0a82155c4ad18090aa6195896d180d0a9e5fa80a509a6048a151c9e7180a132424842a197e600fc081429b87f6074a14cc7bf10a50a5e1a383b4852b215c3d5882c85231e2c3c68c16810f021c0e94127824e2fd2143cf211e4609de1a48c0084e33c040008f0284df37cc3d98df484b3238447188e511ce079c4e889d5182d092e2588496840b08145fc404197ea048c020812884932ffc1c3805d071d02a63a280a917f9090e6f281f71bcd06167018e050307060c3e58bfd0309060e5fc8182844b37cc6288df4843f387c71081b3836606fc5fb87f517f1087670881fd1c25002e6c8800b048e09746e5821d1afa36346cf800b1b9a36a46d9421d9b7636e46b98c3b1ae9002e137827104ba363c1238d8104b235c41268d610496087c11282430492087400590bb217233c2005c00b19fd087610e8d0c8493092468b424384863492112c2251a69087e10f8d448497092c6a942719b463642137cda91b6d088e1118d1903de346a111c2231a3909766c181fb1b09091e07482591add03a612e826f048e08a41118d3f1a8234e46968d2f1a5234740748d1a84df093c6a7425d849a357212cc259049e092c6a84259849a357a127cd4700063522126cd5503e6355a125c21f048e350a10fc225043e34ca112c243044a348a121c24904863452124c249049642e485b8cee8497002c67e4249843a342a123c21f045234c210fc225043e3482112c243044a344a121c243048e42dc85a8cec848f002c67d4243843a3422114c21f0446347a10fc225043e3442112c225045242d48598cea8453002c67c4225843a341a111c21f1a1e088c11290b1215e339a112c00b19e9088e10e8d02843f087c11190b3216233a2111c00b19ed087e682821d97de3402005cbeb19e500260048ca3001508260048ca10015081e0048c9f0015080e0048c9d001507fe0048c8f0015001e0048c6d001500160028c27000d07f60028c25000d07ee0028c23000d000e0028c21000d00060008c1f000507de0008c1d000507ce0008c1b000507be0008c190005079e5f88bed1825075e5f78beb182107565f68bf1181d074e5f58bef1819073e5ee800a83932f6c00541c197ae002a0dccbbd001506d65dd800a835b2ee400541a7969a002a0cecb4b0015066e5a4800a83332d1c005419794aa002a0cac999000d064e4cb800683232654003418f9326001a0c6c991000d06264c780068303263400341739316001a0b6c987000d058e4a5800282bf2524001415d928a002a0adc943001505663f4800682af1f9c00341558fca001a0a9c7e3000d05463f08006829f1f7c003414d8fba001a092c7db000d04863ec8006823f1f5c003411b8eba001a08bc75b000d04563ab800682271d5400341118ea6001a087c751000d03f63a6800681f31c9400140f78e3e001a07ac719000d03ce38b800681e31c4400340ef8dd2000a076c6e3000503ae36f800281d31b6c00140e7800e1b6400240e5800e1b5c00240e3800e1b5400240e1800e1b4400240df800e1b3c00240dd80061b3400040db80061b2400040d980061b1c00040d780061b1400040d580061b0c00040d380121af400540d18d660022067c6af001103363558008819719f400440c98cf60022063c60b0011031630480088187137c00440c186be001205fc35d000902f61ad800481770d5c00240b986aa001205bc353000902d61a7800481670c4c00040b186220002057c3090011027e1818008812f0674002409583360012048c1950009023e0c98004811b0644002408b831e0012044c15f0001021e0ae80008107056c000408182b2000203fc157000101ee0aa800080f3054400040778182001203ac0bf000901ce05d800480e302e4002406f816e0012036c0b5000901ae059800480d302c4002406780f20002032c0770001018e037800480c301b4002405f80d6001202ec0690009016e033800480b3018c002404b80c20012020c05f000900e602e8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7fe0ff8a568b8727245ff45c1938e2ffa2dfc1f702c1139e0ff84e68b7707f43f545b783e601f2085c10b17e5040e0818bf2820b04145f9410982122fca1c3c38717fd169e0f7802a8417082c5fc4385870a2ffa29fc53f180d167e101860c83c7078c5fb41dd83ba2fda0ecc1d917ed077e0ef8bf683c307845fb42b183060ac22cec1f70f3d09e613c8bfc84eb09d45fe430d800e0c3213dc27b17f90ede1db8c00871f0e3c5ff438d871a2ffa1c4c38917fd166e5448c068b3320ac5fb4593904a2fda2c8c82d17ed163e4df8bfe8b1b209c5fb458b9516301a2c4c9c117fd15f61048bd88af327145ff43bf877e30021dac3b51801156e5b88c0a8ab32dd4605455796da302a2aac8b917f515465bb8c0a8a9b2dcc605454b96de302a091c12317e915260f9872c8a8f1dec5fa454580121ad21decc0b114222bc5b742f997fa238c1bd42d9856a0adc6318bfd110a1ef41de403f97ee1fcc58f882a807b00fc01e8bff0dea2fda127c2f905b237646ed8dd11b9e36a45f981391b7236fc6d6824f1b210b6616c8da91b5a093c6c8454185be0afa0edc1db17ed14f66058ba9112e10ba29dc66b02fe0e8229cc4b106cd12465e784908a6f395442f8e5686bf0d7c603453589ea074a299c0090d161ad2094c12917e90a665fc8857053114b65fc83290242216c0f3452b946e28fc60b4525966a148e5858cd5160512962528d3a87ff0ffc840451f87fe41fa16cc2d91b89123e2478d6688f311e46bb451d843621bc5fc4519965e2c2a28acbfd014a0bb413945119806259c5248a0a8a1721345fc450993862ffa283d06120c617c2282c5eb0bb23052281cc03095612c45ff8967142514067bb83cb1ef113fe75488e91d5513f67e48a351f9513ee4e489c7164e2fdc01e8bf281732ffc1c380b9071113e637f885489ef21b411b81e709e300140eb44eb9dce0b8c77244e59d6e3ae47548eab1d3a31a474a44e39472305a270c0a70146137e4698bfc89bb3014248438b87162ffa26ac3470ad1133e5ff838f18560e2a106c20d17f1132e24b8c7b092110ae6008365099a10aa263ca31145a305a261cbf3021630ac08344b58cd609ca259c99f0de22702175c7f90ffe0752171c2e305d62ff449e8bf4895b0b1415a44a797f21f2420643bb87763002214c80d101e07521d0c5ef0851091e0f786ea8487202440181d4844b022405881d2843b2ff43e088e311ad06161d08bfc825b2fd40938c39025903a67bb83db1ef1002e11284a7043a06141268e010486002c6c880e91b3636a46d8400b9b52091c6d98dc90016378a253c21f1c55089671f8e3d094e38b41128e2e894f09346fe830306160bee10f8e28849b0bec25382d91b9209341238db4894f377c16c8dc31b7236ec6ee8dd1189a373a16cc24d1b5236c2127c2231b2d093611180e91b39088e16c84a7095a093412784a5044512b62478d68894f11e46bc44a59802129c2528bf51a721c0c69b44a797f234e402b8d36894b34dc02a8d3889473bcc0038ef489373cbc0028f30892b300479e8c0506ee3cfa1e9cff907a63fea249c4950926301c82d8b2920b112565ff84950926301c82c8b2b20b512565fb90590b96416a249d059081e416a1ffc3ff18150b6e84e8209213d09768528009214d091e0748da104ba11e41238d7c81d30b6c249848f01d1124e23c8d7a891f358c5fd8d6506a109ce1398bfc88f71ec445c44799ae6029c6ba447798162e1c4418b7488cb1efc4284463948e291460b445f80020dac22f446197822c74582445f863a0c5222ec8bf17f5114e3d888be889b1f54527898488972c5c584444797f62e2445d4125a07e15ec820411f97f6049408f88ba8887300c21e8cd9142110fe6038a8719a22a2221eca09180510ee45b8bfa82432fe42068121109d10e65fc89350f861032219cbfd04f609cc04e81d7050609fc60a44319f923f2c5208c02885f302c5b68cd916e90a6e1fb829a84fb09f45fe442d960a32fc586442b98020c7c0eb804706b510a61a3855e884f20a45fb442582fa09ca211c5710ae6075a210c9cf13b2079a20fcc03141e3344508441d9416300a20dca83180d106681f8ac32081105e1968451082b28f452181e6882728f451c8a4303ce10464338c16881f171c5908bfe881b212c5fc440b980e15cc0b4853c88130d1c6004407867e15c4202c56918aa158a02ac0551801100e19f846f08a11006754828b1d550ffe83d907d1716300a1fcd0830cda42121fac853194e21421f9c99d16090ee61dc8c0087e3396c738402d805a2fca095c12b17e90fbe5098c0287372e741cd43ed8f4e1e7a1f5d069040641aa1f4cc6305690f9e0968bf487cb079c4b08a12815324d449c8126814f029c0548bf487c73e6c7d843e1a00a07fc80343dda10e0f721efc8dd17f90e9e1d3909087bb0e9c84743d389aa30021e6c7ed0f8a0d3a1dec8e311b90e7e1cf8bfc8767124c60243b1822a079a1d7c85910ba305a1d6d03f0aea41021d3d08b040e42321d0c935073f2ea43e488d286fb27ac1be439d978a2f821cdcba5182d0e5608d81e68727321c2494383979a2c321bec9e903a9083e1078bf886f72ff446e8cc911a90de62488c0486cf1254602436397ee209c65d882486c32e6c5d18c1685033aa41408eaa86bf259c5c28a8286670ccc601435d8aca)) (q (ReplayFast.packedGroup 6 0xb0c16982b88a2b2ff4335817f0a291ab65fa82df02451aae2aa811308b91aa660386870d251a263448bfc8d4f300c5c9851080eb0aa4601407380ea01cc084469f83aa1a7c12346a58f82180a1bdc55f089e060c053837a8d472fdc0ee8c4f03c51a860e181c5053505260a5814918291a7e402880103a9045e08b811b0bd11a6627784ed03a51a561c48c6f07191a4e603858b0b36258c3d781e6831f166c0c7841a8d2325742e9468f922a1ff4488468b98061ccc2fd811b0b8d1a2639b88e507be32e42f64687957e2b040f34683970e152a13ecbfd04f630f413e453589e614d2340c02f034a169a33fc213042e075a33ec4c9093919ee6058b850a9515263b085488cf32924601467791062fea154c2a912d22ffa33acfd71f7a3e7c7d443cb939e0f2c5ff46318ade194c2b443078cd605f42af42f18c3a18fc75a862304e23b1c17884950c8a3a841838f570c4a192c75b84a31f06189c1f18ecb1f2e3eac17f83091eb23dbc7c28f991f5a195c7e1865d1faa197c7f28663062e18cc80c83a7204e0c0c81b825d208e0f7423c851e8c5f40848194313a02a3fc4189462d9f9a3f7a315cfa51f7d18a67d28fb88c4f3df47c94287850e3d9a312cf511ecd128e7a88f6c860f128c183449589461252311ceaf1d8518867578ec88c3f0c1474c461d9d063a622ffce831d3d0bf617e8e70805700ac72645fd9c663932287c02b1c8d13de7198e46861f0c043188fce86030c043178fba86030c043168fa686030b3c3158f94859f0b3c3148f7e859f0a1c3138f68850f0a1c1678301061e3c5a143c2871ea50b3e25282cf0c4a3b6a252c3530c463b121a9c3530c423ac21a9c3050c3e3a6a182c3050c3a3a12182c2fd094a39ca17ec21f060a397210fc02b05fa3922015c2ef043e38d2007c00f001a07bc02783530055136e432822f09ed082648d8209148e2cb45c88bd889732edc56f449397a22b6a240c4db090111fe2ff85fc87ff17fc28742f78d420bda11ec6a104790c6e34f84b8858f1a7c23f4223844636fc16384931bad0bbe11182ef063637021f5c3eb07fd18ce31983fe8ce740f48264669a0764132333d03d2095198e81d904a8cc3406c816465fa03640aa32ecfe907c1196e7e38fda8cb33f147ed46579f8e3f62328cfc51fb1193e7cd8fb28c9b3e747d8464b9ee63e22324cf751f11191e7ba8f8a8c8b0c447ae42719d9e09c2321ced104e119067538eba8c7f3a9475d463d9d4e3af231dce791d1d18e673d8e908017002c73446378016399a111c6370446366231bcd951b5d097684a825c8617424c12e4303a12a426217dd093213109361268e50859b0934727400b849a002c729424f859a38da126c63705f60c2c181824f049a37fa31bc2cd1c7518d61668e3884bb425c12e43a7a1120e9a1ffd07707fd147e83a851e87d7415c1f54633a0aa0faa247d053091d11e6828848e87c33fdc23c43179fea0c5a1e9cff307c20f4c7ff43e187c2402a318cfb70c5f3e8c316cf910c573dec314cf650c4f0a1c7a743119e3e0c42184cf1d06110c1e78d830689373c6418344959e2a0c02143c30f092a126c78982871e49126e24d8f32892b12547a042719dc609c217fcee105fd0bc676f82f089d73b7417844a39db20b3a187c625061e128c76b84eb1dd1128e2518ef68c4b3b04311cead0c433a5c30fce810c3b39bc252ce59060b391417ec21f1c610bbe6ea82c6843f124c10f830505fa37dc6e982ee843f087c71144939b7a0c6e6ca8daa845334a411442db9a4e08a212ec31b04ba0b6c851425d84ba42aa18dc31b09260b6c850449384ba42a21f5c3eb20ce124c82f43eb87d641ba247c48f20ca124c82e448f87d641b223cc47907a6400a23cc3e1201d0c5e18b83d320010c5e1f0900c86270c4c1e98ffc86270f84804431186220c4c1438f2c8627126c79d4311892a3d22184c30906220a1c795431189363ce2184c4951e8d0c1e1838309050e3ca2184c49b1e6d0c1e24a8f4486030c0418382871e4d0c1e24d8f34860312547a1427184e20c042758ef08603128c77f42ff862e0bfc2758eee85ff128c77e42f186260bc42758eec85e3128c77d42cf86220b3c2758eea859f128c77c42cd859a0c241278dfb06010b3610f8e26858f0b1c18382ff05e237e2163c21f1c4908a61678479091e0b3411482c70949186e3da8bfa8c331ea4447859c8c2f3fbc1558fec882328c451684110659104e520841289c73f247e5843109c518560d884ac8c27300c5c2850288cb2fe442b84648c2308245e08bd88c1b2c2c2f88c0082c307dc277816702c1102611f82df0d2e070c15f43ed966a2cec2048568873b07dc1f6407d83e6028c03e400980120e721acc69706b10a5614a8bf685eb0b8c17a432b83ee0caa2bbc865045e37446e7878909ee05045f943cf8bb2080c2bb83cf0c19183e22a8c7708ad182e15a8c5d057118265fd88c1195222fa0cfc1fd0ae605d41098169033d181e4278bf88c0b21545fc460391b62ff2300c8d717f917ee45e8bfa8bef22ec5fd45ed91b22ff22f4c007128d17964288bf88bbb214c5fc45db905e2fda2e9c00112a917465428c06840f081c5df45cf84121ab2083c10717e5126624c8c04892f125c60245cd83f61d7a2e4ca0d1805061e0c181868157029c055431580020c522e3ca0f1805) (q (ReplayFast.packedGroup 6 0x40fc56990408193395410d8e5681573f2423a8fca810b2fdc0eb867f006a1a8a03dcc0b180a300c03d8c01015613141bc808517122fea042c4ab17fe19e40648bf90d6205541b984c518060d2c15a82b905be2fd408f8b350a4a2c245e28bc1163e2c4c5fb81ab0e5e01f405180850b8e06341958bfb17f2300c09083f886570cac5fc8a43082610440f3432b882a115208fc4ab17fe19e40648bf90d6205541a584c5023e19ac1a384ab17fe19e46018c0706561ad4309851108b228f41d844158ce2156a208c6ff0dc10fe62088606873719ac1a3844f191a116a1a5cbff030e1d3a0aacc0302aa2e245fd4155980612ac5ff867901922fe41cd82b502aa047c3a2415597f22cd43df82990bba2fdc0aa814f03561cbc03e834b17f50e6e39d8bfa823f0d1c33584ab17fe19e40648bf9098a1abc25784a105720b8436983ed065e09a4227811f17f5032660180c917122fea1a5c351088d0cae2558bff0cf2300c60387450d6a0cb43094121974e2fe460184ab17fe1bfc38087190f7e17740ab8155029e2ae4223832b12f21be208fc2b905c212ac5ff867901922fe435886af180612bc250839b02420e6c15c82df17ea0b8415a84ab17fe19e40648bf90d621abc60184af09421bfc38087190e8a1b4c1fc8bf90d6218540e185a317ee047c42b81f30bba060c3db856503aa0d2c3a043f996122c7c5fb81af03560cbc0c182690bba05540a784470e6a1cc42db81d30b3a1b0a090c121081a1c640c186b5065e1b4c603439b8cde156a197c56318ea159a064cc0317fe182c16e872705960acc5fb8bfb037e2c7c064870905f31bcc35e86c881932fec5fb82cb0dea1eac0aa85908157301411f824105f1020e811903480f7300c605807b17122fea03dcc0117fa30142558bff0cf2300c605807b00061ad4603808301562fe435880c90ab50aa660182a917d60cba17cc4c50e5e0de2163c70d17f1062e2138598830f0b2c16286da81e339544368e5681932fe40018bab175213141a3866d089e116403784230ac60fb40c180f1081902ae5ff860b05960b1436e8bfb17ee1cc458f86c90bf618444ea89d111c20e6c2ad40839816301426283790ab62eac5d483470cda113c22c806700de1cbc211807f0ac501ee6008bfd180a12ac5ff86791816020c055860b056a2fe41638b350be22fec5fc84ab17fe128403d8bfd0d72238c5d584c5068e1d4a03dc719098a0d1c16c8bfd1806113c22c855f0ad20dec037807b011e061c06480c111ca062a163cf63010630142558bff0cf22ff4055860b17f21ac47208ed318021c747cf8c031e96302c7368f8f1d7e156c5fe8bfb09fe39f42838e930e3640447ee8c0517562ea47da84c5068e0fe43368379089e11641b980a700de413c5848b17163e301c80f8bf71c5e1b9412782cd1c96002c732863b1cee18fc74582711d42191475b8ecb05fe0c247ac8f6f0c8e0f8c056874d0ca2197432f82c71f0a3e647d68fc11faa3f9418b9019204e1c7c83842d98cda156a0c5c18b03ce120451e847c85af39fc74342c79eee03a41cb84230ad102b617c8bfc81572fec3918708810730045fe8c05180612bc2508c0b0e5a13141bc855b17f62ea41a3866d089e1164053806700de1cbc03f80830ac6157c06480c10bde17ac2ec850517f21c4c15b82d905ae02ac05682c7082a11f23a9c66d06f51d4613b84588e9f1c245fd470f85d61c3a3a6cfc9082a3f2a3a5c11101fa171a089c11b0226171a3a4cb1f160911765fd87ab123211723a3c3ef022a10723a2cc0712ce2c5c36042f98f7a0be23a0c95b0ba51cfe16b82e90da515be329856f0ac51cee16582c517ee2c7c14a472f86ea0dc40e9472d97fa2eac2ad472b847e09040e9472985ae0ada393c2c503460ada392cbfb0e47238c37a47219caa219472b471fa0620eb43319037208e1b5238ecfed0cf23fba38dcf0f05523c4208fcbfb17f206c40e28bf703a6215c00085dd0f6e047a369c56f0da51c6633c83328e2f3aa447c8eaa8e2b301c58b87af06bd1c4e16482c318291c4619381048e1f1e842ce470d8f922cd425380f181e2177236cc65b0cea19747f2865f062e1b62374c8e10dd11c266018bff05960b143458bf703ce2c7c383c9610b8606441f74705994a1702352cbfd11c61a9237dc7b117ed114e1628bf70596114c5fd411f823e1be639881d48def0d4408146f597f60b2c162845d0f562fda0a0cdd11b9e05040a381d68ddf16740ea415382a61172375c6eb17e91bb60ea87a30b391bae17281228dd3239c60b46e79f823f52372cdf502d637ca371c1bd05651b865738ae30c0d1a06028868081e7163407985908dbf0bac582403f807e109e65884268dbb2ffc16582c517ee1bcc58f86c901ea03dc4ad82eb084d1b6e5fb86f3163e216c21346d98cc6406436a86d7a04e40dc82346d58c6611e41d3851f05f60f7418546d38ada3052368c8e503cd1b3e1738c148d9b301424b8c7d07651b2e7438e9c8d932ffc3798b1f0af3142466685788d8f23942f646c58e662852361c00103a91b0620d81530b151afe1598c5b05711af607b84268d771bbc12346b997fa1ef447186028d6f05640a686028d6b2ffc58b83e592ce03d62c480f50b850cce6018333065a1ccc1f246b39806259c5c9841c8baf175c2d646b18fe6202c2568bf68d5f) (ReplayFast.packedGroup 6 0x75412187c310fe1c2237ac6f5181520765c285508deb27745c488830de9174634387af0ba11c263d4859c8afb2e442be449d899a127206bc0db01ae21fc384481b97ea04a4617812a8cbb197432f43d587aa204460a4703843e0bf41f880c91c81015e02b870317f10f9e5fa812918620f9a40ccfd1102f1f347f083d28b6f216c2db4815925a2442409c15703cd1e5e010801f02822fca339cc07203a408c81c86730c660e9c3b283dd0a3e1e5c23c48119eee20447bc45d392be174a1eacf791eee0f5460043d987aa0f6460a481187b23002316c62d062520162f68cb50c0120062b98177065d1fee5fa82df02510dde0d581af03a504260848bf2828b0ddc600413f8da604fc0a284228fef02f40eb47f597fa3a4c27f87eb9d3a3aca177cbf31b520bba36bc7cb0dad1fa66038b870b15002649f80088acf10041408c14816f157c05b85668fcf2fe442b87bd0bb918565fd88e307f1131e5988b39098d16c62d8861489cb3ae42728e931d391f965fd8b890e6610ea3f1c1d30b4d1f862c08c14884b2ff433584248f673aa43dd8eaa846b2fdc16281dc846308c411a8c1482d705ac3d98bf68fbf1f2c813475192f21d423eec88b17122de23edc00308de075a3ecc32702591f5e4bc85d28fab2c5c349461b85c6180a0b5c16b0c36301a0c8c5c301ea06423bdcbff12ce2c5c2e186b5032306440f342458ef609145fe45d79752155a2d7cbf50262026c0944071820601c408242378b5e175a117ce551cae08bc11b81d68fa7134c09bc0a5089d02460ed809103b904d609a81371829030606081d68fa32fdc3d88b190b19015e02b8c008dab40c43318633074e1c7c81b904708f2147c1ee8bcd0ec919c60d781da85df088c17781391b71141e0fe81e6890319c428384808ce3301c28390390ce61e5c36a46178a0e185c8098f871f323e04338471f8a0e1c7a3e7c5070da9197630b865c8627404c30b831287a7185c1e9463584de18d224ac71b0929126e38d849a86131c6c18446458e361912166c26f0599093e137824e805708a4137802a849b09bc1264287845209bc38d82868c3f09bc114861e860308a438d826f06010b3e114826f0e360b3c7c9450f845209bc28744a584de08a42524353845209bc1a98ec285fb09bc11482fc843f09bc114821e85df09bc11482ee844709bc114822285e3404c38d85070c2e0bc2182c26f04520c1474f4639801618e2319c5070c650fae28383ea891f141c24744798a0e11e2330d0130cc1197e809865e862f185c18b43e18c2e3fac1f047cda026405a3e5d01320311f160e9829b068a113a02dc1db00b607823e0c1b70376074a0e2cc0303aa1eb44ad841c8387070c0e281d28f7f139473e8e868f7723f447c81e68f6f13141bc4109821230a408347b58b9233342e347ad93c627940ea47a797522e142ad447197fe00c434a446988d211c460a47a597fe0f2401b838c86a30d445fd47a38d3a2f2c305436f86d60dbc0e947a1912e2ff23cfcbfb0e6623ec21d479d835612b23cdcbfd17521f2430144cb899630123cccbfd0cd605fc13a4797a08e412420c903120691e5616f82b88f1b08a4137821f07e20bf429b8e428f170f141e38c148f0f0c7c19e83be8f0b220c4458bfd048a0b7415e47839ec630047c28f870f0314047b58f4b1ea911f68098617203e301c7b18c011eae3dac7c38f991f5a3f047ea8fe5062e4064813847d2046405c1e98fe11fa23ef47d48f970eff3e047c185011e96189223ec507207211f433983eb08f21df61d3851f07ba1d923bdc88517f51de658f86de8eeb1a74217476d980a0db43b3c4ab07270e4c1b3475f962e2c3231bc95f0835002e13786370ece390438e875f00151d9e166800a8e3b0324716426f9be61c746f98df50ece09bc5fd476782d62fda38ecc070c3637d2283c507180108a61148bf28e371c6c60146178c2e1c745ff4765a13609723afc24f04991d761728726830f0b140c387f317ed1d6e0358069020d1d662af856301a21b4a382c1af0e091d5e0d887558bc216b23a9c5371c5d1d3e1a385e10abd1cd616582db0aa91cb60d786f88087300c3998a43087900b6021802d0b4d17ce5698ad103cd178e2f985e3160d1c8e0de81bf160904e66e881391b9d1c661a384c508b11c1e601870717fd1c365fb885b007f1fcc01f470983aa1f1c1a44705809e1be237dc6e118011be601785a68d27301c5ff81e70d26258c0c985c28deb302c5d5855a8ddb2eac33684588d8f2ff439b86c68dcb2ca42078c068c232c6c30841898a1206242c446e397ee1fcc14a45fb83aa090c3db86ec82a315540a885fa8dc30d0c18a46dd97f2215c3df850a8db71e1c3c28c168db330141b986c3898a137235ecbf910ae1ef430246af812e075a338cf971f5e3f0436c466f97fa2ea4352463b8e0a170a2edc3d103ad0a565fb88570f560a5465285da8c2b16bc60a461385ba1b8a03dc07b0d9a30022dbc85703cd120681c86730daa11f682383ac88b725642e94455a06a410a113ce55044e395a223c1750ae60d7220ac5371c8613da0f6c1ed0d45104e5fd88e50e660fe2208c91911850fe65fd85f7196217ea111cda904450ec601e810285b70b1437d8bfa84530b6c01e822886973e04195cf551ed5086e72a88711cad05565fb81a301090486580854a823f)))) (q (q (ReplayFast.packedGroup 6 0x1d4c137477f9ec630047ab8f6b0efd1f6e7e48fcb01561f6c3a6481390ca21b40f347cb9d523aca3dbcaff0a951d9614d83788e53211c3db471f91062ea42ad471b911e22440e247039f9211ac7e5464d82d60782160c2c10a3f0b5415b438b85821ca2019cbff0066169c1d1838a87bb147c1ee42ef9b220bba240c87111f21932189c8f90ec90c3e47c83d309021c7c409426f91e23644381422990e2364447887cb06261c6c114826f061e3f7a339c8f90ce51b5647c86d48c2f21c447c861688fb23e4438847c8f1b23c46c8878c8c4f21c4313464f90e2193a1f1c87107c500ae6c8802a850f364447882868c3f3644478861e860321c44788d910f960c02287cd910a1d12966c888f109490d4e6c888f106a50bf66c888f105f9087e6c8821e8447364411142f191f221c417843f191e20fc2182c8f11b220c12005c8f1001639e474843a791f20e9a1eec8f907b924ce4388f96926323c473b492991e239d2491c8711f311b4647186d09243059c2df416f82de16fa167c8f110e236447b182ce8efb23e41f5877c8be7160c0fd85f28e9f060c3a7491f800e305248eceb51cfe18720eec33703b9245e2c1856092271ea4421490f91e2364428783f10e3a0bf2310c621093524360c1840c920f2fdc01d890692170cdc582490998162e1c419490797ee059c481c5c503b523fe58b8b048d1f24b443e868e80ef01dc03087f691fb0c7c34a48fb8de6079a3d0c66b0f42302a47cd0830cda421231cc8f11cee18e2272cea309c923de0c1866d15560cba0a9c15902a523ce474828917f906a640581a917f123c673582451cd91efe5fe8e951d421efa1e5cf7707963de233cc67917fd23be02f81d691db1a742a848eb8fbe40da46ec8070a49236e311849488af115c61e845891b33aa41428eaa91af068c16287848fd70a2473e8eab1d0e1faa46ac6970c251e4e6e88dcf0f261e4460b48d3980a13341b348c59b220bba460ce891d3a225245fc7cd1edd22f64ce899f03a922ee0e980a3089d162e6038b170b1522e6601836706f2292442383ee916f2cd458448b3901a167225ecc05097a12a62508366893f127c254467197ee00bc33848b19712220c16c450788de28f428341378cd604da3e9c3470cd61f4a457c49b1d663b1a456c09503ad229e04082728b97172c2ab416182fa058224dc7cb093512563e5849485ff1f2c17f46438f96190a138c7cb04e10a1e3e58286859f1f2c16742f18f960bc2388cbf301221c42452cc03171210722e5ccc50aa11096212823f17f9141e28381d6866f1b942e58bfe862b0cdc18a48a185ba0aca026c04d0b4d1fee05287fa80df1164037844e8f9f19b42ac46d798162e244ee855a8c9b3d547b8889f0c8e3e643268fad0ca23f0432e8fd50cc620ac36b87ce913f3dc43c146eb97ea014c37547659f523f0c32d865d0cc618cc1d3876507ba147c23c9047206e1f7c4158fd50cea227627e8fb485af3adc27284ff05ad186e15b83e90c35226e055874d0006108a08ac115140627fc0c845838b0616140eb47bb8f762fea439ce5510e6395a38bc71717f5225675a8e7d0c39204e80e90228b2303cc40985908b7316e43728bfe91273ddc7bc80e90bb505ae0b58bfa84f31e545fa408d97fa0b7c13c808d04e522360478568908b1c04422488990ae166204cc09907cd221e0c18348910b30041df8c3107752206447889103a921ee7bb84211ef116ee3d588e310ae16ea43ccc010bde014c1da47c78f8e16722cac5f10b2a2c2a43bc8470aad172e20785cb180e2c645fb47cb9daa0b44769424d8f96093443a8e4a849b093473148759caa395c7218c611c8121c67c788471f1915565fd8b870aa921ae60387b112ce106a3c4c7890f1e079a01cc04b0072078a10cc7610ec6075210ac219042a30521d9c1450765219e5868cbd160521565fd8b8911060fe2020cbf509920102429c3a10bde0d1c428cc910ac1213e71785fd17ee397c73080c91c8213da426c2c507d30fa415b45c78b8e15e4425c2ab17fd1a965fe8ba911061a9436886028bdb0b8c16e85ec80af3f447e984fd1f6a18a202ac05700aa2fd2423c3fd180912a62548c14908b2fe449a84a68dbf2e1441f464196321b7a31ec6410c7a3aa47558ea11d2a31a47494843980e2e1c20d48418022005c14d8341098a113a41fcc0b0a9633242a8483d9b7236441114661980a0fdc3db465f9eee3de428089d717fd0f861f0866089d70f8432f449b89d6126a166c2cd1cc51f2e1268e648cc31f2c33043d38f9640a2188c3d31f9a3f8a184c3090e360c447af483986123d6a3e6c3091eb10f4e1e987cc862f3f9c18b47e198061d34435886709c517c62f88c0085a31f841688bf28fc32fdc48e8bfa8ba303842e8468b8d162fea004cb3900110b6e34e867a85970b1416582db0b211ed659a8c01068e17c42af47a7980a13141b284988b1b0b1416582db0b191d063d38c0a8d6326743a04549900e1ac227dc8890e621522259c4b317fd037627d8bfe81af037406b4125a07e410409287e08af31ed4601445f84820fec03e43458af22ffa05fc4ed07ee0d1422f40b5816a02fc2b046958d2a2ffa2fec6350bf920d65d385509067222c2a5405180a20ed2417c96717262852416c96717fd20ae7f283168ba3174460348298376209e02885a6904b) (q (ReplayFast.packedGroup 6 0x3d8c2f781ed17f239047a584f70c2e3e7c1e540579d7e302c5c488830ab62e945ce828d20e2092427f888317121c247ee8c0512ce2c5c717824f049a24c47458ea11d6e3b2c17f88390c7218f413883091f6a2fdc8278c011ec617bc7b78e410c8e1e0c27b8f9f07c6248c7d68fc10cb607b47a58057092a188c30e83f11caa395c390851d10d2251c23183930d660fbc0a2811480af3d8c6008fb50efe18944998fa90cea3ef441583e1061e205c02b8fd10c4e3f247e580ab1eee3de407489d90a0d09265fc85ef180107b63b38c0482e32fdc16281a3080e0212078ce551cae08bc119846708da1412068cebf17f62ff427f8e2f049e09344988e7d1d163a4c7508eb71d960bfc177884f12523a1c3fa8ec7093620e46058883180a0b6c60383ad203e1a7431c863d04e20c24146903120e23ed48278c011ec617bc7b78bf91c82191c3c184f71246193c7ee8f9f0efa3eb44998fc10efe196c24a865d0c461b5430e87df07e220ac39080f10e9a3f52030c061180a2fcc5ff84ab07260d9460040c591361f6c0b8832e80c33afc5fd8bfd09fe38bc127824d126239f47458e931d423adc76582ff1e9a1f345ff80c50c7218f413883091816220c14690711f6a2fdc8278061180a0b6c2468485180e407c7ee8f9f075a1714205824911f2231442789291d0e1fd4763849b1eaa227c7b889230c8e193c7d681ec80c32ffc0628c0b17f62ff444188b117ee301416d8c070b8a102c5f982c5095600ec4c4810500e20e14245807700c2034422c41ed8ca23f044ca40d1867e075a062cc0b17fa2fec4418bf70be230144e2839707f60fdc1bb8bf3058a12b415b808904a2034414d825704aa00bc1ff847f05ee143435181ed018a027c2fc899905e90e5e3f58bfb18162ff44418c05138a38bc127824d0c7224c473e8e8b0c7a3afc13884ff1d263a8475b8ecb05fe0c241469031116241c45f982ef109e24a47438c0112de3f746028543207e153c2f8904f0bde13143618bf9089e132c1cb83751e963ddc7b18617203a407c34c8b1700ce152458447eb97f6302c5fe8883180a27145fb8bff13720fec1fb837717e612b425580890fd526e65fd8bfd1816220c60289c518022ffc60283650d8526d6255803b136a26e437b841c8fd70dbc1c9441f87e200143f5822e882f213c72f883d0e4203c40528417083d15de1f885771cad25e66e88dcf12f205024e7c23103ad27263998a430af113ee39e84fa874b06ac0d7829b098a1b0c1d283711319271e6058bcb1065271634e854b1712302a10eccab04390a366058b890e3d07b65fb81a3051a07b24e1c1fd1125270627f8e948aef38bc2bb8bf6937f2c5c45b49b78d4624e45c98c06929300143c449398d46078c0b5841a893f25245fa42859d523aac142893888032fdc5ff836513122fca140cbff06ca0a0420089b7093d268674a8eb3112a26843d949b79d523aac1448285063d26961e99036934303c41f8499b9c5e2fdc5fc8e43019225d21e8cbf7058a0f420a5cdd10296373a1e5c0e9079525be0a286c318012476264896e92073f247e5848188d611cc60a43d197ee00ec48143cb9f6a3ddc7bc83cb07a2276432483f1123a3b1c24d89590901050e0a1813e93330dd4382457787e209bc2bb8e54932f090c29149959faa197441587df0da9264e76582fe932311a4228498fa07e160c820498d835e06ac339498b88ea141a4c4cbff007612ea4c3c2ef09ed1fde03187f6930b397c494497792ee0e1a45dc33716151b7e0d581608ce70a6c45d431398161b7a08fd01d1f6a3f0432d865d180e3ea433a8fbd1056407418987df207e410408f86730b0a1f6c40c498380661b861a3829b0dc222ea4c0c4db1cad25fe115878a92fb3e04499497b98162e24448854a8ecf0d943b3497983fa1e224bbc397070925d627b83f080672ffc1b480328d871b0c6024973807a00ec2c44145828a30124b8cfc91f9623e4239846b046125be050844e92db0fc4744449f893e0e3a4b5c3f10c3925a6234831e92bb3ddc7bc865f13a6305a4accfc91f9602ac28349579eae3daa283ca430a0d25567c089331f510f467bb83d11ef1204e4b3858a8a171bfc28546499caa395c11781fb1025185e7da8ea105ae3b2c17f87cd1d3a3acc3248f6f1d8e3e1424d89231eaa193c7b58616923b3a2474987f51d3a24723becfb51f5e1df24a9cec7093525461f88e891d39030622c806f0181253e052808c8efb3f0432d86750cba20ac33187df206e411c23c877c871f2ffc1c78c2d071912962528494929b02840914393872630124a5c19507dd015e7d58fbd00ae3e7a40dc09b1035003e018800e92930294091494789562c5c5c986a70a061cc445e8114859f301c4b38b171726106a143c287059e189c4a2c5011e951f765e58ba70fb91f5e312862682e7256c3eb416d82e605b41f743f997f61ccc08983f8928728cc2bc44bb97fe12ac1c344a9897612a2419cc0b171220ca4a0c70703cd11ee5fd8b9308f523ce75488f31d550c0634581e6845308a41808fb509fa18b249dc68b127524fe6538464927b2df42ad445b92ea116a49dc18d03cd14b614c8bf903ce1bfc29648719c8221c45fc434b9ec630045ff8f4d0a020d2a384c8030f861c22438c50f10e124e647981d691f302ac0eb88f19f9211bc7e5487187e2) (ReplayFast.packedGroup 6 0x1b4c60347058dd2273412c45db97fe2c9c2c444b588460cf42b443e797f61c1438d883287b72ff40bf84b4864b0f6c2ed4173864a05ca049cbf5064e075c04983e68e3717ec3274273925a09ca384c3c30e111b3e1f1865088f71cc423d42d585aa1b3a384c33b077d1c165e58c0a8e07216c2cc433397120cca1f2c3e517fd1bf62c88a8c8da72e4c36946e1964e1ec41af46d3980e2c9c43542ed898a014c05282ed025d1b16605888b1712152a2d6c1bd0d2e16b235dc22103ad0ee602483b88b03301c58c841a8af716042bd8c148d672074605427f84fe1e2a22ad031075a115231dc63b17fd161e2c3859e8d63105438e89848b1f163c07b8598886b10d421b83b4882b17f44c28415072d02665fa81310131196e0ba8573065d193e42386c2861739f4743830b17f519165e58c0a8c873acc17f4639920a24045814627807612ac08246238036006400e80848c433e141e5461797f6187c27f88da800f257400383d48bff21145fc45fb8d2e30122c4c82d0b1117e6033844e897f301425084bf092d09567e5847304a907ee44981fb10f5174625086d28b8312ac3d345959d0e1fd22bbcba90ee9112e45e844a86071cdc1ef425d860609722b3c09b0255132e5fe892b10fa132a2a9cb930a85153e17f8308823f00ec08f45438e66250a237c74703220fba235c46f08d50c5e7e88316836306c4426451d90723dba286c9c310f5132e5fe87bd11c6132a283ca330d89141665683de89cf001c60b430b8bfe023217dc2fb0615101e20387ca89970f7c65686b889531fd44a9449d9ba21e246e7449b90c2218c60b449586ca1272245c22309ed11fe7c283a4829337440a48dce88d711d423589ce88173d2c205447d821604141a886a6883f3f0c7ea4045808a108a20bc4a109cd08ce72a82331cad102e25180d11ec61892203ce9517fa268420f88948803260472a43ff980a1a5c3b643098c860c22138c27106110fe63218644874f09c43224303874e0c0a17dc3a705f50f2e491864e8753248c7d743a592463eb2166c2cd12610936126893085ff3b3417f43979cc224a21c8ccc50e350e361fc8c02870b22042fd40cf819e30121c1c9c918050d4e4a68bf4869712a4602433f8e3e302a187c0e30ba109461228250860321fc38442f7866e165217ac9e30d610ab602a82ac857709dc15d425b84b61252094cbf5026a04a20d2c6fd0d7505066e88dcf129205020d0c1a50342074a178c92b04e721f4488406d84e601b413d42ef9d661882046c08d11810aae47a81e6851b301c58b896708350a2e2e08cd50b1d0a264de89af16110a061d483ab024505ce45e817303a9096e73e835284af0c7c1c6403397f600cc4e342558e06247c27141df83c230a40ef4249807a0d120a5c4c5073503c6427892881a33e0c49940cf86ca1b0a02bcbf7058a06ac483403397ee015c3358bf3180a00cc42683a5180100ce5f98c0517ee0b146058bfb019e00cc60040cf97f2068c3c289c4811b270475940338be22fec0198c050d3a023460380570cd62fdc1a384c5019e06ac0d7898d09da0342067c2ef1c5e17bc72084f7180a13141a385f117f600cc12a869d011a407c603824f049a18e44988e7d1d1618f475f8271109e24a474384e51d960bfc1848da917e6015c335907118162fdc12484ef09da095c7ee85ef1c8213142ec83470be21a740468c07075a407c1a68685019e38bc127824d0c7224c4745863d1d7e09c474384e51d960bfc1848bf7058a19ac6058b8920e23ed4827855309de13b44e2883f12f640c433982451d2a22f41ba802d005e1cb438282bd1d3a2c341d18db9066e3e7c4da8f771ec615dc0488f4b0c96230447c87cd07c63b1c32882f11ede126c32e8ea91d56159c23e825b0512052c24a845101e20d4a12bc2570ce509267ee83ad058a19ac7da904f10020a043358801075a3ed48278c6302c23e7c0688375005a00bc124872c85030af4120823f0e5e0344016802f0e5a3e7c124425793322fd212ac69d18162e24476897b0a462aa43588242849323e41d18f771ec6192c1f186510cba1b543ef882b1faa3f047d689231f0a3dbc3e68f4b0b8a047e2558390806730146008bff17e607b45fb8bff17e612ac01d89770b8a301c5fd82c50dee1a7416d831312f609147ee8032822b046c50a40e997f6063438d8151060103463358347098a1b841b88672811b0d343af897b11790186145843a80672fdc02b8c0100662ffc2808e2f049e093431c89311cfa3a2c31e8ebf04e23d343228f630c963a5475085eb0bb20a0475b8ecb05fe1f347b78f851246193c2f78e411c962fe41b284c5068e302c3358bfb171241c482788ed0d0a1a740308bf7180217bc5fc8bff06ca13141a3866b0aa62a7404685c5017e26340b08982811b300434e85f108020cdc45d83830fd2057c121406180c22ffc5fb884f082e397c41e82ab1caa395c052808d071e08cc4b4845080c340c449480611f5e047c7cf40619d0e24cc74e88af069500ce262834717fe19ac2e280bf131a0584019867280af41c4717824f049a24c473e8e8b1d7e2fec8278bfd1d2613fc1468ea120623adc76582ff00c203445f982ef109e24a474387f51d8e126c41c8057180e407c1d68fdd109e24a4717824f049a18e431e82711d263a8475b8ecb05fe0c245fe8bf71802))) (q (ReplayFast.packedGroup 6 0xfa4012845f06ed00961a88bff12ce00944ff819503ce1bcc2c7402587d2259c28183ef108a0ec452280250b320ebc395815a836b1a9c2bc83b3032a22141bb81cb00ca040a0d4c2d10b1a0b142c889ab12950676398824b028a301416d86a7072505765c38a9b0dde1cc41c9851082b7182c5fc41158496271a07bcbff170e2fcc08a8777148e29140ae8bff022a30145228a47170e092c5f9820912ce1ec454689b1033a06d407b82ab037209642318bfd02b620c42c987fd03520b6c42642ab84962e1c15587b112321822155cc17035a156a0dac9670f622a340ce8193032e06d43d887330bed06d60f38acf08ba118a0aec3450d9206d45c3824b17e608244b387b1151a06e40ac82ab02b200f412587b102b623d40ae81e703021a44182847b05d50c1641e86f70aa90aae60b8acb03ce1ccc08d8578836b00f43d884530dee17da0cbc19d032606e40ac82ab08c504565c3824b17fe08244b387b1151a1ad42c4863b0326065c0ac81e70e6604520cbc967170e1ec4546824b036a0d445f983050672065c2818c048673114c1d84305970e07044b387b1151a064c12581b50e66079c567819d182e259c5c387b1151a064c22e81e684132f142a541c18412070430841b5833a285446181b5032e0ce2125c7b1170e279442389e3180a225458c82eb060a11843208b0916c61a745e28bf3072a2ffc4b38a8d03323004262824b0d6a18ec25981930dde05340f38733087a0dec208852a872b211c44a830513c627943208c050d3a033c600437b951a110c0ca8394860b278c6028847028a0c14440899f18022ffc2628896860b301442383050d3a25ba182c14513c6279444a82eb1632301442387b1170e2c2c2f88c01098a12641ce830517e62ff40c1884713ba301426284990c9e12ac2bb877517fe19b446388cb051a0d1c1bd85170ac10e7660289e313ca0bac1ce88bd17fe12ac5f94305980a051442389dd112a2c644f189e505d62c2c2f88183113e2c6460084c5161617c45c388710cd60d1c3da856100b23244182489f97f2227c551842e913f30042628b19170e19ac1a388530ac20164182c3050b0a1fa244bc49909562fca44ac5fb108e1b64600488d89fe1ecc5fe800311b2075a37fcbf90dfe216c194488597ee23ec0c5487f93ba300a107c7330b9900460188010841b2fe41068c33041d205644b881490fb1fcc438cb35161516565fd8e7d0b29173e16485ce90d706bc42642079726239c51d8acd040d062e5fb87f30b6e062a431c2df093d2186171892b056d213e5c3881289af135c29941e5842605a40f2464d8b3a0d3c326484b9802134c1a38878908b17241a881028f0f1e1c0eb483d96320b2a41acbf9166a0a62309c377095911ce2398c068aaf2e9c3098cc50aad20b60c1817f09bd20765e587488ce719ac339481b97ee05a410981de8f1b302c3d688328eff0d1c1834357918a0d5a137c78d04de2fda387c3470a7d0e1e2e38075070d1a7e0ea87010d3d0b361668e55049a093c7178e2d18be395a25bcc030eee12da33bc4ab0ced0bf64a38c0281b7036c387401180221dfa046c2fd01191fa63f48c068ebf0dcc3af47098e123002313c62717e5150e2a18c028aa7154c60147dd93ba1f7240bc5f1167d204e605855919b6152a402c80517f914165fe85050c05048e17181228d030dd4340478b8f161ac220ac41501e1184e41a8c0a803b007400c8226803f008c00f82268a7f19ac22841e18e56184a0a1c53f02860782400c37106ea1cac1b8872f06ee05823dccb1f0fe62c22043c0b10052021a02cc3bf00b20ed2020cbf5014a01023c1cc0712111aa66038b870d511abe04488a68acb24fc29645418be22c2a1abc8710f05078e18f81528097083402588ac82a730041ab8c33077d03ce079815280bb01740f143f18ad2315c2b241b18d2e06c2110cda917e636e45fa83f10f1a395472b821b044205020a1c05b0d5d04fe3958540827b04fc0a1813d08451c6e274869706e61c6a387c7b90e1d1fd616f872b05651fae60284cd0931012e106804b04091c1660085ef00a61c1443c46b18d6203c23f4c7b1170e166a3a4c7fd0e9111ee23d8bfa8f972c5c216478b930a14dc07847839c822fe45fb8e2d0a6e25d2355c88d0abd12d625a81d68acf2fcc01b8133020902360468952867b075c18f833d110911ce3d8884288d711cc235423d97ea04c42b3423b847a08ea047c55f0ad2023c06041538d56054c0f3470598f20eda12cc705139609623bfc7c1104d1ac631a8bf91c86392c358477d9d0e1efc75182d68443217c1108bf88eef29244254137853604da207c40f163e07823b6c4c5068e01ba3b3c813180d1d7e0a2836511fe2ffa182c0c10f9d023646286351c9626147448305011a2fea14acbf70fde0a523abcb1916091bae5fa84cd0dd51aee1a88578842f2a74818411197ee085c01a893881fb03f408885788cef292423744e79472120452084e684ab09547e4450f97ea04c440d41df83be2fda258cbf51b7604e428743d787ae167a117c4b117e5089e72a8e57045e2fdc29b8bf9044e1aea091c0a70eee048a2ebcc0b112e175a13ac6a3012223ba04ac245114219dc5fe408b8116025413a47478e56228239bc69908091c7e342868d18291c6e2da87568ba722f42e981d487cf0f9c1b98c048da7) (q (ReplayFast.packedGroup 6 0x3a341fc8e7d0ef9101e2038c048a8f05fc42942b197fa3a4c27f82b08a8b23cc00e887302b1133e19184ce805730040158365180900ae71788c50c6a0934005802b07723a3431e83f91cfa1df22a1c00b0c7a39f4745451980163a3431e41738b8a0792015c8c50c6a09340058547180a14646058e2d034630044628635049a002c162878b0a8a2fec73e87851d1618f41fc854318021c5c46c802b099a05ca015cbf51b7200aa2a1ceb71d423a542a145479d1a18f41fc8e7d0ef9150e60284ab061e2f2c42388770a8605fc602866d0f4e06cc4298c068a8b231431a824d17fa3a4c28b83f90a8a13fc5fd45459d6e3a8473e8e8a8a872f2c2eb402b828236a401542d79d1a3a8416b4519918a18d4126800b1d7e0e9c31e8e7d1d15145e7498bfd001618fc31e84ff1cfe3a2a115c971045608b448144d993ee27ec25942f38be216845844107898619e4083416f85e613640b745118e922ffa145c28b17fd141e58a8518887f301c58b8842861f1704602409997ea0b7c04c4157980e2e1c35481e7199e0c3a0a7c14f02ae10fa281c6c108dd13de336855a89e3302c441824b0e8103460688f630c49137e2f78296898f2c140a2829688fb0934462863488f705dc2b9856282c31cac0b081d288d30bec34d825c88c717c402a829688bb1f0c1a74453828a1262226c0e70f7504ee7e48a391f9504be04d8469025e114409d86531829110e7b18c01073a192c4a287cc886b05141b287cb17fd10460998047025d0a5e60084c5052d101e255836511a50f6e5ce893c832f30042668196817702ec0198c0287732fe47208537067105360ab814d0bc905ce47988d902e503be07580ef0b3104b6602822f0d9901165fa85710ae60c9c264812d0b5e01121abc3570c3901de03b83c0876703042b443b19226301a1d7ce951d390e763238f631edd0e5646284f686f7149c29781de826304c404d812e86c3101c4a943438a4219c219cce4b13090c664a78bfc862b300c1f787771089078e60080210046078a182cbcb11b90b8616982e118290a8e34b82a2859712bc2e842398472217c5fb42bb97ea13243fd4275820a01c413a42b19d423ada155c7bd0b75088672a8e5710d221bc60b4209885222f447f4205898a1c220f1c4c502b5072e27b8220839301540a28347098a17bc1da41c1980e2e143b341b98f421f3a0dacc070d0e079c4b1858a83670ff46018c0b17960c4a0d4c66d0ab106762ab8c0a832f30041a18878832b2fe42f782048303165c485417398020c7c2f783b90f0d05be2fa854482cb22f43e5415d909e302a0adcc0106ca078a0acc8d909e21eca08dc3370b662c2a02ec319062900e601c835b00c6017208ac16502dd043e3ea8c068207075c33f8035046903de46d88f31119019633587c4805317542b683f0804f180c08784de804b2ffc4b3824b0f622e1c5468025048a222c4418891111e2ff445e8bf301ee009c08d8027170e1ec41258bff12ce2a34012824511162244447888317fa03dc5f988bd04ee060460280290206222c448888f117a00a45f9888317fa09144b38b870f622a34125803d0de61bc444081730002300408a8777148e2914366806505a20b141658591034e1e7c3f288f508c60d845e286b280cb1ec41468967151a15d45f9803d07d2182c1d8815d17f201942a988451612184c26389190b2104565c387b1051a259c546857500522fcc12581c10a0e079c0ac8157107a0fa430582b90f2a11f40ae8bf905c62fd4584815b022a131a0adc82f0a061bda081c5db068a16341f4860b17f2040c0e5818b0a85040e4418bfd048a222c5f9858d0f2a2fd415c82e30c162fe43bb8967170e1ec45468181111e092c23e86f702b6040c3058bf917e6000460086cd00ca154c309818a82b72204380815b02ae216c2db832d0f121ce42e68547149a065a0adc1810652181415d814d089a0ac208dc5d30de212cc1a2858d0eee291c0c98c0500520ad43058bf9023606c40e58b090aa621142db84c7123220c208dc18b0a85045648c87910bd1009e6028b870f62092c5ff8967151a0094122888b1122223c4418bfd01ee2fcc45e828d022a00a40ce8bff004a222c448888f117a2e1c3d8824b12ce2a34122888317fa03dc0148bf3022a009c00083f7110212cc3bb8194804f259c5c387b1151a060413b8bf9051a092c0ad8027095a0ad4168811b0df906762e986f1096616343bb83e905720e4c600834706e2009a0cac6cd180100a634b869d11fd009e1718bf912ce009c41a88b70cee16ac1c940278aea19ac0ae8b090be20fb46008561010213141348673089e14fc01480270869057627485a307e1056e5c387b104960ae435f82d10e76221408dc7330fca046c2bc41159116224444788bd11062ff412282dd11aa23fc34e87a311421634378888100021f0405183da81ef2ffc45e828d0ffe1fcc0d985d317f209dc16e82b3180a235434e88ed10ce19b454c85f10aea05fc2b04025970e092c07b802515fa152a012cbff01ee3014125814505b6009439986a7072500963d8824b17fe259c5c3828d01ee05144ce899f1802301416d8a8d022a152c2ad866d02ba067437781830aea23dc27681c917820094336882510a62fe2012cbfd004a214c600402597f22fcc0a681a907d206d4399835104962fcc0d687b1170e) (ReplayFast.packedGroup 6 0xdcc1bc86a100522fe459a83fb07fa0d9c11786610b6a2fdc2d98bff1926302c5fd80c3016a16d45fc8c0b06e6131434b8c0317f62e242d983790d420ff41b3822f0b721ccc39880c717f60dcc26286971806302c1bc83fd17961b12063c2b305c6031c2da8bf70052302c5fc83cd18062e2459a85b317fe1bc40ea80cb06e6131434b85b317fe0de41fe8367045e16e44ce870681971fcc29640c786c622a43db8189031502d605a8c0317f62e245fc80df071a044c074888b087607bc38087f1056605ac0e982e3121a16fa05ac69706e613141bc86a117f202d40148b3518060ff41b3822f0b6a2fdc6058bfb171206343f9852c81870b4448a82b4816b0b8c49782b2815f0e6c35d409b8e6603a2014c029180a0dcc60186970e52271c5fd4029980a13141b985e1068e13a431880290cd61a5c5f9834b09ba026c35083e881370b2438982e109a214ca04bcc01078a13041df40159802005c00a872f032d022e54e891680ef05141b28510809b300c60583fd07f60fdc02984d3068e17bc18d82e50f8201dc6038b850116091433d82db012e05fc0bd872f05360f041c982510099025e18d82e507ee0fec3e08c0300ee301c1fe8c0b170a022c1228bfb0ab60b642f7834700a6084404d8097042615845fb8a9d04a5026e2f783f707f60c6c3e0805305ca08446018c0b00ee301c5c283fd05b6156c15982b717f6026c1b2837517fe08943b38a9d0741026e057816f0bde0d1c605805309a60f041c98063018e030c0668c150136031c605833f174e2ff409780a50fee14fa04dc561016a032c0eb809b025e2eac3cc425396321fa2045c3f707f61f0417283fd0a2a0acc34e883e80ef0fdc1fd831b0f820b942f783471806302c1fe805309a60dfc20a8077082a300c1fe89c517f501de5fd8b890ab6094c1088853067e2e9c5fe87f5014a0bb429f8375011601da20acc0b048a14544418bfa86ff0fdc1fd831b0f820b946018c0b07fa19b41bf869d01b62fea1bfc2b3048a2fec5c482d884a717bc1a383fb00a6134c0bd82530e5e0f0218dcc0307fa271c5fd425382f60a6c397817f05ca20a40dd82530d3a09441c9425387fa05fc5fe883f1806302c5c48bfa84a30dfc061869d07260acc15b8101019a094425b831b04a50e5e20a8985072e21d41ca445d9cfa2fec457845d09fe3a544b54037806e1a522abc69707e70fcc5fd454f930a1c7411143f387e61fe43ff869d0a9e2204662899d10ce300c3d682f5154215422a9c37d0339153e1f987f90ffe0abc601454381461cba1f9cc030d3a2c7c582899f07e62c2c5fd869d1102271421787ad15460d3a102cc0106ca0812295c67f08ce11b410a451998062e4c2e4451780a6103226bc52b0b6d131e052870e8447088c4c2839710ea122a24ac5551c960e5c1dc8e2f09150e0621a843f0c7a1efc1c0410f821e2ffa1d2cf8707490ea67c383a887973e1c1e5439d90720e7223ec8391ee111ce3e6839c85ff3ad417f445d9d6a254a166c2cd1d1511361668e8c80170b34005424d849a3a2a21fc24d1d1910d6126800a84df09bc7444415918a17f21ffc8c50c69088e11185fc87b7223c32643698c1a131a081c1a302050d6e3c38c0086473154600829702f61cba0b0c37702c10c2e10c869e85e71fb422e42d786e610d2138c3db1815072e17484d682e7218c5fa401186d200420acc8990f8d047608e8c0a828f051417940db8b96302a02fc0e1089900ae1ff805f1c860b3446286b10a320c8c02f8e43059a23143588519061609c40158f4d01b62f2c4458749180a0514255835a81b709c45e5802b1e9a2c7c3fe83f3122a222c6d4805f1c862fe45fa8db90396243c7168dd11b9e1e5c01d82c503461e3c0a38159102a086440e80db135205040b9847282b3017c72182cd118a1ac428c8bfd1d2a0b5c0ac830905fe3acc74e8e7d1d0d0c2e2a9830906160bfa191c99b0aa60c2418582fe855f1eb44e2427180be390c16688c50d623a3428c8ebf04e2264c73e877c839723140e5411f8d3a301208ecbcb121104666008365052d03c637b88a480bf04646dc822300be03c431a824d1106222c2a18ebf04e2264c16b84150772235c71640f1980203c460281ed023903c660284ab108e1e9a02fcc01023236e41118635049a00ac7a680f10a323a3421f888b17960c8c60284ab00be0abc366811e80bf2fdc2e282c500760f44351809102d6017a191cc07170e0c3c191443f9d7e09c44c98e7d0ef910ae423830e8647211c2a5411f908e271c601405f80760d94255862700e2017c18f81d7023e0c8c03a843e880f11f475f85191d1a09c44c98e7d0ef90e064c98270823304642038c00823304640158f4d180a12ac34b869d18021fcc58f8365160a0fcc4cf888106b5046608c88c501e10d6e60283930992300c24c88471389046608c8ebf1c5e093c12685191d1a09c44c98e7d0ef904764e28c028233046408e42d79d1a1efa08ece2f049e093428b8e9317fa231407882d70b2a153a08cc02b1e9a04646008099180219145fb82c5180a101c2558365099a0abc24c88470f0630041b28bf700761714048842b063e0c8c08f4119980a30041b28bf713320b143138119023a12ac01d835b07020f0c38882af03560a6c24a4555844618d22a9ce8d1d121392015c02b049e093446284150a32))))) (q (q (q (ReplayFast.packedGroup 6 0x1361fe86c4802b2ff400a8bcb0a7a300a00ac0151802300c5c4888b179601746018b8917fa222c5e5804d0d1e30143b180770f9e046426284dd10a6221c157404d97e61ff45e58bf500a63014026830f17fe2c7c1b4405d980e092c2a54045900e0bc200acbfd1796005429e8c02802b300c602804517e62ff45e58c01002a03b460381b311162e1c3e7830f17fe0a3458b89670f52082445e80d9055e043a022cbcb18022fcc602801500be300c5f98bfd11162fdc3408b8900ba03b416281a30c4613141a385ef179610bc3e786ed0eda113c4298423030605d4202873702aa152c03380bd13c60efc1db8429028a07ac0fc81810d460afc1ed803d055e08641234015898a2fdc5fa86eb0a1e014c42582c905ca0134050814517fe005402287cb180d01761fe829b05b205ec429404597ee1a0416285ef008a1a641ae844702f60554397805d03a5054648e869882833a74137814112d904661fe883e81db279427d40c983ba24e202fcc0300be03245ff8bcb111610bc0768523154903b65e5880d101e1e32064cc03179630145f982bb0956300426286c5108e126202fcc051796017c3fe80ed00aa301406440ed97fe2c7c0e48b0481cb006c010897880bf017c60380ec819330042f7811880bf300c02f81951801017e5fb81a3138e41c4423837f180a2f2c5f98bfd09fe36a41ff8e2f072e10fc1588e9301ca2fdc1628fdd075a10d431e80c9209e3ed4311838d17fe3d2c0e488ff07f2017c80f88f904e61da43b88dd11b72148c10f826f10923a7472182ed0c3e11cc1778f5508fa0544328865d0daa1f7c4158fd51f820de473e84a484e70dfc5e58bfd01ca09cc602888b17122fdc5f982c5138e211c0e4805f00aa1f3c31c85f1180213143b68719068e021405e83b6871b2fcc1878c0086ff203c40687ad138d04765fb8bf3095600ec2e2827481cb301407287fd179604741648bf4823b2ffc58f81c9160903960728bf7180a2f2c08e82e517e904760e48b0300aa212400a40e5823a203c40687ad1805017e40d83370302178c22340239d56017c7544021804600840b640df81be03840b7401b81ca039c0b740198032006c0b6411d9806271a076cc01180a0d1c2f784c51816015408e8bcb076a1d7c076880d0f5a300a0aecc0b111605721bccf4b0816128c1d443678bf21cba181c8e50605050600f8140821f1b04096871907ca010c087436389be30020e4c1c918010d4e6058ba70dad03460688fa88697392c2a7415d979605720d0ce95034100de5ff8365079200da176c2ed09fe190a176c96d05d90cce4be83a88423300c4ee8210864705b44be42ff8cb612d2176ce951d3a0bb417f419b8336205a128c8af0a8a1172074cf5501d106864b68250832b19ac2a3401597ea13241a98195002a0682074c47d01d10c6e60587ad0d890bb673e896a832b30041918194859330041a384d30e09055e07080e301ce055a15dc36518010ad637285b508590a9e5fd8e7d11063a1c1d742959d56228c5fd425388fe1e041d242519d3a1172116c6f30e19084e5fa84c9093d08461998c02820f2fcc261810b020e00f42c441e180aa145a0e1c351020d065e5fb89150529062e7ab84a283131a0c6054187845a161a0b7c87b17fe1404600416d912630020a8c0cd079504be5ff81d7063e00da089c573022504861cb83b91c5d00de2558036822705dc2b040fb9c821252074c3a5019b3d8c7b540cb877631f41db409b81363012061cbf5009e0a9a05acbff0786133a04dc09b06e61a5c601872917f6271a04dc09b17ee06c45f9409b816a026c1b98697098a0de4350875481370dcc04d86970e522fec4e38c028137300c27980c308be070c29a80cb019a03a4171869707d20b441b9802917f22cd411781ef18161ca45f984ab02022ffc2d38bfb00aa0f3436e809b18062e240b6818d0e620bd40ea409b830e300c5fd8b890136079a074c0cb09e6030c22f81c30d2e0fa41688c030a6a03345fc822f06e607bc605872900520acc1228bfb17120f3434580e90e622fcc0ea84ab03622ffc37180fb02da0bd207dc18703cd03a6605869709e6030c22f81c30566091460183730e522fec5c480cb045e0fa4168868b0a6a03345fc818d02a2079c5f984ab030e2ffa066c69706e6209c1f383e902022fca065c69706e60e4a061c3730d2e0e4c60183730d2e13cc39480c318c609045fd81c3019603fc5f940cb938e0ada061c0cd05ba2fe4171822f06a2032c6058c0306e61a5c27a8729098a00a45f984ab01fe2ffc06186970d420de2061c3e9166a1fbc14c86ff06f20a6c0f78bfb1712030c1c8893a819b302c60183730d2e1ca42628bf301fe0afc15c86a109221b145fd40cb89ea1a5c262837301960a6c1bc40cb898a2fd4052804f0d59031e1b985e70b5902d605a8bf5098a0294356804f05761a5c262837306ce0de414d840901f62fca05ac697098a0dcc1b383790cc21a8460180b507ce07841f4882702022fca05ac373098a1a5c60183790d420ff41b3822f0cc216d45fb85b317fe16e4605802917f22cd405a82450e562fec0f78b89071a031c2da8bf70b662ffc601802918162fe41e68b89166a0ff42dc873103aa048406587b708b5032e5fb8bf90aca2212063c18d018e0fa416881511109031e5fc892f0fde14b205ac697098a) (ReplayFast.packedGroup 6 0x30046018bfd0dea07b45ff804b068e13145fb8025180e01441fd896f025a3d2c75f8e2d00ba0ac44c98f63117e3e7c1278e9309fe0aec1d3847307c613a482783ad203e2c7c7da888317123f748188e7d082603345aa80531f960a0c4f980f480a7194432e831d11d620ac373847f00a614340b78e43016e0452066c6f51816047c60283fb12de07cc4418b8909ee07d422780670f4502de49a86b880a7005475f80e908fe12a4010805280a313bc2f786990e5e014202ec24f1cfa0932025c01517ee03b402e8c0718162c645c387b10b36063c2c0804b01e62ff416e8c0502923004066824511221e1404a88d502be2a4406d8163016e22020afc18106b2057c17540cd980a302c2a5884702c60c3c066855717fd05265fb805d180e302c08f8c0103da03e60128c0281e713c460140b785d61904075858c809701746038c0b17ee012c1258c02809703cc02e8c0b180e2e1c5fb87b10b0201d458c859b01da30146058189048a036c3368015170e20fc5fe82dd02fe01b413d82b3111e22443c288d50d1a1a141618c010bde0cbc05b804b0b0615ec16b81bd09421e92079c05d1816301c5fb811f180600940f68c00819b2c6415b80cd0e6a03e417540cd81e60ada02ec05d1809031e811904708aa09bc247825b08d101760768bf71816005402e8bff180630040638557012a06ec5fe81b711420fa4120872f0d860e4c080829a818f302c5fb805d17fe2c7c6018c010a762ff444180c71e96009480f84c520620eb42f783470c62111c37a8fb50d3a1a343428697209e05240a280cc8203040441341bb98162ffc2ab8b89163e0cfc5d480d707fa1eb4217896f0de207245e28bc1068a096442a41499fba3d8c00a8ebf1c5a093c7498bfd09fe0aec1d385ef068e016442588f91b723e7c111843f0562264c23988bf07c6194432e866304e6097412d8479208e23ac41586e708fe03a440884a9029236a40ae40cd8d3a1a5c4e282af1609031e7b1801501da06ec02e8f4b1d7e38b41278c010a763a4c5fe84ff05760e9c60186f51f6a302c2f78447068e18c41d6903117ee009480f8fdd1f3e077417282e71b72031c111904f087e0ac44c9847307c603342548e7d1d0d077600a84c51f3e3f740dd8ebf1c5a093c7498bfd09fe0aec1d38c0b11060eb45c48bf7056e39f42098725049a05bc3ed82b10c96264c1f188bf0ca211fc32e86e7105623ac18e904f03ba031e0638373097a16c21afc37505350abe3ff87f90f5907c6827831c83932ffc58f84d883031a5c34e886682f30ff414d82d9030104565fa84c90a1d01760768bf71802300c0df8bfd0a760b740068c0b061e07b41fe83f705361a742ab80db0e5605e401b866d022a01b402e81d6837f302c5c4830f03da1a7408c4009974600220decb1f117a10b20ddc2c30a3d06de11f88a081db06dc0dd80ed17fe301414d830f180103b60dd81b717ee302c602829b01da05144cf899d12de220460085570d3a0d1c1b18c0303e22e243e740ed97ee2c7c60581c917ee2c7c60280ed0d3a1c8a076cc01002a06dc0dd8c0505361b34361872f01da090403e80ff0c1503b66058bf7180a06dc0dd829b18020c3c0968c031cfa009480f8b891f3e3d2c58f81bf037a2c242f88fdd1c5a2ff437a82af01ae2ccc19f84610f5a1bc4259834513f603b2157c0151d7e093c12682af074e0ac44c9844307c63d8c0de904f2062111c1d680cd09520e5c74341c9980e1ec41af8c0281db096442a40cd917e3ed41298f5501da3dac32e831d11d620ac37381c901990e8612d825c80a7014c743439b924e17a2029c34b067236e411382e500a50de614881e685a30de41cb40f385a20b140794391a09e11e2141cfcb0e9a27d430a411d850604721c6c81706ff12e45a24219980e18da0facbff17ee2c7c38382d10e4a079c237821912b60baa0f8c1f103ea157a1bcc71d0671037e7de80df12a90c76334831c86d7096c17d433b85fe0eb217cd02305f10c8e33188eb063b09cc82382fb08f2096a188cfd106210c6e317904486070f4c81c42ff8fbe199a17cc7df20710bc67e18fd685db3f0432c42c99f823f5a15dc4350c7d002e005863e855f10d431e427f801618f2139d0710c6509be83883ea84b741c41ee4247845e1a7424b421984322ffa045c66d0115087e2a98c0a8207040c5fb41dd8bbe07720c3c30317f9009658c802480bb017460040118b7a061a006c00d002105761cb826e802b0054605815d0fba300a0aec21f02ba301c0ca8c00843f00545fe86f51805086658f82f8841317bc17f415d802a05720f5c6c10d25078e1f18656802b005460141dd8cca14ca029c4d300a604c200ac01507ce30020e4c0ab064506ce5aa86c6830305ec1d0413b92ca10f200ac0151815047613f831e821f0d1c33940cd9f6a19d40668fc081db3ed432c8fc11f3e03a2066c0cd075103965f98bf717fe00ec2e2811d06ca12ac05c4077886204ec03b40d981ca096a03bc49b0fc1017e1b5803b0b8a0c7425d4015802a300c02f8077180630045e58c05009a2fcc26283650956126203bcbff1796222c21785231549017e5e58c03101a203c18d405d8676078a00ac0151802300c0bf85ef111619ac1a38561032a301c5e58bf3180a131402e876d0cf6278c4f284290ebe01642c181c117fe0c3a02ec3fd0cf5)) (q (ReplayFast.packedGroup 6 0x14944018809043d05260d0832a82432cd41e680ca822b0bcc0de411190060df2087c9a713662c2207ac0f503d5040e5fe8883175208743374101875a407200fce2d17ee3d2c5ff82870fae007c10d81fa81ff0cf460040f39f7a00644aa408581e6004c04240f3898a02fc08740ed80aa181206ec5f110a21ed2067cbf910da142a066c4cd068e04da065c8bd0f71031e17181e08183090c2ff40b7915e03a2058c161002619ca04ac02100361922045c29b089d01065fa82df0081021605f816080bb301c80f83ad018d0146812830280972c643f98b0a80930ffc090401598162eac028400d980a30040428c0b00ba301c5c3804b002a012416e800d058a068c46b82bd0d02204c2ac872b0cda027442040859806302c02e8c07170e012c00a804905ba003416281a3180a213446b81b1057a2714342868d1026156442389e50cda3004340830f098a1cac5ff884106820a3413084570f5214ac0b2820c810311343df405d980a012c00a804905ba003416281a31816213446b81b1057a1a14346823f00ba3004340872b0002131414d834118062e241a989c50352115c4f2830f108201bc2958bff04c20834036c2430a4901760248195180101464ee854c8097005402482dd001a047c3934049801a302c00a8bfd110630040248ba90096301c5c38477067e047c60288470eba033c3618727098a091c5fa8bff028a0b8c0ab8b170d12300c1f281b48097302c0248bfd0096021c601404b97fa302c0248ba91802220c00a800d058a068c08f8bc517821d746028bf5098a1c9c25682c103da0b8c1738bff180619bc3448b890dea06ec19f884713ca193c12386cd12de12bc25085ef0596012c3b686530aba0b5410a82030b7a1a8c2cf81df007a10841cc816b0a120a2c1058ae712c227ec4f9879b030a05640f381c511ce1ba40d282910ede07fa025c4a1095e0b9c17184c50d02302c44182c5034617bc1a382cb0096029c03385ed105a1a64474856b033e194c042806d05a9012e1a382e70346183c227852b0ca60b542de881b079e040a024cc0118162ff4441800d058a068c2f78c0317121bd41a3804b00a230045fe8c030dea0204429817b001a3014340829b002a0c3c5ff8347098a113c03784590e3605d40258c0b17120b140d1883f13ca278c024869900ce12b415e868503d207e404a815508da119c02e82d48093300c6058b8917fa012c41f80810dea300460284c5068e214c0bd800d0d020a6c037830f02ea060c2f78883058a068c104817106920122028cc070626014423b87cf108e27946028b9d174a1db40df8bff0e8a07044b38b170762044445e8583011605d40eb8005016217ec36c40b197fe05945868199071a2b5a04acb1f05d60da2040c04b17fa300c6058b8911061f3a024c9e517fe22f43d6862300922c7c37880cb064a0d12036c21500bb16f41e7404b98022ff460186f5068e302c5c485ef1106005400682c50346047c3ae8c0517ea1a0426281bf0e4e12b45ff82e300ba2ff427f8e93002a0034605811f0eba36e42aa82bb1d7e300c37a8c01180a06fc7a583a7098a3e7c39382e717fe068c16084ad0d023f747da8b890bde220c162871b209e01b432984f70102211c055824712de1b3425784a10596085416a83d51cfa16f42cf824d07b20ac47b189930c9622fc1f1847f0ca21b9c41583e1009600944b380dd0d45020600a800d1816047c602872705ce2ff46018c01037e2ffc0d182c1171217bc44182c50ca613dc423896f0d9a12bc25082cb042a0b542de83cf07ae167c0eb83d902d20794207824880db3014262834710a605ec14d836709b901766038767004a259c58b811100ba2ffc6038b1717121d146028bfd110619b427b86c7108e091c4b786b50d25017602e858501820a6c044817880bb005400681a3023e30142568727058a10142b0808903d20a6c4db824712de25ca02bc05706dd0146605824b0625012e8188c07203e0eb4191400d816e3004058805d1816300c5c4805100962fdc00a8c05012a30142628c0b010e0b74006830f03da0a6c1fe86850d1a022404080db04fa19b4357806d088a054c08e815a812b2ffc2ab864f0d8619842a583fb0f82025205bcc01002a02c416e805d0096047c60286c301660fec1c987c1056e04043a340b180ba302c6018b8900a22ff419f8087180a047c3948c0080bb301402e8c01002a02dc16e804b016205140288bf718160dd41b2872b17fe2c7c2ab8723056501766008015016e0b7402580b11816047c60283750e5601743d183fb08be03fc36640b79816300c0288bf717fa220c0438c05023e30040f681ba810f220c5d4842e80bb021c11282b280a32fdc605801500a2300402e8c070f622e1c58c859b031e160403a8c03004a092c167821901b60c4c1a6897b0a9619b40d68bfd05d6075412282dd02fe01b405b814501de30140a781a7095623543d28b0b0b0620ec0e78ad706fe066a05bc01500ba301c0288c0318162fdc125831317fa0b745c3804b0a962c643d882190e46091444882b30b4a190202ecc0100ba06545fe405d9816300c5c4804b09d230040288bf7110620fc217884713ca278c336830f10a62ffc0c18779069222f2029c1ef08be1a62028cbf718163004601805100a6047c0f68c0080a700940ca8c0680a300546058c05023e) (q (ReplayFast.packedGroup 6 0x215c01f87f30e763a5401180e1057239f4120823f12d61cbc46d864f12ae01140ca901f1fba07b432e8f4b03e207a406bc82b083e13f4079402980361c540148c0081ab2ffc0f68c00808b2e24012896713760a8420e401b97ee300400d80450137035c602800d17f2302c0f68bff180607d45c480d5067e04841b98728808b30146008bfd180600345fc801b166a13145fb87f318162e2402280fd18022fdc601809b0da503f609085250f7227943988bc1178a05142bc8539031a22940ba810f007d011660081ed17fd006e0068bf917ee094458f8209042213fc6008e411c5a093c1dc8201089a14dc6058fdd03da3d2c6018f9f0dea1d340128fb5203e006c74982b107f201146dd81b50c8611cc367865d022e01145fa801b17ee302c6008c0503da13146018025180e2e241088883001a2fe41288b1f04120d1c3f983730bc21b6427482a3097a14e431886a105b21edc11b81cb0abe1c1c0df871303061b4407e886107bd045e0f88f631056037c1778da9042d011600d8bf71816300460281ed098a300c0128c07001a2fe41288b1f04121d347a58fdd0422220c716824f077214dc7208935008a302c6018b89180a0dcc27481410a72193c3db8706808b3d8c0668ebf122a01145e5876102290336100844d05620fe4749901f18061bd47da8f9f09fe264c23986cf0cba07c441580df115e0e544a8401b97ee302c6008c0503da13146018025180e2e2410886f51106094458f800d17f21fcc00d866b068e131412d401b8ab60334108800d17f224d45fb8c0b04a230040f68c03004a301c0148f63203e1bd47da8b1f04121d345c48f9f1e963f744418e411c5a093c1dc820104e2156c4e38ba511a2232475f83a702e62f04137899308e622fc367865d03e220ac373847f0036197c0b7895d044a216448c8117041d05ce6058b89107d033646688cf17ea05cc3e981f9019a07841fd8699044509be2268e7d0ef9094660081ed17fd08465fb8c0117fa09446058c0518062e241088b1f0cd60d1c262800d17f21fcc7ee81ed1e9600946038f6304b62ff46038029203e2fdc716824f07723904040820107f22fe458f820918061d347cf8fb5138e3afc4c98473117e1b3c32e81f110561b9c06f847f043205bc6dc8383098d096e1fe8729089e0dd41b8814701461a64183815e842300345fc8bf704a22c7c1048bfd180a300426287f303da300c1088025025a14e460383fb06ea051c39786990efd094660081ed17fd09360898540807f2fdc58f803e84972f2c3a44249980e1ec42c041f1a062301c80f83ad11d607c20dfcbff037e2502071cbab11061d0c071424798062e2444188e507061d2c376880481b312ac1b680d8847b0ec40ea40d98d2e1a8433e40d19b722fd474a895501b20342116c56700e203fa112c6db06f1088e2f8877e80bb23ac02e421f9f6a02044c988bf08fe06640a4865d1056086a10ec18301b905267da86e7059202ac4788fbd044e052210dd031075a0792039c07100e60a4c147832082832ff4441814103cd086674a8bfd1c822fdc71681b509160942079cfb51f3e300c37382c901e6256210bcbf51b7604e430f421597ee1eac44440c7818e2fd206fcf9f01d20cac7cf8c030dce0b2406f874c837f2fdc379885b084e06fa00fc1391b52390473e801e84171e441cd41bf84162fda0a9cdbb01f639045fc84b102a61d4c4a84141830e050436340e381ce038c0708935037d08362f084d484171bcc38141cf97f21fcc59a81ce818f08f406385ae841308b45fb420397fa1ae4155866d0aea15a207bc95501ee07a20dac0fb1c822fe45fb8e2d0a6e122c4a841ad849e0ce473e86ca828319b43a741019b72088c0a08bf4813b0274387405180a204020d3c8eb020319a40d381b505f6096c0d6904306360402100c44d04fd06ee0dd844c836f06dc22640c197f22cd4060417f82fe300a09dcc03172604ea0fcc2df0185077e32e81de83eb302c5c487ad067d047608e827a83e70fd45fc41eb966a012a0d4cc07203a106417f82f9035105c60b88c0a83d3062c0684149829225520cac195113a066a0f2c8eb05fe06a20d8c9a503c906a60d181a90741020e164882b10320be419d81a304ba096c0d481b12082085c04141dd85f20cec0d182fb03ba096a0efc6e70cc620ac0d188eb03bd07960d4825a83bf06a41b541dd83520eb20e7c465194e0a6207bc021003603da0e4c09d08ea1c3a0e2cc010bb20f1c1df41bf8da2079c3de88de81bb2cd406e41bb87fe0b4402441b781f615541a541b5a09209ba0d8d049072106b6824848e8353411c1c841a7a04a40d20d2cf5708f9068e8278272833f1884176419b87960bb20ccc3e305d906561e58656831f25b4272418592fa3eaa076c2e3040203b20bcc57902f1060611f86de80132934004405f80be2ffa0bfc95f0a3105ee6058b7b1736154200acc0b1712220c00a4179870e17220bac85910ba135a0b8c9e512f504de2648bfd014a0b7c212813682cb08c41864163835e06ac0ab40cf830e033c0f3415f868e1314339415d82ee1584219857f05c1056e605824b031101165e5804482471334091415986ee00b203bc07709c624942ee4157980a13143b2415588fe03a4010801b0c92068204ac3ff072e10fc0ae84e5132603a423f80950119054e0ae8e9c829f) (ReplayFast.packedGroup 6 0x2cc412c86c70c06079c3bd88370276081c4e5819306a2305c5468107116a082a033cbfd126a2e244418c07162e1f2c1f281b30d2500966058c03004a2f2c41940259802022c0328bfd181630142628c0317120cfc1a388830ab619b402e801b058a00345fc80250e36019c0d5879d0112059c15b807f013603742b1855f0f7215c42f580330a6214a4293837b0286027c16585cf0eb62642033cc01011601945fe8c0b180a300c5c483471106156c336801b015e01740328bfd180a300404580d101aa407c11780c30036302c6018b89067e009438d83471106156c33681ed058a00345fc893500ce0fdc1fd829b09060ddc01786f900aa01ec64880cd0fe632fc57386a30cee1c1c0678075030600cc2b040cd80ca2ff46058c05011630046018b89067e009464881ed1e96003472084ff1d26002c75f83a7003626646dc81b70562264c23980c317820eb438d83472062220c2ad8ba50cda3e7c7ee805d058a2fe4071818301ba15843dc8b0900660cdc1a1407b8116301460081ed1e960034720806517fa13fc749800b1d7e0e9c00d89991b7206dc158899308e60b1415b802f17f224d402e80d5203e128411784af1816030c5e08c0317120cfc012871b068e220c2ad8ba50cda3e7c7ee807b0fe632fc57386a30e0e027c06c80ce80f70eb43368bf900f617c43dc8b09081a00cc19b88f70a5e19c203dc3472062157c355818303f6035a033c06517fa00345fc893500ba3014600808b01a2035480f822f095e302c0618bc1098a300c5c4833f004a0eb400d871b1c8213fc749800b03da3d2c75f83a7068e40c4441855b174a19b47cf8fdd0d8601ec123844f0eda1cbc648816f00ce100405085491b7203ec0db82b1132611cc06b818301ba15843dc8b090bd617647178b1304aa3d8c06640ed89b6103a073cbf503560d1c49085630abe0a742b9857107561f62071cbfd17f224d46058883030e05bc06b40d983061d6206bcfb517f23d8c45f847f003e1d343f084f881ab30140068bf906020bf2068c6cd06be0e4a061c06517fa302c6018b89107d02be5fa899901530a6c0ab891d0e5d00960068e4100ca2ff427f8e930016022c6028c0103da3d2c75f83a71816300c5c4833f068e40c4441855b174a19b41388f9f1fba3ed402e801b17f2301c80e8b17004a0c4c4b381c11c5e2f0433b850303760e543668393148a0ac41fb83fb0442264c3978613035a11cc044807f115e39f42b180e912d616140cc88db0fb607ec7b1865d0fae07a4373862b0c5220ac40c862d034d026e2ec856d06b9022e0328bfd0dea300a032cc0b1802006c602800d17f2019404588071796026c394837506e21d7c603818102bd026e605808b18062f2c419408b980a019400d884d035621ac600815706e2057a032cc0b180621fc0328bcb10650196602801b109a21ac0d5829b180a3004605805d18062e2443f8065180e006c03ec4c50d86200412080a3015e01f2032c01b180a21340d5805d180621ac6058b89180221fc58b89670cee0a6c366405d980207b45ff403f966a3d8c8188029917e11fc00fc6cf03bd006e0688c0117ee03540068bf90036215c01f86f100520aac3de80e701c21fcc6028c0b1106035c071809b00ca022c06180f30186407c00d8023001a2fe406a81971d7e38b47208bf71b520e5412783b90a6e30143f9885700521ef460080d11816035c071809b00ca3a4c4a888af089a063c4c9808b17ea04e46dd8617034a085c1008309073a0aac2ba84c51f6a220c01f873b11c607f417188610b5e05b4054801b03fa00346028bf717f21fcc0148c0101a2302c071809b10ae1ef406b80650116131417185af02da24dc061901f004603540cb8ebf1c5a39046d48395049e0ee429b8e9312a222bc226818f13262fd409c8dbb0c2e06941008309073a40c47da83ad007e00f4371891912361cec2f88b311ec6255c199819b01da007c0c28fbd05e213ac3318c031f3e138c3148317062201740f840a9829a015409180a9100a3e7c193866d08fe23c40cf86e709d603dc06c828881ef3d2c0c580f71f7a0c5c0f885a9041903ce35e87e70d6e0ab45988b9d0e16124c603857515b103b625583650459030e5fb8c01181607b407c408b868e2fe41558575098a220c3de8857126a07cc35e86b7015a17c4231866d014e15a41ba808a80cb0d1c2628bf918c60904132826704c608fc03280dd03e6030a071c0290dea300a06bc02911060344600801b001a2fe45fb87f301aa1cec0cb87bd10ae301415c82e301da20d43f385f101ae13141a3829706ea038c05686b90406029c336808b89de022a071c26d04d6037206bc8830f7a238c07182790a09034600d80d501a2302a06acbff03da3002022cc07170e0112014cc0b17fa00345fc8bf700361fcc6028029166a073c41a846505c6015410940d18e2a300a022cbff180a0d942558bf70f5600345fc885703fa1fcc6038581163220f403a8215007a01c412b4029801a2fdc716824f077239040408bfd17f2006c0708537180603540cb8ebf1b520e044c9839503420e740148c011ec614747cf8253008a0b7c7ee81ed1e960094195901f032a034432e80d703e101160068bf71c5a093c1dc8bf90a6e006c06a81971d7e39041ca81a1180a2ff4601802918023e7c7b18081132614741298381073a)))) (q (q (ReplayFast.packedGroup 6 0x302c60180271796222c5c48812804f3014600801b058a21ac1f481ab0536009c361837102bd009e6058c05180221fc00d886b058a0fa40d5829b180600140038715171201f2003cc0b180a30046018b89000a07f400d82c517fe12ac01d8365000e01c418f402597fe12ac01d836511f9007e4ad8384800f1a541c78389180e01d419b87af083500166058c0100360b14602800d1c8200140a284c51ec6300c7cf8b890e5200f44ce899f12de009429c8fdd0726198444083fb1e96058c3db855b0cda010c6028c01000a05146018729138e009c7da8c0b180a3004002814518062e24394803d133a267c440855b0cda1edc00d866102c60e4c25780251e9625bc1fd84bd1fba3e7c7b182c5001a390475f861307d20adc5fe8e9309fe0354138833f174a002c603901f20620e9c1d68347007e2f040038005001a301460081451816300c394803d12de131429c801b004a3d2c0138ebf02c60b141f4839317fa0354603901f17120cfc01f8afd15de2f041d68e4109fe3a4c00583a7206226744cf88810ab62e9415b82e31f6a1edc7ee8f9f1ec62fe44cc86f91b7201540db860708720ac43f088bd13261cc422188bf1b52171c0c6801f02ea12747178094800f0a6c34c807f1cfa0cbc3ac856f059a226c06980070562192c4c9802880872fd46dd8139133203ec0db829b027e080415881f717fa3a4c1fc88bd05fa07d427f86f50e62301c80f90311f6a10741d6869913463de43258da902a6190c45f847f018a007a008c347058a184c15b838b00fe0ba4008403f9816300c5c48bfd023100f660081ed17fd009e6008005028a300c00d86f5004e2ff4426886b0356055a013cc0b10fe300c4e3402593520b1460284ab007626b407840059816300400d8c05001a2fe402e8025108e009c5e586d90d9a1b0c60187cb095e12841ba8371171227944f18c07007a00fc6008c0b00ba0194012802703da3d2c0068e4117fa13fc749800b007a36ec0db82b107f203ec5fa8139108e2fe436c83051cfa36a436583570c860bbc2398004807f1cbc34c837703722fd41828bcb058a039c03f82bf0e7e0fb44cb403d80ba00345fc8c0b004e2f2c012884718021b643e58c07180a300c4f189e50d860dc400d82c5049600f460580271796300c5c481b8807b00f40458c051802302c02e8065004a009c0f68f4b001a39045fe84ff1d26002c5fc8da903760ac41fc88470db2092c717839517961f2c80f8c07060a40c46018f9f1fba220c1a3891d0202190c23980af085d00f6397837703ee059c185803d03b60ad2013cc0b004a211c6028c01011613147da800d1c8201945fe84ff1d26002c441805d00360b145fc8ebf1fba07b436c86cd025a300c7cf8f4b095e12844f289e3074e090c02181f703561e7404487ad056e218403c807f1cfa0d1c16682b1132611cc0138f4b1c822ff427f8e9300160e9c16682b1132611cc6058c0313c62fe44f2888317123e7c7da806700f603041d6901f2062012436588af01d2007c05588f11136089c197803f0f9d009e5fa8dbb07160ba407d81250d9622bc0748077166a26fc3e48ba91612301c06385dd004e03b203bd0310022301c80e8b1707ca1d3400f4043804a302c6028c011806278c0068bf913ca090c720806517fa13fc749800b1d7e022c0f68f4b074e211c3618f9f0db23f747da805d0e5e02dc158899308e6010c0128c0b180a300460189e3001a2fe44f28243108e04b404586d9098a01945fe888300ba24d403b8b350f3601b43e48ba9073e129c1638b0911c2239c5e08bc509c21a943b9876b1626305c12c860f147a07fa03bc00d17f2301400d82c51816017403280251802022c0f688470db204b403d901f1806019c75f8e41016e0ac44c986cd094212bc7a58f9f1fba40c403b8bc1178a2d5401f808d1caa395c11986650ca608e460a408d98162ff444189350d8e0eb41a389e313ca090c27f8e9300160e9c42384c51f6a113c3b6891d014e13842008db9100a060c0db88e111ce037415887b91612264c7178b131b5211cc2718793003e02340744077981601945fe888318062e243e79031001a2fe4602801b058a302c02e8065004a300404581ed108e1b64096807b203e300c0338bfd11060d1c72084ff1d26002c75f8f4b074e3e7c7ee891d1b7206dc158899308e602bc217404397ea36ec09c80fb1cfa1b2c45780e90332001459a89bf00da1f245848c07203e2f045e28b130cba01dc373882b03ba20647de81e911b636a41ab40118ade026c60a4005980a30040128f9f01163ed40f68f4b01d206645fa80a11816300c4f189e51712211c36684af0d8604b436c8fdd098a017400d83470c1e24743328653018603340068bf90486300c5c482c5162e259c1f281470b86010c0c8843d12e6079c21083510216001409a8011064d033680f865d03e220ac7b180de8187300c6038b1712ce010c07a40b79cfa0b3201fcc0b17fa220c5fc893516aa1b1c5e28bc113c627941218067075a390427f8e9300163d2c1d38fb508e6038c3e187ad0e02012401f87b90c0e38bc3f08395003e254405b403f82de3d2c571803f1f9627cc0c840af98162ff44f18bf913ca090c1d68ba5085a265c58d80dd0306038a03dcbfd126a300c4f189e504862e244418b1712ce1f2c18083e50896170c5e08bc516aa) (q (ReplayFast.packedGroup 6 0x11ec1d94021801a2fe4002811f180a1a5c0038c03003630041a3868d0d0a1bd45fe83f1027a300c60280050dea2ff408f8c0b13ba0d340068bf9000e1a5c00d8b8900122fdc162817101b62874513857905ea0d440e181d50212117c1f781ef090a121c03a86fb02c1006e6058c07162e1f2c4b3899f133a05c411e4017849e0ce422682b117fa13fc7498643130e2542004cc05000e001434b811f001a2fe4601800917fa006a004cc03002e001c60280050d2e047c0068bf918020d1c3358008803f00d402c84870209006e6058171022900263f98c0b0012148c10e834e802f001c6058c070dc2300a004c1710379001e6028bff1802001460584ab1806002408f8007171220fa009c47508a201ac034810c8013211c3d3400797fe30146008365001200ec16284ab001a2fe400987f31016001c2e280b504e9001e0068bf90026201c75f880910161fcc5fe8c0100120b146028bff0956300c01d86f7000a302c5c4802b1e9a1a34342811f1c82301c35981890cd6091444082bd12be0b7c0648db901f602044c98473098a08ac0038a1d0629001e7da8f9f02fe1b3c0e48c0b0fe6202c0648245203a201c75f8bff06ca3d34818868d0d0a1a5c08f800700360cdc0e88843052a3f747b18039054e19744c788af002d006e0108bfe8027006c60080090026006c002811f180a2ff45ff8c01001200ec16284ab180e0624335824500e2008a009c2c5180a2ffc255803b000a2ff4009824100e22ffc01d84ab06ca1a542e28bfd058a1a343428025003e05a432a897f03b1008e262834717fe0d943468685023e008c17b8020804707145fe8097040a01640ae81d680430e2400fcbfd063e05dc048829f0239006e5fe8c03138e006c3358c05180213141a38bff001200ec25583650d2a0f1c2e280051816300c5c482c50dee05e43468685138a23b41228a1d010a06bc39682bd07460b4c0898481013a009200dcbfd17fe3014600836500120b140028c0b18062e24255868d0d0a1a5c08f800d17f2301c124815b00962c6403a895f048a220433585f10fd226241c781ef039a0f1415e82d30af60d1c187856102fa0a6a00bc1e501be20aa009cbff0b8a301402f803b058a12ac02b8377017209d2004c00917fe300c6008c05000a302c08f8b89061e0462007cc0b171210ac2ad4009801230041a38bff0a0230147da800d1c8238b41278bf917ee14dc19c87f318060014605802b1e9a40c434b811f17fa02043358013075a00dc7cf8fdd061e211c4e38ebf132611cc00b8bfd0cd60d1c0078136802f36e4245821901d206647b1821f0656052480f895510562c647de83e1049a198c47c81a3103206c412e40138cd630041a38bff180a0d940068bf917ee1fcc0028c0b18062e242558697023e301c124815b0eae2c643d8807512be0c3c2a087e90f4a22040f780ef0536216c0be85f30ac100265ff8c05180630040048005023e00545fe866b06ca12ac00982df014a1094007829b0fd5004e7a68c05000a302c5ff802b001a3904716824f17f22fdc29b83391806047c00a808113ba271c75f899308e61a5c3f98bfd1802002401b8f9f017e19ac26283470a020d9427e84ab1b72086407481e31fba126422483fb1ec60cac4aa841f10560f8410d901f00962c642a080dd049a05f41ad81d3006201ca007cbfd05be13145ff83650956003c0278471054a04c41e18319025d0026002811f180a00545fe866b17fe0d9460589dd001a2fe45fb87f30d2e301c00482db16322fd40208099048a150418c80fe801330140028c0b001a2fe400489dd17ee1fcc5c48697023e301c022824905b6012c3ab8b190f6205ec4b2895f11022cc407780eb10b616dc3e8832d0e661ce448d83bd044a1732008c4eb0435001e5ff81fd063e0e3c1c48075066e1b02002cc01180a00345fc8c0b000a13140038bfd11060044265892b0d7202b41a3866d014e113c4238c03138d004600f8bf51816009c0028c030e2a001c5fe88831802006c1628c05001a2fe400b88470c9e1b3425f8371095e008400981ab09de0044430866e804330146008c0b002e211c36684af1806278c0068bf913ca090c32783471d7e001c720801f1b7606dc158899317ea03ec20381ed1e9611cc2628f9f1fba006c4cc813917fa1bd47da8027000a1c543de88e311063a4c390802303fa0b14054872f0cda199432980a10d72180430d8e7d05c6048c365841101260a040948055073222bc47c80210ae23d8c2de859f01d21b3c3738da90656071c432882b12aa38bc2f283e11f7a08a459a88192062014200bcc01180a006c6058027000a300c38a871b068e13140f6801f17ea26640038bfd0dea2e2444182c5001a2fe419f82d90152005c0d5879d09de059c03f82b710c2026c2af832f015a15d405382ab007a114200fcc0b004e00146018715000e2ff437a8883180a3004262801b058a00345fc8103126a1ae405683470e3619b4053873d1082113c228884707f60ddc30982b703da007c0fb84ef02ce01fc04d80dd0abe0cbc065803c803f2e24070829b005207bc00f403d83fa2fe401980bb0a4e0dec154805b10ca027c11d833080530fec262829b0e5e00b44c588b8804f30040f68bfe800f30146008c0b1806009c3358005000e1c541a3801b030200a44e384c5108e193c2a1844e8053) (ReplayFast.packedGroup 6 0x139c0308354801f2fdc2e28377131214841e8400b97fe0c3c6004001980a00146058003001a2fe434b811f0002211c06d8c0302e2002c03682f51551002e602800107f60fdc6008007001600046008c05000e00dc0028c0b17fe00ac7b185010c963d340018847023e067460189c5048a013475f8f9f07f60fdc7da80db17422ea47ee848d091200345fc8b350d1a1a1434b87f303d621f42838b1d0236407c05a8009058a207c1bb803b057a0b8c19485dd00aa060c49087e280172fdc162837701c9002660085011ec6302c7208e2d049e0ee40408993117e11fc0cc865d00120a1415388ae80130cac4aa8fbd01063f2412a84370389001e602800518162ffc0158f63180214043258f4d0006211c08f819d18062714122804d1d7e3e7c1fd83f71f6a036c5d48fdd091a12240068bf9166a1a3434286971c82301c80e804b17ee38bc1628377057a0b7c1698db901f6122c0408993117e05540cc81490cba20ac0d48347038a240c40c8fbd12aa0cac1538360800330140028c0b000600345fc8b350d1a1a1434b811f000e0fcc0a783050a4a2fdc405880910060b1460084c518062e2400d8171002a1eb44cb88bd048a0cd400082f512b60ad415e866d04ee1d4422780a304d224840e9802f012208d42358314800f30145ff84ab0f4e3002001cc05000a302c34b811f001a2fe40038c01068e13140048bf7058a300c00d80030be2003c2768171132e002c00a89e3133a00cc44182b50a422ff433880b0801f00345fc8c05000a001c60180030be2302c0078bfd11060052007c013001a2fe4002811f180a1a5c0038c03003600245fb8c01030200446028c01002600245fb800d17f2001408f8697000e300c00d866b000617c42628347002e301400185f1001a001408f8697000e300c0074017889e028c4008171132e148c000880b005a02c2009c0030be200345fc8005180a001c6018c0b00262ff4441801598161a5c08f8171132e278c4e24013800617c40068bf9000a047c6028697000e300c00d8c0b171200245fb82c5180213141a3868d0d0a19ac0c0847b002a121442383f707f60a6c1bb802f0dee1a8c2bc846b0026047c005401380261c3c211832f04c209a415e89c6802b00345fc8005023e301434b80071806006c3358c01068e11ec00480030be213146058015180a0014001800d023e1a5c0038c030be2003a00ac06f08ae075c05d89e513c6265a007cbf90017302c0b889970016289c17a400b9816148c06d88090221000e6028c01098a0d1c0058003004e051402c4003980a00146008347001a2fe408f8697000e300c00d800b0c6200840018c05180213141a38c03000a047c342868d001a2fe434b8007003615a409e800b00122fdc162801e800700245fb8035001a2fe4002811f180a1a5c0038c0300360b1460084c50d1a1a14011800d1c820024717824f003a0ce422682b1040230140028c0b17fa220c6018c010cda003c7a583f9023e2fe47ee8477203e00547da801900061a5c003801b1f3e005c49a84730d721d34367865d043620ac373847f1ec622fa011cbf5008e04cc095812708820a7c3518063082e08c2010c00d17f2001408f8c050d2e001c601801b18020d1c318800b00122fdc34686850cd606041f8855f0042301400286850d1a00345fc811f0d2e001c601801b027a15b4600800917ee00d46058b89058a2774082810b090a1284165835104620b842bc830d04be052a010c011027a19ac16284c5068e113c051825f04d2200424c84a102ca0b2a008c48d07ee0fec0ac829a801700345fc8005023e301434b80071806006c7cf8c0b171200247178bf7180213141a38e41004232440b88027028a267c66a899d117a3d8c1df8fdd132e090c440834d16622ce440987cf108e114c38c844f00de1584187822f017a029c0c18f4b03ae18642ce8177203e00445fe893500160f7c455857c804330140108007000a302c4ce899f1102300c01188471389008e6028007000a302c0068bf9023e1a5c601801b171230042628347004a30140028c0b000e00844ce899f110200345fc811f0d2e300c00d8b89180213141a38023102500965fe80150049009e60280051806047c0068bf90d2e001c00d84ef192213b46058b8900122fdc1628c01098a0d1c15a8029090a211c1fd829b0232271c4e280db06ee00bc5fe82450cda1bdc01382bd0ac215e4134840304e900a60038c05000a1a5c08f800d17f210b458d8b1318161f2c80f800917ee300c00d82b519223e7c5c48e2f180213141a38e41005200345fc8005023e301434b80071806006c2778c9109da00245fb82c5180213141a38c0b0cd615840c1802702be113c0f781af0ce20984134816b057a222c459878c80532ff444180150f9e10bc227806f0ac22e947ee830f014e060c7a58f63001600465fa899902a1002e5fe80151f6a13fc749800b1816220c00d824f126a061c1ef84010a1a238419c801709c6113445f82b108fe0fe4373864b0021009e6058b8913ba204c06d8a1d144e15e417a835100a62202010c021004d004641586cf0021009e0068bf9000a047c6028697000e300c00d8c0b171200245fb82c5180213141a382b5004a1214423848d07ee0fec08c80db17fa19b423d8161096a00bc00986f702f100960118bfd11061f3c04740238cd6))) (q (ReplayFast.packedGroup 2 0xc0058847023e067460189c5048a013475f8b891f3e0fec5ff802b180214047b1864b000e00dc7da80db17422ea43368fdd000202cc246848909563d340068bf9166a1a3434286970fe607ac43e8507163a046c80f80b500120b14411882100760ddc4c482bd0dee1a5428d851305a605e41e383c50e3e) (q (ReplayFast.packedGroup 1 0xc0028c0b0d2e047c00085251006202459a8c0302e200543d6806d066a0bd45544001800230140028bff00161234059800707f6003c60280051816) (ReplayFast.packedGroup 0 0xbfb17e6001408f8c0b000600045fe8087180500060068bf9180a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80404004000000000001000000000040080009000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80404004000000000001000000000040080009000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80404004000000000001000000000040080009000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 84, 87, 103, 114, 156, 206, 218, 226, 235] 0x80404004000000000001000000000040080009000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
