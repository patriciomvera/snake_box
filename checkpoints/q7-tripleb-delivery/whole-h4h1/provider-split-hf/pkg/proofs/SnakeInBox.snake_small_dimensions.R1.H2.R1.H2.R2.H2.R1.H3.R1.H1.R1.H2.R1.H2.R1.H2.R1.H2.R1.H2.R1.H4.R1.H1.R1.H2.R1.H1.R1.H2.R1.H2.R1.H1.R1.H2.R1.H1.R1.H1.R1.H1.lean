import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbbd702de)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023e47a8b9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12c828)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd9dac248)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda19426845)) (.fork (leaf 0x1ba2844e81d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1338b6)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61d439833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcad8e240)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1005f93f0)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1458da))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x17e2ec578ab)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1368bc)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc357f2fc)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4e01c)) (.fork (leaf 0x1a626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfb5ef25c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c4768d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145683504))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xdf5b736c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd259d338)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xee15c1b817)) (.fork (leaf 0x1722844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106605262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11de34270)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbfd782ee)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12d8aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e43a869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c4b88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea19422825) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239464869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x114197) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3545a875)) (.fork (leaf 0x15224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc8250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x1d239c728e3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1378be)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c434851) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758723e)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x6d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d875) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12789e)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c4e89b)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x113e2043e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x108175) (leaf 0x141852))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10960b414)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xeedd63aa)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6d66234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x121e3c272)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea39471865)) (.fork (leaf 0xe21b42682d) (leaf 0x13b846))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbdd742e6)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf4de2258)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdbdb024a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1025fd260)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe65c5388)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678cb)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x117e2826c)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c43786d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f80e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x5b036)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfc5f13e0)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe05b9370)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3545a895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x111e1c436)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd45a1246)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xed5d3254)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb4d62234)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11fe38270)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e434839) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12681c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1cc32863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10fe18268)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1181e9)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd0d9a244)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xde13c1780f)) (.fork (leaf 0x1722644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe95cb252)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11be3026e)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120810)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44a815) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f725e)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da394568a5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x114e22442)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21dc39837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd7da8248)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x17626c4581b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10a60d418)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1141f7)) (.fork (leaf 0x19e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf0dda256)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13a844)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x126645274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbcd722e2)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf3de0258)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee1cc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12589a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10ce12266)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd613425843) (leaf 0xcbd9031e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x12620c09803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1308b0)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c678c7)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11762726c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4581300)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5702e)) (.fork (leaf 0x16a2644a893) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfbdf025c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104151) (leaf 0xdfdb836e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11161b434)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf21d432855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x123816)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x107607262)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a8a4)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x11a804)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ee36270)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da39452865)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc0d7a2f2)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1a228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf7de825a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021e43a839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdd5b324a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213425845) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x13225c4a889) (leaf 0x150870))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1111f5)) (.fork (leaf 0x15226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x129822)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac738e3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee39c63867)) (.fork (leaf 0xf61dc3a873) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc7d8830e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfedf625e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f43d83d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17e2ec4f89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x114621440)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39867) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x124818)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x109e0c416)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1101f7)) (.fork (leaf 0x11218d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12b8a6)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3a4728c5)) (.fork (leaf 0xda1942682d) (leaf 0x128649276))) (.fork (.fork (leaf 0x107145) (leaf 0x11d88a)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a224447889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf5de4258)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c4d897) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e23a472869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcdd94242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3cc6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x118e2a26c)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d239c53867)) (.fork (leaf 0x1021c437851) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc658523e)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfcdf23e2)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10317b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe0dba372)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11361f26a)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d632c5586b)) (.fork (leaf 0x102175) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd55a3246)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d5254)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb5d64234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1398c2)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x114a27)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdedb624c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x2023c440871)) (.fork (leaf 0x1be27c4d88f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd1d9c244)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xba1540e815)) (.fork (leaf 0x1422644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105e04262)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13623445883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x138840)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf825e)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x115623444)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd8daa248)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e895) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10ae0e41a)) (leaf 0x10d1d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf1ddc256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb9d6c236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023e4748b9)) (.fork (leaf 0x19e27c4780f) (leaf 0x14a864))) (.fork (.fork (leaf 0x109159) (leaf 0x12c8a8)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xee1cc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12581a)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10c611266)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcb58f240)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x11620c05803)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x130830)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1288a0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3946a8c5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x116e2626c)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 19 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc3d802fe)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x4f01e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfb5ef3dc)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c4768b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x102151) (leaf 0xdfdb824c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd2d9e33a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106e06262)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19626c45883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a824)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb355f2bc)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e635270)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da39462865)) (.fork (leaf 0x1da1b42682d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf75e725a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb2362)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0b40e80d)) (.fork (leaf 0x115197) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x19224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac728e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11a62d26e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de39c53867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758730c)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x72064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfe5f525e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x1141b9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2ec4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11462126a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10a175) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1762744d81b) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f18d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b826)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12263d272)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x103145) (leaf 0x11d80a)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14224447889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xf55e3258)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xa213c2684b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10d613424)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcd593242)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd3f8)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11862926c)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c437869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11f88e)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5d03a)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfcdf225c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe0dba24c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13583a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c5586b)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeddd4254)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb5563234)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x139842)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x85)) (.fork (leaf 0x12e25449883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf95eb25a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e42c839) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12689c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xee1cc33863)) (.fork (leaf 0x1be27c4d897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3b4758ab)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd159b244)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x420740c815)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x11e23445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xb155b2b4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11c63126e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61d439833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120890)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xff5f73ec)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd85a9248)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744d895) (leaf 0x154878))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10ae0e264)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf15db256)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13a8c4)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 7 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbd5732e4)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10ea1b)) (.fork (leaf 0x11318f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf45e1258)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1181ed)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdb5af24a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10ce12422)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121812)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x101dfc260)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe65c5250)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c678c7)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11762744c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x108a0f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4d82302)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5a034)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfbdf03de)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61cc3585b) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b924c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123896)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1422741081d)) (.fork (leaf 0x13e2744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10760740c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a2444688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xb4561234)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11f637270)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc157b2f4)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf85e925a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e434859) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdd5b3364)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd219c32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1161e9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122894)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11b62f26e)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc8589310)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744a815) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfedf63ea)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2d4568a5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114e2226a)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124898)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea19431825) (leaf 0x10a60d264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x112a23)) (.fork (leaf 0x11718d) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf05d9256)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12363f272)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1da1b43284d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x109145) (leaf 0xbf57723a)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f4768bd)) (.fork (leaf 0x14224446889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12d82a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x106a0b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4d88f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xce595242)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x15222414809)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x102dfe3fa)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3945a875)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe75c738c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1ee3cc6b8d3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13783e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c436851) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc6d8623e)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12f82e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12781e)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee35c5b897)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x113e2026a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x103175) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee5d53a8)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xb6565234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12163b272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x87)) (.fork (leaf 0x1a625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfadee25c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdf5b724c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023e440879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd1d9c336)) (leaf 0x3603c0600b115c2b054030))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a2540e815)) (.fork (leaf 0x1722644a889) (leaf 0x151872))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04406)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19623445883) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeadce252)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1388c0)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61d439863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xffdf83ee)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13683c)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd95ab248)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1422744681d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x133836)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e27c4788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf25dd256)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xba56d236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x125643274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7c4c183a0898b2e540e18b9682ff045420c817e878f0f1c4c483c88987114449a4241848208ec15a44bf924a045420c8172897b04541e044b9926a230445744b7924a17e432844b585c60b7c181417782ee2492259c753138e1d5a258c8c1118a0aca24ec7ff10020c0224dc737111e1d3a24cc35b08ad125e2c48920892b1214226449392620c52248c58b1241123e4948489011e06c2243c489089911d6385883f103511ce3b68771060111c6496846f056a07dc130446f924211b603b80ce88d724c4123831488c7248403e80ce88870a1c1468302887f0c241578072887336746d6438187022fda218c38117e910be1c08bf2885b0e045f8442b87022fba197c32f161910a61978b0a884f0cbc5844413865e2c1a208c32f16090cce1998afe881f0ccc57e440d86662bea205c33315f110261998af6866f0cdc5704407866e2b7a202c33715b9100e19b8ada88030cdc56c43ff80162b421f6c34f14fd0fae1a78a7c87d30d3c53d43af869e29e21d5c33914b90cfe19f8a4c87530cfc5254343868628fa1a9c34314790cd65178353066a28821cec35314390e3e48d85e4871b247c2a74385923613ba040c9190101012e48e804a8707170c2e2894087032fac0008bec82e705cc492436180ee01ca1a8c803100a0c021a5c92d04c2014c134433d94aa295c19dc537124d02460488928866f2b5418f8ad686672bcc57a8119823224a2198cae312d62b92197cb0106462c0a196c573125506b65618ac11532259c54d400b80162abc55f400b86c206b41a78a81069a29cc1a58a63067e294c198832f06660cdc19d832d001636ac6d489e28017002c4f8432d865a27fa19dc33b14110cde19b8a1686670ccc513432f865e28da198c33d148906b61a7834d06720cfc1a18a95152e2a1453f8a6f14e2299c52f8a4d147e0d4419a8331143e288450d8a0f035a28321a8ca2f06a228aa1b0c34f069a0ce45558aad15322a6c1aa8a9114fe29c452e8a5512be295a1aaca9b15322a0c4b28a8486a70d4c505830714190d4e1988a0e86a31664491434f94ea0c8453b434d86720d2c5304339869a0d3c19c8335066228c45198a2b143e288450d8a0f035628321a7c34314810d3619f8a4e86970d2c1a1833d14850d2e19f8a50868728e40018a3a867f291c1848a48867b0cbc19c8a34865f0ccc1978a2486670cdc1998a14866f0cec19b8a0686770cec19e8da91b4e278219ec00b13dd0cee19689fc86730cbc19a8a22865f0ccc1978a1286670cdc1998a04866f0cdc19c8da71b4a277a19cc00b13d90cde19689fa866b0cbc1988a10865f0ccc1978a0286670ccc19a8da51b46277219ac00b13d50cce19689f886630cbc5008331066636846cf89d88667002c4f34331865a27d2197c32f0662368c6d089da8663002c4f4432f93ee0cb648e89f2801724644f240098012268c005432b8012268400543298012267c0054327801226740054325801226540054007801225f40054005800a25440034323800a253c0034321800a25340034003800a252c003400180022524001431f8002251c00143098002251400143078002250c0014305923e246c49e4303923a246449d43019236247c49c42b59232247449b42b1922a002a156c90d00150aa6485800a854b240c005429b9202002a13bc8ff001509d6450800a84df227c00542658e5e001a12dc727000d095e3928006849b1c8400342378dfa000a11ac6fb000508ce37c800284631bd4001422f8de2002a116c619000d08ae30b80068453185400342278c1e001a112c60d000d083e2e88002841b173c001420b8b9a000a104c561000d081e2af800683df157400341ed8ab2001a0f5c557000d079e2aa800683cb147400141e38a2e001a0f0c515000d07462898006839f143400341c58a16001a0d7c4e1000506b626e80028357136c00141a9800e136400241a5800e135c00241a3800e135400241a1800e134c002419d800e1344002419b800e133c002417180061334000416f8006132c000416b8006132400041698006131c000416380061314000415d8006130c000415b897a00220acc4b90011055625a80088293126c0044145893200220a0c4970011049e24a8008824b1244004412388620022090c42d0011047e1aa8008823b0d44004411b869a002208bc2370009041611a8004820708cc002410184620012079c22f000903c6116800481df08ac00240ed84520012075c22700090366112800481af07bc00040c983da0002060c1eb000102c60f28008814b078c00440a3824e0012050c1250009027e0918004813b0484002409b823e001204cc11d0009025e08d8004812b03cc000409381e20002043c0a500090216051800480ff02840024079813e0012038c09d000901be04d800480db0264002406b812e0012034c0950009019e049800480c701c4000406180da000202fc06b00010176034800080b7019c000405980c6001202bc0610009015602f800480a70174002405180ae0012017c055000900b60298004805701440024029805e0002013c02d000100960158000804700a40004021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0x4a619183d50216060407e81288acb14cc19086a90f821592228c4511269079e0f38922814f0c8405346538ca62492345c44d1269115622a89348ce319c4493466f8cde249a344c675124d1a1e00087028d0b206c499432986522412341c0050e6112ee19584ba81a7034c490431b863624c2340c319126119fe18b89308b0b1614490467d8d7e24aa33dc6bd125519e619085648c07046448f86028cef00040f8438d81220e321cdc39b126519b618f80f486af0c941ab461b8646186a335c30900e5033606689208cd3033c490466581a2248206ac0d512410986130892c80630c1c018417982f22492331c25f125908e600282388cc30e8c4994399873224ca1cfc39f126510ce1918128864f0c9c219417582ea2492032c00300c9180608c891f0c0107a618f85d2836b06d449441b7836e24a20d9c1b31251001e00381e8837306e4494426984d224b2133c2671259098e131892c8cbf2074499465b903e24ca32bc8211265195619589108ca322cc49a464b8d8224aa324c66d124d191e40b89328c7322c449a45af915e24d2227c44f126916ae2d589228a470c2429145ad8b5e248a2d2c5a5124516a62d689228b4f169c49144c18d8624aa202c5a912450fa635d892a87bf002426043d987b20f7c49f4343880a0fa45658acd035a18e41f48acb035a2b045618acd0b762ac455a8a9f06862a0c1968a848c7324845578ab5153e0d0c5418a85015b02b449843e9955e0fa2289ccab0a2632b2318c92b0d7a270435f4627891604541a6462192421b3429a84968c332494084818102f9185e5a186571689185625a82bc8c270d9415a417f80b201440bf46118f761f044a0460f80ae0c0a2ecc5d914590fa61f48ab889a7134c6b8460d89a635ba19ec33d14b116862d08a688c1724b401e805904c51816123824b112a21ba13ac88b10ee09d43aa428f98b60a3c62e45ff99561ec465640f1925a098407882628bfb19740ca83050bf7001418145f797a20d545e745f5974a2e245c04435886a0b422f9c931063517c637286ba8bdf04541e445ed925a09a22f2c929091602340d845038a06248a2eec8810ae5163625a82ba82f705ec492457b917622e44a0454d92662314101839a89cb225429c886e892b125449a43ff926607fc1e9839e87d724cc101846107350eae24581b086ab24ac3748922869f18d431b8300869b10842a64339860e139219bc6310c560c02199c9270cea26ec33843318bb619b2197c2e105ba24fa005c3310bba0cbc199833f15e20cdc1f583ab00160ce41a6834f15a22b4c1aa83ff150a2a0c5618ac114aa295c05a857b12410ffe52e8a7107fe2a145618a670b1a248a1ffca7f14da29f45498aa7155e2aea1d5c3ab151a0ffc0d68aa287d70ffc0d683eb154e2af40058ad28bbb172458d4331965a2cac2ee83311639177619f8aed081e10a4203c5c916310cfe20385dd07d22af419f83eb1551177656783e9155e2ae21f4c33f154a2a8c1aa8343866a2a2219fc33507562a3a19ac3e90bba179419f83430bb20cd22f2c33d14b517762d08a6a8bb3248c51485031455175e5ee800717bd175660b8005183117464968c25184e092c49845cf9246337c3ec8ce089a7134c6b685491ad5134e49984d28b9b36341958d8e87db36540048d9687d70eac54983ed0b420d3453743ab87d6173419e83aa8b9b1684536433d94aa295c19e807d12411726587892b0c722c422e2cc0b044630220d8c1b11251170e2f0866c8b63042c0c0817a8b4329940488a668b3b31546348c6b18b631746278993188d166e0fb82ba8b330c1419083028b17036c181457f8002090c2bf45898e9e1d6427d8581060a1d7c4a045838eb21d4c12b84fb060916063ae85688aff07e40f8457390ea2724438456d8ce6249a2b4c7630609158e499826504b6206a2b0c7750a56148a14ec29d1259157e39b84d68abb34941ee8d2683c72494329822503c60c122adc933103a270c40f4225924a147411286528ab30a7c14a83028aaf023418142ad92421b5c15684ca8aab24d445689cd116506ee0dd892888a7114c49a4551926a23943fc88ac8a9f0b4407682d48a9b08841e0454b8fe21fcc1804549919e249a2a3c5b50609150e4968269069624cc1d1839b020a027418145418d9a1b44490803f01a114f608981b08a731ccc39a83008a6f0f4c1ea830283d7248c2d481eb0b4914c622182628a4f206449945219a4a210c693451f8f7e1f1418243a181fa0e8228ec6511249146e49983d501fa0e7a28cc21907a60f2e1e5896f0789145e5ca81cd172d145636986bc8a271ee43da83048a2325b40bc450f8ad61afa286c845108e2502285c4cf115914263fe87fb0601141e5a48b5c8a0b16dc2dc84e289c30d6c27041ef924a05f44b7817683cf079c0f785aa89fb35541938d5689ef32ac1728cac86270c4c49844f198fa324a277cceb064a33b2275cd7709d513b638a830489a313446c044eb89a235fa274c83d10762502271c8df11ae2502270c46108a9137e46f86e7122d1376312887489b7159c29144d988c2114226bc3151261135615b898305710f5e69283d71a4d134e6b584691ad913466bd83291af9133e3bc84ce8997132c49044cf8eee0c020bec17d1249133610482290609132e2c289b10b05132646c88e11281131e38c874e8743) (ReplayFast.packedGroup 6 0x1fc03880d48f7b222c43d887686fb0df41c984548f7724b401f82608f7306d44b681b68f6b02a405587308f6306042cc461d8d96187436247af84020b7c15d470f81e203a6396814e81cf03a4073893e8e0f04cc15a462381221692126c7070e1e1a1a0f1c74f0ea609340f1461f8c46187c18047ad86be0d7415a4375900e0dd449a47ab825619b23d4c62f112a21ba3d3c1150916189c3ab87530446108c1e047a5811a06d20c7c1ed041216aa0c5c18b031e12d23cec83f10820c123cdc33b12411e661aa867c8f2f24cc101839b0cc202742c64795925206e44b081ba8a23249428881768c270d8c309479383ba077c49f47918e921cb403d84d48f1f07dc33b478d806a02ac09680308f17087c33b44e189c224d23c1c0fd02a51e0604a80930d151df636886cd124202a4237477b926a122434587638332065c15a475f925a00dc395475d83f619da3adc35507d11d3636e86c70cf91d260c0818509691d1e09883e88e77075c33e473983f20ad407c8369032e1cde087866c8e630dcc1b882b48e5f052c4b9814c8e5b06040c283028e5724b410182608a93118422b44698a9211a44994729807a06140a845dd8c4a1772129c5750a450946128825305691c9e3fa87f706011c963fa87238e321a1a377ccb909ed1906495861d0d96192a31dc6410c76192a36dcd071a351b066838d16885b33ec66b842c8d7f32c466146bd990e328235dcc8719351ade6308c748d6b30dc62545d7986e31422e8c5d70ba11ac65cd8bae8d4b2e6c5da45c98b922e1234fcb6f17091a765b78b8a8af315e45ae440188022cea34dcb21167517de2008b348bab2c8459a45c588561b0464e442b88561afc644442b88161af463b440b875217dc63143a98752175462643a98b8a0ea4205842b180117162e28c3887531a6c1d486b7178d1a6e31686b1176118b630486a5173918262e4869f170d17262e4869d16e117262bc869b16bd15e620885c9169510462008411166d102631685790be2248a1b0c30906c1100620484011645166614f87610ed60a542cc45fd8cb2064c2fe4607925618b437285770d75174e31487ed063e17e42ed85d289b71de429483090a8a136a2f5c6ef0d69154e3ed85528bd322742f545e3913a18222e6c8f711a913f647b85e8895f242447a44ab9212181a027c4af009d0a8e25582a283b712ac0ed40838956020a19ac3350db50d4e19a8ab506a6178c5644409866a10242e68ab689a713f426945d98bb2134a367c4fd0d9d1c862ec86ce8e2f348c69947119a4234ca386cd231a611c166908d308e07340468947019a02344237fcccf08611bf66548cbe8df7329c65f46f9995232f237bcca719791bd663e8c948de7315c63646f198b231b2376cc5918dd1bae2138c4287032eec1c046e9977a0e02371cb9317511b865b38b7c8017002c5ab46df80162d5236dcab508110cd636d833515151b6e5438aa087db36141f644299b060fb2207cd851b11101e6c18d88867f0cfc59f439d867e2cf2005c33f00162d021a1c39d16490cfe36d84070852103c1a1833f15dd1b6e1ce8b288da70e7459343ed9b0e0fb2268cd7909a1134e6b484d28d9f359c269460d9aca1832361cd630c1913f669f84fc8bb334f427e45cf9a7217622d0cd370b4110c666e8430885f336c21744ef99b213bc2e78ce489df13bc67846c1990a1afe63986bd98be17de62485d58b8a30d2213cc07084d104e6028412881b300c20645d197fe102a2e2c42b0ba217545fe85c5181917562ea8c1a8ba317446144381979a0e02201cbcb08050ebe5e483ae8baf2f141d4442b8d6e10ac2eb8bc30bee2f4a2ebc5d717c11ade5d686b197321a965c1869f96da1a765ad869b968e1726599841188022c7a204cac706a510062f185c9082210245738ac5080117262e48b128bc72acc2e6ca8715390cf650d833c8873286419e43ed88720fb42e68d9287db0fb46cd44398872178c2e68d908bc70fb46cc44fd89fa354c6a08d4889fb13f46ae45d98bb235446a08d468bb313f46ad45a18b42353c6a08d448b4313f46ac44318862173c674443189de33d2217c42f0b9e339a217c4ef19e510b621685cf19c510b62778cee884f109c21685c5182910b62ea8c22884f174461844138826109c2e28c12884f175461044138ba230ba206c40d0826171460844138baa307a206c5d11859102e205840d0b8a303a206c5d51839102e2e88c2a87030e0420585f717b5102e2eb8be8880710c420185f717b1100e2eb8be6875f10bc1d785f717ad0ebe2eb8be4875310b41d485f717a90ea62eb8be2873b0e74213834315d610321cec5c9162d0d4e1a984130816100c57443538b922c5219ec3af0b420cf41d48353073a176212fc5e3124d03463ec8922819f24b4490803f01a2033c12f895b0ab1143e1aa850e889b24d4241844c86570cac488469992620c5a1d1c8bf1266231410183a281eb0c7c1af80f901e9153645f854c8ac30c242b045678612159c2b044d989b224d2039c309011e01ca1d0c93307aa0e820f8c00103f20d740f84697861201dc03946958fa6248a26fc30909b5002600484de8d2724d445f87f5115d1a4632c819315862b042e085bb0bfa037c490468f85aa262416b468d80f2019c169467580d2021416945879242161c4d384908ce7249c33a89a90ce5))) (q (ReplayFast.packedGroup 6 0x6407289210b76248a456c9331a06342468f87170e42134445684eb0d8623442e742818502311a14ecc5b053a31724bfc54b0e121a1a461cc5d18b60a64496425d98b6097449646bf98b6264c62e442d8d7e10b236dcd0b1a3e213438b8d030e421b6c2688d2f0b9e230a4bec6350ffa21ba24dc71f093523d647a892092f711cc3e6424b849624b24b8c7d101ba038c29b496d82060c0a4b5cb89173d16c602881ee8a2f16c449244c58a2e131449f4969878203bc1e4423b83ee08ec442496787c624fa4b2cb9511f62e5a029c05300ae0332422c8c11089182e078860b0605258e65c895f9a5a25766658d1d085e1b464868d0c82671b2c36881331299256e20c83c092af10641e4494f84020aea323c93304be191a102c205125903ee07c80fb0d09211615d8203108a24ca3cdc94f1265161636685350b0901f603e879a92ab214c001830292a3230445a494f8d0a26e432b494d807e05324a5c8c10c91252604e83c48e3b1c743434947917e22d24a2c937040d00ee490803b01a924be3f4892e928718c433e835502f924ee49380fb01f224ea49ec9210da200e4332493b8c9222fc499493981fe054249bc6cb0da2053a1d2c0fd07aa0e9207fc0ff04be24ca235c931094e11aa497c8e5099e22d248fcc4718ce30cc35a406f8cd201bc332419596862d140c981950605151e2d98546923b22fc25882031265246e496820304c102660a68099029d246649681fd04d1245e10f878e922b045c181461d8dca187234bc08f0d2d22be68a87050e42134468e8d2d0b9e1b0c27588ac90fb2abc0d6486586460c1218bc9310632264418b47d5840a24b221cc7d5087221923eac9330872347c38b88d10fa913062b584c08fb310e466988af18d631ec632887c86871f645988925163a208c1a18b3916991f7e21c8cd3115e1f7a403c439100d1bfe21c87d48bb310e42ec46d399a61bfa216c8af19a610b22d0c4390b4113be66984ee8c5b1f6436945d18fca1742206c7e508190cf63ec833d0c5a2ed2209c7e508251bae3f286ea873b1f641ce49138fb20d0a200c33d0fb2100219fc7d9067d10ae19e87e50fb210ac64d43a98fb21f9419e83a88b931f6419e85c88c131f6419e86088b8b0cf43f287d90b89102e19e87d90fca102c63a45f7867a1f642fb4911867a1f643168bae8af31f6419e857888231f6419e8410835b1f6419e81ac8dc3002c370472188721c82269c43909a51b3e21c86ce8b9f10e42e74703915e1c0a380c8af0e0110be669842e8863334c6688430921f22bc67e490d915e33fa485c56f0ae20c02484c56f0ae20d42483c1130cd923de36688f6920b24ac30386e50c5e0c042ba83e89207080c15945f18be224aa480c115037123fe2fa8b6916e523f643d887f128123ee35586a7060923de372862f0d8923d606a895301a523c63b98775060123be47180f3060523b625a84d491d7316c2cc8c5c91d321ac33d48e78a0222643a748e385d20bc449f48dd8486092415a431792620c5a46dc317126116ee56185bb15810d4e64184f706a52356494848b022a06ca468cd2d1a5e148468a8d18919f34944298d2685170a24145893e919304540bd431992620c62426c4391a3e213438b86cf0b9e231626888c38d8613ac45648b3869e21ba458c931048e0c5236fc34505a1002e3ec86df0016208c597400b873a002a457ccf706ea33e23eccae30fb22b8c07f8ae48fb324cc12f8ae4887335343ec888a867b24b421c804306791f963f2892c915b362c1f648a58c2e2c72429c85310a20c12211c423083221ca3c1c1810f05228e41287af06052286211841910ed07162d581c50b490cee19d85350571227e2db85b91281227619d853509a9078e49288950a020cdc0f1403380660114018488d88320ff2445c895124922264438925022a1d5c3ac8503084605ca443c8950a021d3a114c649045219c2442c21d0ced022e01b803080eb022c03a45bf8b7e16f44a04883868a17ca050c3c107920864050830290fb31e43efcc9119461f7a104c48508ad0226044807483db07b410485a685830b0415f83ca90cb347c38b87d5109b0f5c696484b853e198a424c46709750d4e6458c9f19690cd6493866f136e19c20d6c335035a0d4a423c38b0791211645f8926908301ec39648339876313a413cd2510a6349a412c07b05c61352411cb4303122d1217accab05ea32b2410c3030e5a00e40a7481f9a12346240ec4070851206e5a1865d1689206624684830c71147e655851f1959205e10f83c09027108c492447b88f60f441e248118ea627143aa480f968619645a248079a2a0f5c3828d1d1a5a1f523e8c3d10fa120065ca86a7172d1ffe06884b309f6248a3efc6fd0dde1bfc6658701085e1f7a3fbc07d0a6a19a2072cac31582037c07283028feb087c1e5422b845615b23f6cca3197101d603a866a8fcb2fe41028bfa8fc701243c647e180f614da3efc70519fe1f5468687dd9a3a34b23edc71f111e1d6217ec2fd06051f666a584231a991f5639085cf09a21b0c20384eb08511f461e7893e8f9b14b429147cb879e10541e447a78a4e08ac32b47698a5a19ba103c649040e15b23b3c7690eca2502356c4b30f4d1a8e05480ab056915a62b486a70d561d9a2b4c6a30d561ab4353856912811d9e3b383048f8724a404681b30f83) (q (ReplayFast.packedGroup 6 0x1a0e21684f68a1b143434146c38d8613aa403c45908ba24fa21cca3d09de10e440389da930b2d6451389848db728f436d48ad947a22b2457ca3d115d213651e84388fcb28f442647d998e228f43ec47df947a1f7a37fca3d0dfd1ade63886b6867b289c5ac833c8deb31c437a44f198e213c2200ca27080110ae6388a2716b21f9421543a9944e2d641d445c9944e2d642e44609944e2d6430445c598e22d6451387e50b8917de51385f69223289c5ac89108af3289c5ac8578835b289c0d6450796b2141a005cb5900162d945be44d1947a1342275ca3d09d5299e6388c7894cb2d645b14a6396b22d82530cc7118f5297e498893f06820c6a52ec53912f5275649686cd13aa161a2cbc5950b2e1d3a52dc7d309fe1d3a339c3330ce5296649a845908ee11524bcc93508aa25e422749d580860982339c6710ce611a44ea4a578736295607f8648824b0e6c092839e88172d646388a2707521adc51f840a918b28f436788c494a7279419088528c8f03fc34289d30c8d21c6440862510e12536496888112992946245895a8ca7249428088950ca51a9635283ae949f046428e4a4d807e291a525c935117e16ba524c98b0cc5291e07c814c8f2b026c3ca4a45822e290e0518302810b021402b896c86930d241ef4a41925204543ca4107820e03dc3364a3f8d7e311a51ecd73091a35d2370cb5916c61b822facb8f0be908b61aa867c831b24d43fc86508317062c0c6832e845708b41154a3b839624a2319c63302622492266c649099a19c251cc0f90e6d23fe5c08b8d11fd287649a8489126a2874345405580aa0c0a51bc6d11a3920fe49a848909b11c1e499883f0cad04d609a8706946b1ad4519c6b10ba1258604b80a30f290b5e16b896105b11e9624487a49463080c1cc4a2f972a071c5cb496b83962da45cb8b7312d528b6490807b11e926464988681132219fa515c8d101ca1cb4514c0fd02a110465138923155e16ec208487d90fa289e54180ad150928965ba8b8913b9288e4098c5294430ad450fc08f05a128764cc8452943724c4253899e90cb18d40f447bf85de1efc4324a1980ae27ba50bc92b0d9a18c250ac2230ea9284e62d855918b91676634859d18b631744ef8c3b0ec22594508c3af173e2eca507cc5b12ce317204fc09f0605283607c88dc941726046844a0986a626021f5c93306b60faa503c5d7121d2816281827d0e9d280e49980fd07aa0e62500c0f90735044e1598079057503d608980f4875f1f941d745d18fca1742201c7e508051ba63f286e887031f941c043a98fca0ea2205c7e5081527fe18184b503fa0ae24fec2950ea527ee2ef854693f3122c4fbc08d05a52196432830291f723ec3ca4211842219da4fac7f9111e21da420c2bb056e07f442049f388b6117c4d449f188be12ea4f7c92100721992030c06100c606c24f6c115079927ae16c806d05a127a6241848d0ca1279e3f985dc93cb0f941f3830293c723ec49349e19002249a112c9250a021b9411249df98b61dac62e49dd97422da434f49db9a0634224aac3e712a927661d98d1493ab03fc1cd49d1924e14b432449cb839a06e24e3c1c300fa19ba4aac3e512a927162a285a49387075c324495b822a256a4e0c6d9111e26b24a4c10d129126fe1e58924937b10844d649b988d2118432847e59782075c5df433f8fca0cfc4bb8b38867f0cfc5a8497796862d145988977165d26de49388bf0c91171e49388c10a6a03fc36686488b8317042e38304936715ac491443788d210dc32849b18fde24ca076c0d901da0ae24d7c11702020ae2236c921056a1a8c2364213842619da4d6c485097926ae2ba8577060126a60c38183127d003e2958522801b003c0068731090a044c1e249a790ee26fc437434d869a108411089970785268e49682030695267e4988345133d268658e869b169a2d3c4118b2f0ba9267e498823d06350cde49283370a390646478897a831b06340c884b4921f3194147891e8dc71b8c5c68b80921b24cc45f8526918f249c45f82068f63086c1a282d08e0715d42bb83508bc302b433d41e183c2073c2d4425f8bc2097c2ef87b102a11c0649984e91282231c342443188621c0a206c4310e010ebe1d7840c873b0e745a847e5867e2d4a381c90d0e0513be4868d0e884f13bc6588cc88827104c3f284271889226e2098c409027104c61f44ef89de243a217cccd085d1b6644d881283af249c36c81d7124125fe31286cb0cf5221e0ce8886910b0044442497b82de25fa0b5c16b12f51f560b888030a721f5434348f78ad623da49ec6cd127921162348844898324ac37284c08fff24c41a2823d0d011dde1a287fe8e9b1d3449547258eee1c924cec52d04a517be24285ee88eb11d449948d388d2234a11dc37104750916122836d122d259e3b085590ed621922bfcd251a4e15744b3435d86ba087c2bf499581d604141e149938a761494129408180fa020234dc62d0d35263e4608638931b19dc15a4989999610ba25cc935100a12e2443c887126522163988884879f24cc1e786608ebb1d7415a48878f3a177c34246558bb607a20f1c92503c6221a26fc52b09bd078e38c81e286cf232c32a432d86ce0da415a40ad815a0cb449046d38da61c024c3c8c3053a24fa4c2c4110af2141c4118b2e9303243c66384ee8f731ee449448d18036) (ReplayFast.packedGroup 6 0x354124896f124e2334241830911ba1cc40cb873701fe1f7a06ac801069e152c384897b0446198c5858b1111ba1cc40cb8737020e03ec3c080ff01aa08ac463858281c724b412182490c5e249431b8633007e120c46d849f01c61fc44bd8a6d04460b644f58a21001a198c08181410e5a04744e8814e81c709243178925124618d43198483069e26ac184899d11ba1cc40488197020e153c34781b1036a052404387990f260c0c0718540962f164c56e4b1395aa2b3a588c08f03320b4c24781b502be05240a781d50f252c2e0eb86cd0a8224dc334806f0132021439682d3020a016c00688dc93a3074c49f42ab8c5e24944b789230c6e18cc493892d007e233424187b501522b7446e8311032e1cdc10480ff0fbe0d3c4bd8223061a0b6415547df924e26744e880910fbe24da0e6c593125a00fc56741c38f320ccc0d981cd038624fa503c72d1271164e491892712562484366856b0cf630cc58e8913067e1b845328b6916ee1b8c43e89a114c62dcc2fa86e90dd624ac490892716222eac5db84031026311c62986ed17022e242ce8a610dea330464b86d90c5e18d4492891f104628945d983af1876281c490856b124e1b34125853909be19f42c989d4940f2abc3178b31175624842dd8a9918662da448885d1140e1ad45338b0b19222a7c65189810dfa1bbc4c4843109de24842b589270d9a14d44668d35066619243a6867d0dce2c5c490856b119a1fbc45a88770f7a09dc43f88fd113e2c4a58bcd61162a22b252ec63714ba0d3a58ac815101621da589c7c70c412c462108925124618bc2b585f0961f24d41a88a84900f1f444034b0d86ea0d6c5424b0b96d2249c35b840b18b631744ef876112c92c264928b311046102a56ccad905b12b9615a8acb91ba022a55dc6f719462b92403c8070cc125ae283800512d6065240ec4d3130213446848abb103918365618ac115960392275c4d30b421344306840f09d60fb2583c0ff0cb52c161a0893e96071b7433e4b018256293225dc45d03aa12ea57fc03f11ba09aa57ec6cd121619ea578caf10ba12a9e00285c081ab249c2ac85990cea1a34114853501a92a1e04788dc94ff1c545434a73972a2e5c51cc1c714e5243e0958a3890031f9c53f8ac88d6330cc34f89dd17661ac23efc15f03611ac61d78c3b189e330449687df154e056c24f8a6718ca243c46185d1098a1ac23efc92d192e33043ef8a67140e17443588b95172e20040e388eb0fb2313c4cf8c4690372e045cf89dd103625922fdcb95172e25940e581c70bf52bee5ca8b970396071c221420d841a1922564cac915a92be638d834e952f060c54b4af789de347257ac56b12452bce29c8ad495e32afc3584999873e26641cc49db98b631744ef89da9037206c2834a079866281c4964ac784460b4236ac9251662208c30441eb924216dc36a81ea923f2c744928b3110462b1a35fca670d7e247a577cc4f15992bb605683e885e71cb44d4834113d50bae6558cad05d60bcc49f4aeb807e0532574c32f05b1095e132825695cf03844b84ae599721b4c4c486d1115d2b8e49887b507e52b865db840293cb34944f28d2695bf13bc4564add925a00fc1304adb869e152c43a4ad993d6016602c896c95af2d34531426d84da098256ac87313a621ba569c8dd0f152b462fe8b44910b221415a4acf84960982566cc6514cd2b2e19185c084db09b4331438387061e72564c24b04c12b1e2ea85069107220c498424b849624c2562c50716e929fe31a8a7f069d2afe283869e957b12d42ab4097812e06d255dcd1909d634a42d0860c8bf332ac65682f50bf12ae62d08ab78c1a13aa51aca350d6d1f1635885d10d6a283c35b47bf987a313a2fcc7c50f7d0cde39989250a7217e419b4a4f949e06d255acc6514ce322a559c6cd0c6119665a18b45032a0c8432c4aa7992e3244553455785b20b5410a855695632ecc1d74aad8a0e2dd45c4491585b227ac48a4aab84360b42554ca991242248c55785bb0b912a9e65186fd0dde1b4c4c487050da234746968aa58b9e2312551c21b0ced11de23b814105b11f763ee86fe87e70c5449843ef87de24841f987ba954334945298d26953f323464f84f719692a7610882b488b3116440389a9152f074c0a74a9593560c0427f8338947b19c433781d7147928e60cb8a3894ef29dc4994a938d6210b42e88a890d752a463658926951f26ac2f84a8d860227162a2899c83c7248c49281e30a021f4c4e24a8b8ff223944a84a898d6a1ada543c761144d2a1649a88c10b5d2a0e29c8a5a8b87249c46685c295032e5451d8b9694ff14e45364a7d9256189433d4a7b98b61d9c62e4a558cc20e7c2348a5494f31c543b0875094ef0c843ce4a71965e29c44924a758a6a0cc6466833087df0fbc49547238a721c8a1f7c3ef0c5e249c36684c112450fbe1f7892494e317dc53847238e121fc4391452b8e121c8a129c52b0a8a094a539ca3b06050fd63eb87cf09d10fbe1f783f307ea0fc44464a6f818a29ba177c2f5060632ac1778cac94e3141c452898494df030c0a6470792661c2c3834a6d8e121c6c343425784ae289a32cc6590cba0c120f5c1eb12591dde3b5877694d71c6c3aa41e38a72078a534cb95173d07ae2c3804304c1078e49285010fa607ac0f14a3d81fe054a513c755134a1d624edc7610609)))) (q (q (ReplayFast.packedGroup 6 0x27c601f826a93bf1b3419949dd9136314a2dec5bd060926fe29a86cd04510fbe0ea89f084db0fbc136499b81320c0a3ddc7090e3910a649682470f75101e203842892d724e4324481b8912287a403c51b1945200640d8a688b832b0c2e08ac087770eec1db868a889f266c22747db924e1b3453a411f823e24fa295c7f10a551b0636684c08cef06b42ea451b98d2276226cc03f0cd109b606a86d904da24b401f892b09b2249c4e2892281cf2b0c0738ac089b31c8c564426d92421b6406a89231256249c3668535138a0cc4136445989061a2a1f8cacd0292277c35a8965146509b63918af280430fc401042539a16346469785cf09a6103c1f68ab70b4234a469583d71a061b020e1c8071265056e6528cb8819f088c1e54063924602b42f8402192561b6406a815b125a0084490803f124e018c31a86330c5e249421084151262127c49189c5069e1c8c29c87191266289c1ad8663052a0a7c14c851b15ba0c0c22c831100de094c3304063924e24b40108921007e24ac36c80d51262018c49187d3159224cc1ad86630a362b745678311125212140e681d70a8201bc06780570a6e0c0c40887db0385094e0e987d0838703ac28089be82370a7c5504063925a00fc1364021925a24ac06a815b023602b44938931093e0c4413482531252121426c84450876018c0cb80210d9a18bc49289290f3225bc09085350002084c33b834f07621f3433080910666070c0d981c7052e2002010c2b50042098226cc11b12560354493825312462714391893306b625ac26c480183960c0a129c6cd015a19ea08dc92d125603544988929090a249c366853513ba18cc08d86e1100224cc1ad896b08a2118208dc93101aa24ac49389dd0c5e2494210841512de18cc31a85350d9a24a4242849f0db2056c08d81c312660d6c52a83d10f2626a4491825303de1f4c1a785390a06131a400c6e104922334391830911ba1cc44008648838714d436689290e4615bc3e6809103851c8e31a8723069d277649589270d9a0734491496b887a171c1cd44d992660d6c26c481b970224a440d896b13b9046e340811b04d1296e6468ca4948b2b445a144d99266136251ecd2d144b34944aa8d2689b3120c26c46e989de22b468e83d71a5a1c5c552419182d205c40c844138dd2104a1c0c38108251bae37486ea89a30e04375440f89a2103a203c4d1080d1bd653086f4941b298464849d994c2323a1cec39d14c90cfe19f8a6488072ee420149d1969e298a22cc45d08b10cde447833693432a3c4954335866a28f218ac3151261040e08189308283050449549998fd629b2295c76d0a551e963d28928910f068c443497b82d225ea0b5c15d02d51f560b787d48daf0d64097888c83b3075c0ec43678dae0d9a487c369121d12ee24f84ba8c8f191c499422d815a08b2189c02301a20094189491183ea0842025c50300950e3e07f838e8103019c02d80809097021c522482f8da222b2400c0ff120d174607a8b07120d0bce17985d08fbf266449947dd94b62a323c0cac315822a9c072473783ae19ea198c331124d1b860cb819911b91b1601e884a84a7094c49146b1825a1a9609582b48c0724442e8459d925212240db420b8416177c30143678f920d9a2c9c1b100d606e22c2c0ff02a514765cf86a48a0f2e0451243af89de1b6a0f1c92512461b940f1433d867a0eba275c58512410ffe38f8a82873f1c143ee43438a0e1a72092c98102490bce5b4891085631b446848d1d1a3234b469485cf09d50aae0a9895302a108d61a18a62841f268453141cd8c9626d433d414998ce299a092cd0909de1f9208ec21f0569040e11e888281ab24b4498892b124e0494498892b124e1b6406a8933161a040c56e824b023a24b406a89331262040c56e892712562c341ae862f124a24a448786a311ba023c0cc866b00ed04764378923124e24a4496893315ba092c01f866304da146c1ae84830db204740a4896f121e1a8c46e81cd03320aac2474149924a089428086e50b3214743aa820f0291049649a8a850972230440c88030ff20dd43f782b112422b7411a803f126618bc319834f124a0c2420f851911ba293407c81d5073e04940a883b105e508d6491892d0fde24cc4908add049600fc331826d06ea146c1ae86d90e0608d41ff81cd0cf50ffe2f086a303ae2c02158c935124e2a143f783750a36230431c87f91006206425c85350d9a24242e386730c9208a41ff838f04ee179c25785930d8a0ac447945938c5e18cc1a789250e521f34181809114761e6446a45838ab2289a11ac925044a14045478599046a1d52155c3550c950736496866303ae150403780cf00ae289c181882f0a31052611a8a8e820724ac4908103023905062b585f0823b249c36689230ad619ea081cc33163a244c19f86e114ca2da45bb86e310fa26845318b730bea1ba43758927125624843668535125a03544998b0d07ae34144988d350c5e18cc492891f082a10844b7869d188e24a45c08923144a15ac5dc84031026314c37681031ac22eac2ce8a610dea1ac44ec8a548207249c36685351266171c52a87990e520e6c29b84410bc9038e506872881ab24b436c8593007e2c4c4948927125624c42c9892d007e09b446684830db218bc3198637124a10544b7841f124607341558b170492038c06883410616) (q (ReplayFast.packedGroup 6 0x27124c1c06900fe06ca459c06f0c1e098a08fc123023d144e3f788b285eb144c00182f49217242c4954159924e230429a8670824f02940938159127d232610c82df05a5042e04f810b06050e362d4838c917b24d43b988bc916722fc2d744f980fa0cca0abc18101fa055a261c93508c20d6c261433989f20ce237fcc8b194a1bf4369870516b61bfa44bc0690f7121ae3fc888f10dd126e11e849a82bb05a40ae87d78ff2223c45943b9877205ca1f8cacd07e21d8462d4613959a14ae6458b5c896f2604248c4f71969114e399852a889f24d42278452840324cc1ad8933060614dc10040bb81760aca20dc6cd0f310f7e4928501113212da004c89700110d8e4968247134500263eb8008862f249420c88c884a31244108c043125902d62b58922806700cc312862f124a18cc15388a312622094019862510d618cc317892508d21184232898308ce26e42d7848d016a1234498862f124a129420d834707be077c49440b5862e260c4988825015202ac309821103021d240c188ed017a24c426a807708ce260c232882510422a740c389a915d226441a080eb0169084615580f901fa0944351821106050c5e4c889a9055603fc07e88ed060601f403b89c315390a9e07e8181055500ce49886250c6618bc4928185143e0aac1b180f9006624c44c1842880672cec07c8931164e01dc15380bd04a20c5c01982bf13192cee26a82bb00ee02f40fd825100660ad2593c90312592a760a9814f06ee03e401a8251153925d649a88f11509149649a84cf0aa1148e292853b0a45170601b8098834706940d185c112450e761ce8b43067e244c58e8975168923ce24688f2815f02b40574385925a010c1c249d593aa248258fcb6512492c461a78b268af315e458f4b058af22d2a541ca8312690ffe0ae83fe954f2c444924a8b9676249253ac421154d29b653a892a94c7298c4904991932224c2360c6c11255136626c892093e3091c4f8445988b224d24e7c76f151521261b98197120d16be49a8651139e16ba3f1c1d51091169e2d38922849f093c3f149c594da24aa3b8c77113890bd617a8caa95d32c14574450b82d205c449a88e50a152dee00b801303292dc600e8019032928c649586cd14d9265e01f872e8af70d540d8454d88d215344cb8a30829b032c0a644bd8db2223c24584bc83cf122c28c418f831e079c2bd4a8f896a0b5a146c92d007a0a32525c7ef14951986547892a851b0a34131409f82f600bc04f46398c7224d20f9c1f30421019e0388067036501b6043806d03650806100866096df08141594ae7830210ca17ec5c508590bd665682f505f91c4e38987510ec209a229fc9230a8e0c1429f85a892e322fc3284177808e05da06dc97115ce036c29b4b6d80ee0aca0fac1f504250ffe44783fe96cf24ac3668a6c96cb14440bd804715e500be0bd802f02e52d8e4b9817496c30b8c15b4b5f807e24b20f8c21f03e10166089805905752d7665286fd0da61c1439083ed0d86173c5adcd2d1a3a1b444c48b5989ee32e22e1c5c3124d2d5e0fb82b896ab11a445f8978942f161c248807d05651ede495856b142d1ece3d987b712812d4e111871f05a52466075891896a3119c10182ba969f129c4984b4d897e05ec01780a096972c7c5584b498e0a0ac25a3c07d0c91252e4a58926968301441814b3f8e5a05ea596c07116592cf63a4884096770604084817a940328044994727917e1c9c45a4b2183020614396821916412cde0898542883b2494097841d16212cd6103822b0609130e26189349667248403d80dd019901e603c806705a92cb604382b69657075c33d4b2984060af2593c53915292c9611e892c96472484496803f00de1c3a4d8c9150a6e26c44f44b21922a0f2a58fc87d0c5a2ce456b850686db0dbc1b686a294a3087c1b68a50963734b4462c5cf11890fe6492817b12d21cb21b2cb810c0501560a7809900a90d8e1fc836506c60fdc49886a309ad2c6625a82ba8fd71fac4984b1785aa2c4e068874e962306140238510945312d43a48a2896171c7c3e9874e960f1eb41e5457b924e22fc33743298af60ca2374cd150dd1130e24284c2917b24d445e8b06875724a408a83aa960f1c9c2d74b01811e2a92579c1090605085e10b83c28fd71a8c26b45c38a5a170a1a4c1df06911eee3f587ba95a714d42e14ad1926a230431c4aa789162a9a2d3c5a9136a169a553c22113d9255e08a89569217242c33d4a8d82022a321eec3e307ba24fa546c0d90785263e4c78934850b1a8c34041678606110c023828482cb24a40cc816502ce123a18ec6a306390ca61948940827311cc5464137827204da41ec109037920ee4118ad6905f32346818a9f193e260465d898908ff10344174383907620f41c1434988fe0d22552c929090a04540d84901925212144804a8f8d9619ea541c48909850ac664b8a9f0dde260421782b0826f04dc15a4a758d9629b231cc63913ae16ba536c67b136a192a534cb9f0805299e56982b494cb0dd44374a63807e1992530c7750ee60d3c5304991868226422ffc9890bfe32e2530c8ab10dd287e00a8013002e20824dfcc690de91a0e2158682875f262421883ae900f053c49c89c2881f201c65c43ed881e0fb2473c9bf124d03d60cb80f4903b173c40e43578e3e1f4c47340b5816a0d5a19ecb810679) (ReplayFast.packedGroup 6 0x25f42b9824b039a075c3b585dd16be11c2018c8a712460cdc2ba85770ad61a840568b990d7224a45cc86330a7227d44478bb50e36289c0048931124224b401f80311242127412486e1124e081c3b9895080632b74340826307e61f540688a0508921dcc0188207924e000424e8697056a043c4878933117e1c9c43f8231040e03fc4244207924e24cc103856d0c921a142b1856900fa1e7442187a5000627fc07b8ae6914f02b45a788b112590cde49185750aee12744da80ad124a14044538925066e2e3a453cb4f116224b2425c0f9055520a616f894e8d431a84490856b12451a863508922812f24cc00a80fd0fbe212c04b46a1936a15d42b588a713ae02b444786a113560d3c1ef8829015a2d3c458892c905315cc437824b125a07340eb863d03d220a43b589e713762d7c102872f0c76191a3b5c9330c7724b401f863b0ecb194c07e872e8c7b075c07f863d132d1a86056892d0d422d3c45846a1926224b44eb8af30e6622a438d8687111e289c12d87d5000205c42ba8929114e237c46b80ad13ea1ea45cc89a7124a1ae456e8633007e0924370866316c20a7c5bd876b0eca249c12f88fd118e1a842b64b7b9266243c15382b501120c0a350c6a106092bce05687ff1259121e1ba87f9090d270649586371461222e4e0888a93371894536450796620e74005823516f21b8c43e891f16ea17d457084130de61bd46348c531136141c5584945992e0d4a41ac1fd1335180e519860313c22e4a248cc830d7a124235fc927127225120e7c1cf0e9d19765a18b4516f62a8432e882312491ad635f8acc89db13b441c45c38b86152a0a4cacd029228fc35a483183761e6c42e87368ceb19d406644e780ca2bca10ec21d13790bee41888350eb10bde17d82f713510ff612384a707f90ce62738338821b04341ea83c48c5718ac2f84bc78d82249a5e2c24b0d01278e0d489e28c031b6420c8ad4844f089c300498f926a1dbc4c74b6396c605ca5e1c23d12592a8e3688aa28a7b24a4242853c968f24b401f824701e1185e4928b2f0c2e2d1a5e0c5b90f9e16a21c9c39304c112563b1849494e329c434f47958f2a24a25d4cba912492efe3a1886a889b24d41b8844c8ed31da449347b3924a17bc4d680ef02151bc63d98caa8ddb1bb43788a3f18a52ef622d845f127d2aae55582b48bab21f42ea4bbb822a2e8a5dcc49f094624fa09bc7710a7204da1c4c38905550be603d82f9057120064008ab081e7044c159872d0196053a06cc0d901e60b625a3cb3915ad29f649888dd0fd506ee0dd8932916700bc050817a8403006c00e80171266118410046538cca03c445941938e5e052c0c98652949f09e41314471964604ac096847093df1ee4527434989460d22158cc971906322c6528b59081a0d4c21786d10e1a0ac249ec32f096a074c07089ee80ab1994037805491eb24f45a388f4826704cc49580ad1246249431785f0826f1f4c2638138826724ac056892702661b2c53e41338152294449383590d46079c09b80f501f20aac396892d01f20c7c49580ad149a04cc59588e9104a18dc4ba408797020bca035c06b010e0b525dbc9270d9a14a42ef8648976b0d3c5cc49f7896a27dc4ff49df93be249a1dcc3b707712ece2718941116e22d211cc1fd04712ec604689288ab723f42ad44dd91021372064c94d0bda025406482b4880b10142d480910af508fe125823f15a92ebe49a84830d152eb624684890ca12ea608481810b152e9e002801d002e24840fe89ff0b1a249c03e84690d9a08a4324854701fe09443974a4983ee299a243c487126924065af8a491259042e4948115005e2404552806b02152e9601e8185029d1e6e323879b0e5d2e8e5d18924839f073c3ac4ba3884205ca524ca491375195e121892c8b7b24d4242868a805300a418d45ab847a24b2133c28704cd071649189330e0e195c3d384e90dba07142de85aa93772d7c130465f8a061b6432781728377195c4dd865e80d324942c5872d00d201fc0dd4b9f96d20cf20d8c1b1037201ac3964b9d8086285a4fdc1fd04d1156e49988cd0e0e27ec2ad45138a2624d25cdc9a902a51ece3d98cac973314e44354437868a2af206bc48d086d00a606b802905692e4e5178780972312d415b4b8f8c5e22444374b8d8f061d2425a803d029d2e2e03e88ec8933118424c4b87970a249c26d8350970b11a423085ae8f2b04243ca40df81be01ec0664b83925a00fc3954b7f84a20982295cd5f0a5505de492818502ed2df610282030cad170e49386cb0b851ba64c4898108621ba25b0c295125917f65a28b43172a2e5c54086ab0bf9145649586250a292cf603d8b6096032c0449445c1967a053a012c12d004a170209dc175027605ca5b2c205040624cc3ce87e90d0919a649081d7007e19a25adc1130ab12d36046868e969719e45194b3b925618945364b27989e0fc656683f118b91a765b4869d163721f448f4679950219e2551cd1d0e1a2c6a133c1fd04cd09be3a7826f0ead2a7649281150832294404681371699170649680370b82182c0a747e389421f8a548c32d056a07e45514499890612624e1c92b0d9a19ea25ec895124a087c25e49599256248c3ba87730c3e1b2c4e2467992ca24a40018a2f060514ce29986788b1724940bd895902f9047e02b81050b16047a4c6c92b1522))) (q (q (ReplayFast.packedGroup 6 0xfc46e8481047a091c44786e104861a8c044830904961f9c43b888110de1ea41a78633124a1c6c153848509320c2c2298923011e289c2a785590606198c1cb87288903080c2308b6c851711e4240828a938f248c55785bb0bed26c64118ad68db713bc36d8abf152508561a28017042a2a3a4cdc345047a1a024cbc823157d0a16142893085db06140c0843685cf1cb417382ed135106566238195141e0bcc544453d832e14f24c2c81711fd25c66818c830a362a2437c84910da632945ac898113122b7a4b7c5d5157d253e544882e929707dc496493b927621220d6c1ad15ae27444bb8676927b102459c89d10c2e2c7433b44778f76205c37188ff08ed247e00d8ba691eb23d449348bd8fd22eca106c20d125522ae49e89208803102420048a998d6276244dcc6b14191bd663586f48d6f31a450643a987521ada376c89b0dd9229e44d8c549027204c376487d90263152201cba1080521e65d08ab0873b0e745bc400b873a002a19fc33f16ed205e19f8b788f770cfc005469f930a1a7a3d9c98516e91a6e43e869a8c5b21f431641ad835a1a6a3c5c931125a08f452786808e4f1ecc494401180222922085c10b124915e62bc8b9e8d4b00443c54495892a24d2334c241152115362a68932867b15e419e466595a6249a2b1c7fb0ac5195e5e08922869310941a4463b8d9a19a2315c971126913763f784dc82df05bc45e461f949624d21ffc99b1255058e0b183fe8c1f1db43dd4607833a278a26cc3090a110f563178140870308d4598839d07aa21f448f411996620e7411a811917560e045708b1b07a9083e495820f1336248a107cb1d12260cfc5d5887d041e04645bc838115c223fa23bcae1070110260d6862c87ab2de45ba85f4828b1fbc2ee4123822a0d3208ec1ff0bd904660058b790dc5034e68188151a090096012892280870c7c088812b06e614e430083f8804b1dd43b9892b069e00944d5804306aa0fa2058c995151a198a021c02511e20c1c3ba85391256010c3038925125201d4058876314a212f453040b180860094478830712561dd4303892500ea24a429c848316022a9454e8a610db212f435287b280eb112c029cb010e61009649589cd063e0094029844706e2112c496807512561dcc3ba834f004a0d541f440758c5624945808a7d041a2482029c02512561dcc3ba834f00a617c44924053804a0c7c02184831256034c3a38973025a0d543728929022a01d449880d3125600943a380531252045449680b1063e0d54453812d09061b64530855f00c20ad448b407582ea205c03a40d392561dcc3ba834f1262010c49680b10ede014c012861f139a046436c896f14c20fa41aa831f090627140eb811d1252092c496855f007e1a8c069870e823b08344904119890624a408a875b07d225a440b86e502160fe40b98b2b0ec6260c106802314c5034e10f806d13f102c6097841907f901d60b282b480a7009449587730eea0d3c3b78043115627345a783e90c5615cc1aa892500a60094498862b124a010c49587730eea0d3c1f48929022a11241aa8aa5148207340eb8483139a0c3c1a082c907820f2c20a8145177224b410680b114c5014e2248931039a0c7c49687270d020834496892908922a940468a4103ae120c49086a3007e18f43fa821f04c611dc091896113620a5c02989c71771009649587730eea0d3c02184830c3e22ac056856b136a248435c84090892111c5a784d90ede010c2418409088e009428c892b0ee61dd41a788ab169e15cc498849f094611242b589210d7226d4056831f0c3e046449083d501b6034c3328039006a0c0c03a811d0d1904665af872f01fe219408c83c70db22984125863a89b3249428088950f52092c5e28929125a00fc531806f04c603c402b83030326026c4a482c913dd009649587730eea0d3c2048931088e15ac49086b9015a0c7c30f8b5f125a1cbc531806f09b20274307846d049204b4012808a89b322ac495856b12421dcc3ba834f08122d3c2b981cd126624b431e886502321ae405684d916be111c02183c70db22b24157460f925a090c0f9860f04c5102649587730eea0d3c2b589210d720c7c498840916be195c496824908d91ae60eb89c48c53092435c4409815a0fca021c92b0c3e22ac4e687750ee622a44788927162224a431b8b990a72223c43c8b4f006224b40218629126224b412383070e6e22c421485f3015210242f0820504c6249431e8777025e1ce43878a770d0918a6518892087bf249431483de841b249c51885350d9a0832454c8a9124d231e0758ad88f171cc43c548a992561dcc3ba834f0062187c45589cd1252231c454834f16ce24c41a7892d063e00c449086a30e6e00fc121872f15ba03fc10281f903d220b434248c7925a0c7c0188931118e1cdc01f83df0eb61cbc5188a6300de229c1f9826301e2112402b87950605231e5b38920915317c449248a78dc21c9a421c5e50e590f7e49286e507bd1e96566814911d62dc4179476b924e14d44a5461f8eea1dcc491892b0c3e271436589268e4f2c0446e471d988e313c35a45cb9586172c56046b984861a8601f846c8ad3156433145638e661c7224ec931047a1a0219bc933125a080c59b4207888e135a018c0ad006224b43ff4031866e248c2ba8577093a15ac49089b5015a229c44780310c6a) (ReplayFast.packedGroup 6 0xeec1db81970dc229f43c68010838b24c418081c5000204ac0b287ea838b24c4180800114de0fcc12483a902c906ae24b85870f8e1f240d5838509d213cc255820b111e07144968a1d06fa1b844ea41c588ba223c27487e70e121c6c0e2883904ee23f222ec30109be1dfc0e288fd04ee15942764455926a187c2b38773069e28c21d4c3730929083649181cb02de167c2b387db146214e44cc834e8397248c2cf816f08ba24cc3268923125a24a42ca89b502de14d449883550d9a140c27d84550b0e09440d5820d143a066437081cb124624cc0b789b50b2a1b3427d84550b0e06ac10684f508d20ea227ac535124626d4366859502de11542c3863f0c91072e4ea81f90d6218640e584690751072e4948671100e182c5d881cb11a9117649a856715a21dcc1a78a30841b2304366876b11ce1174460820c88bb0ffc1c2838f09fa13d222ac929126224cc49684ff08aa1fe4366876b01fe0ffc5484455943a06640cb835d14f90ea6241835b08a905be22e88cd186624b429a8cc112621934598800b06aa1b3428189291702045449186e70dba26d42dd85950b3e2abc2048b3913620e744c286e30dd6199458e88230a9e19dc56284211712311c27d84ff07521b34332856702de23343f7855508321b64494892d0a6a1b344bc86210b0e1f1c1c284f3095e147c13b81588a3f23f4479845315b505be0b7834f14610ea649a8d61075224c449a848b125a0d7450e890f06fa06643708a7d13a90ea66818b690fb619244738abf01fe100c4098a231756139c61d8977189e0ea4498851f025604b42438ae30fd6004228fc931022a153c20c8d351a2a33040f7861910920614475848715421f643f58a59192d0ea654c83a90256147c096812b126a24a4245811500c21ac439880108a3f0fcc46e86e1091d0ea628f81150a9e10846238b310cee102459c89b110462b145c484e71876313c55f8b2711361be420c8d351a2a07bc30c818511d62a842fd83a914b617fa52cc001027125e649886cd146204c41a7893b0002121c351849288bb140c326892d126624c41ae8355125204542a7841f082a248c4da85950b3e13ec27f8a8d08ba24cc49686cd0b8e159c46083511522161c1c284f509fa1dac473820d071d117649a8a1d06b606643708a5912f21ac422e81ef0306297a548c931007e1cbc39b80c50c6a0fcc4ba890f090d2a36491862514612a0e49882470dad1d66453875894ef24b41238b8304060d8c5c58b7e815f01840574a61926a23c456849638e0a258a525c77515a129265b48abe8dff320c37f4a4596d22dca51fc88f12f9280630f893286d30da45004a35926a1fa431540cb8196284c26a40a79252023451d8983014d1a2649c868894272a5c0ea832e91a724a424480668b9b080c23082ba855324cc1c2872b09ea092c2e688770552234a0a6c03f02992836101846105652476344856d00fa24721dfc3bd077e153a502c6cd05760cec234867093df092c447886e801f003c1a749a78db2269c06a49e399821ba2348c6e50c822c74321461d955e248454c869113c615ac2dd882313622b145b987b30bee2dac58e861d16611a4643986908aab155401288b48d232cbc4928aaf12422a642dd85f70d21278e4908a990b7610024ecc6791469258e4b188c493af2e2427349d19a2a1adc65184f70df232e43698989154509ae101826a8cdb2eac4928823046a2b1434e84e682db0ad4398866d02da0f1a1e6c35b0a310a4e00e8017125a2d7c0fe8a970cc60a44149810501d60f3420f8bbd1631225e03f889680cb0614023806490fb30ec43e49cb88c225e223cc92908f2272a019c82500661ae441043379266118419b47a5986624b45c08b1d10460bcc3d285790baf30f42eb49cd81a21d424ccc0251331099e133892c8d3f1a7c55f88d114891a6e20c89ec8427084c15a4691958a2d145a18923155e1a4434d49af992e2a7a4cdca13125925de4df82870de91b262b586c91605185e3218617163924f64cd8930915312444c04873965e24f23fecd1516b91d6628d88a9050f28fc627411d925a0a1c08e447d811a11f40e481b68bff1b4c3ec839f192e17fc368469b958a22943d945718ae21b3433d468786a21ea2321c69b15ae27444bb85d48b0724ac31785f08a9f2d8c49244e796d221e45c08abe890f237437082430d461a5a228c93712d503b64d780ed078510d649281730a22077c1c8c2f70e59059646e86e104861a8c34b4097925600fc11e888f11ba1b8412186a30112092c2a781650cc60e44244808f0b060dd43fc848708a20c2c21a82d50446139c2ac80968b070e4401f81650cc608f4123888f11ba1b8412186a301120c241258583047a091c447824b01a20c2c50e87d70f5221bc4d3871b124a18cc3ac82a70ab1160e40d822310de269c3d48633124a0a9c2c1892289cf289c4914391807e0594331854f11ba08f444786e104861a8c044824b12461c7c5138559053e03f429b87de82cb23742408247111e1b8412186a30612092c0ff82550d0e1fec1a7887306121fec1a787f90ffa0dd40ff803f01121224047807315060e440b289a112450596492872d12462a544d5864307d21cbc0a8857b018e0594273468781120c24125837b840a223c43789a70f520d3c31989250e361cb434382ab004a0e441bd8a828a9f)) (q (ReplayFast.packedGroup 6 0x24c42cf817307fe062c5c08823155e2cc42048b3913622c7433b8ac51712320c3f788bf175a144c6af800b073a1b8c4c28c330dd6330436684fb03960bb40c28c470bf629a44098a2309e22eac3368c3b189e0bb46238749030a1864411892d09ee320c61983bf097e2a3c4fc89f71a6a0c2c4cd807d159a082c6458b690e562bc44b841cb86aa07ba0e2c20b12d5062e1aa8053124626d42cf808b02e613dc6418929126a144c64b8d5f0c9a2cc40058aaf08122ce44d8839d0dc6261461986eb170233042818115177607bc25f865f188e34d426e84fb163a208c0c286770bf62b145c48a69102613c437b8bab0cda30ec3ac8c4f194632e4374894507e22da455f4173926a187c2b08773069e28c2045c64d1662002c4918aaf08122ce44d8839d0dc6261461986eb125a24a4008893106aa1b3428181cd094618945d58b1d15c204c433b88130c3219b461d88a712ee05cc0c581c5126224b40c5864d06aa248c3668011039a24a428181310c32128c24f830f06820c2c04581cb030a1d244d489f30b1a166c0fe876308fa0c0a0e5c64d12461b340e683550a0604c40f741c583961d244948489077e045416d854f038a2ec41d989f30e5a0a4411c41cb8c9a248c36681cd06aa140c09881ee835f22fc497418b8a060d543268053124624c4008849f09461b340e681af0c6a04c40c581cb03dd062e3668923125a24c400881cd0c4a14d40298c330c9a2cc45578b1d0cee102459c89b10cda30ec005839d0dc626143758bab15c2204c453897702e60d5428181310946127c18783410616022c49483b9022a07bc0c381831352062c39681f30ec611e4199420b807e09420b9c64d1262004449186cd039a18945988aaf163a19dc4948409167226c433683550a0604c430c898517562b8431a81af094e34d4251849f00a6330468a8115035607bc6238183030a13ec6278aa102e6072c64187490eb207142e6843d08b6340c6b089870c25072e0c181871252045424486cd0a6a062c173872d04320b640e4c4530271062e494848911c6234c053833282e7060c49481150912128c24f830f06820c2c4d4808b02e624a45d881c911a905ce396821907b20f2c222848f0e6103ce2398722812f122c09140538c9a248c4948595136a24b4499801112620d54366850309f613fc04b892309fe193455789290b3e24b4499801106aa1b342818053040628c40988933022a07bc1dc81730e920ecc0e54097926a129c0e6849f0946145448781310c32025c44780f30d9a07340988929125a18d4251849f06aa14d430c8933022a0efc0f783b902e6061c0c181850766295410281ff11de1cb44fc813908e6158a079c20308c228342e6858d0f5e01f40c5803d134603cc344880711ba285c14d83090a120aa204bc929126624d4244892d079a0d7408a81ef0e5a179437087630ebd0226487892d012e2b743c6808909b21ce2044c1f903fe243c351878d0e721d8c18480890a720dea0e5c89d14a9014e598800b08122ce44d8839d0dc630cc4c286eb170224a4682893319820d5468a83d7022a122c1a68c4707fe2c74411854f0cee2b1420c8b891a6a014c49481150916159c1a88a310c6a04c44ba81ef08920f34421405399062da455f8403102613c45d58a310cda04c461d80530eb22c9c29541ab822a10842a74053925218640f781850e9224a408a893304020c0c46984d4804f04c4097886a80230044660864d1662002c281892d1866267c623892309f62abc2048b3913620e744c286e30dd606ac0138af50a29009e58e867700a624b41aa8027125a24a449883550d9a04542a7841f082a28c4098861903de060c0c281c508be116c2208a5f1602179446e89ff00fa24ea029cd5f0a26014c64b8823170224a427b8c8306aa04541df854f083234d45188bab0cda04c457086ed187618640f784f10eb2313c3a481850dee328c4fc85fb1972266c4c48acd086225145b489810db5014e64b8b8110462abc5988409167226c458e867700160e7437189850dd624a427b8c8306aa345408a854f083234d45188bab0cda04c457086ed187618640f784f10eb2313c0c286f719462a8465c89890dd210c44a2839f159a0fc4368899b155220946814027925224c408a8053004e153c0be831b0c32107c0e2834113e507160c2874905762e440fe88d30e59014e494824304921b84029877a804f24a4244831500c2009c3988917092906ae3268b310016248c5578409167226c41ce86e3186626143758b8112520044496899f09fe1654623893119820d5428189331a0a0ffc58e8677148a2e240d5892d126624c42e682e312661184496820309320d6c37085428357357c0d58d5f155e2cc42048b3913622c7433b882300160e743718c330dd62bd427b8c830d9a2eac518866d15c204c431a86ed1876186429284f10eb2313c53b8c970df234d465186d319722624368884d1a1226044a28acd038a2c9a0d5c933104634144cf8c471906330468a8a8307ae34d45b48abf0806204c27881aa838b266c4128aa88357320c5d5866d18761d6459386fe82df04c451840119246167c0e58455041a1b3449189b50b2a24c427d892903962334245816f0fce19342cf85a30dba1b9c29a86650fb60ccc32488e701fe06ac3268931125a24a41aa850309fe071418481150a9e) (ReplayFast.packedGroup 6 0x26417785fb064e1fac387821f0d1a19d222cc00d0c3d115e61981cc889f0c845b2436d848e22c41b6888c85ef0bdc42042ff935227cc396807b05fe0ada226c8fd03750ee601f85cd143e28a2006c92d001a24a449083b9032e24c40b286a3015607dc352443981e21cb21ddc03f054e080c2b443b992621b8424943ad96622a6c2ea8b09157e23440d187c486c324c41b043939536248456683f118b6317455f8b610ec218342fb43618332065c37084fd122e29f206fc0df124103ee49086290f1a01fe48b82b4801b248403f8923125200344d284fb125a140c0e5892d1262120c447803f0fce23340128031001205144a8874d1056235c25f810304120d8409589070ba203ec43f8205159e198c3b382fa86c324b44988103006200fc3f3816509b21e341c9813d0d4a081441841cb926212fc22c400d924601fc490800d0ee2072c18f83ac801b248449189291756121427f84fb125a24c42418d35007e345403f8aaf1982233461984bf0206116422b8c47004a1fbc0a28361075a0c7c095890f120e0c0429c80ff0e1209344bd868504462cd400684df126d0eb6498892d125212fc22c87ef090a115c27f84fb090600fc466850302ca1364249878d0726000435287f5097a02b41a78301040a2b6c3a68aed0eb6176c342887f10f61b9c2ca859f1482214c30886ab0a650d864118a9b0c5a14045988b3913622c742ea808b1876313c490820f130a2b844098a2312ee325c5c084fb0aea267429185910b3e233c561845d0e7617241798b69164e226c65186fd0dde262421883611a062d245448b0913c2276a1b0c39515d50c9e11e8c4714462da44df8abf0dee147461d8c4f159a1adc6518cb9131210c421c8981196a327c64684ed15110c5639e874115a909565b8878083632a6c2ea8921157e180a03fc92d0362140c49489230a0201fa09ec02704c2098c078820509e501fe24489311242248c01f84fd0412045412a845f08b600c459d83150496121c0138293109201fc0eb813d12850c5649884fd0412116c22f811509120c6c18a891706820d1c05486b113e60ee40bc84150f2509564988921089e0eec2268baf08be116c1b983ad15c61ed453e86290cfe0d8403b81d306820d1c161893f13e60ae412a832689e7221c53f830506421cb435f4499925a00fc1018b831316198a0d8c92309f6248c24c8a9b0c5a13d42808b311672248449681b1155e26c440b84f7192e24c46608c471a063454641820f1866208c2418d3516d224a447f8bab15c20ffc4098b1d09e2175437b866d0da630ec0e68ca3197226243688d1d0e2e2e0455f84f3164e2e545cb8a2f13c22a044b286ab0f0200144678195169101fe490814f030e1cb403d8b33011a03343c9807f037913ce59885d5157e13dc64b8c83186624b454d8b27146625144c08253085a1aec5448b0918b6317446881a312cd06c64988cc1153618b427a850116622ce427f8c471a063454490892d1906083c619882315ae205c2418d3509e622044e98b1d0baa2b142fa8929090a045427e8bab0b7a2b845b4866d102630ec0e684f117022afc5938c8b194a2d6437e840d13121b4468e8717155e06c4056858f09ae157c5618487063e133c4d5824d0e4a2594406840b1a4e14520d8cb8112422eac4118a9b0a022cc44408b1d0baa2afc301892d007e30cc281874d0a12092c2af885d159e1e3407880a90eb607dc0d8450991022c744e9887b10fe34d441185011662269427f8c471906137431a885b099e251c47088d909921bc453d85cb151212444c08253085a17145ca8b9713c21e8c355858889bb1d6c26e886e89e72cec6418921125a083c61984f512522eac316850116622ce44118ad7102e2c742ea8ac50bea2b8440984f1126213f45b482090b7a12142798115090634d401f8cc109fe311c6818d150a0615cc31a8131099e19b45c08abf187607345938c8b194a2d6437e840d13121b4468e87170a122a6c2808b310baa2afc490873d0a72317455789930c06233c54485148a132284284896902f202b439688971459145669684911039142608a84851242140c43b88a109ba25a40bc835503be1cb439d8b3313e513f6498837106e61362241c41906d50ff62418b0103610dae1b583fc89eb24b44cf445588aa2e22279c3750fde1a2a276cbab1465072e22981ca89bf061452943fd825e0ff226ec5030db2193c2a744d9890e1faa25fc373090e2b8a1dcc3b903de27cc22b44ab895615ac49144ab80221b3433e4495926a1fe451f815d12e9123e31a897486870d0c273447d959a25120a4c149191511e659c89b088bb04c41f441898a0619140c4851081172e04045445590462b12201c6350c950f6616f84b5147220f21dfcac5052106c649482b50d62043c0d8817c876f18d4292422f925208bc51c86ae87672b3444d43a9837611a45b74391815a19ea1b1c36313de268a1c2c24713dd0df6121878e86f7112421e85930e5a07f417b82ba869b24b4101820d0b9a0b6e4d1896d04d10aa647589d885232e045c48a49080508e6496820308c22e0c5ce872a841b080c230811283e701dc50641cd98761d620e5c4ff0271062e243849282e71db42b1416f840611842e681130721022e56289d680a704c44e24011924605bc3268355124624a4281801100a626d42ca808b126a))))) (q (q (q (ReplayFast.packedGroup 6 0x2da44bb8c4f06ca2b3444d8a8919462a7c37d86ef0dd21b4c6af8b49093e111c0b285ef1a4e098c1f383e3023d02560a780950c02057c125870f16460234187806b11a902560a7892d174a026408a872f02760d54576806f16460c0c050824304920c2c10c809514410f1e0fb846c82470ec45744077822a07540e981d7087a128c59e8123082a0cbc15b859b00fa01dc05e893b15c906464968929019e13dc6418a9b006a24cc0438d031242248c281820f09f606442238c3307f9064601a8d031266064466080cf09ee325c641820f1866208c3168b1d0c86205c3178b310baa2b142fa83bf102613c437b86d317022e2449184fb125204c468a8b69157e2e942fd8aa10a3a0f1a1feccc10c5a2c743218817104618bc59885d5158a17d468a8c97077e204c27886f70da60ff421083a7188e34945118aaf0e0a040465c8ca3039a146c2bc84278236067430643fd8c5e04c42888185154219b41e3c705039a1fb408042eb822a144426f83c685272b344e841919252248401f8115019e04c401a89330fde22fc4f48087087a2cf4074c29301d1048e28884351081040669a8d5f118a33044af40cf953618b458e8643102e208c3178b310baa2b142fa86370c6a00d449987ef117e27a40438d031a2a24c449089231a6a325c4ba88f10946127c2238bab02322b844948b810116048c3768aaf188e13ec4ee80cf03a62da40d88c3d0e3a25dc627889b19461bec377840d01ea0d3c29c8191049a088c39f8965135a0f2c62e80d5082a04046198a8905d618342158a9f084e10bc2778d1d0e2e094c660842c819f24b431b8635126200d449980870fde23c4494892312ea112408a8447026222fc4f489210a06033c4ce8091036a0c2407d88c9109203fc3b48ba51471033e0988635019e0d3a07ac575133a167c39d40cf92661c243f7803f0f362e9427d853914a6033c0c840359262248449180f5125200d43168b1d0c86205c41189231252025c2808b310baa2b142fa8c4701ea13dc64189310a06325c5d581190cda2b8437684f108ae1bdc6518cb9125a04c449088251a6a325c0f482a708c2266c6af8cc10dd20d4c5668c4f186630ea01ac6b9006a04b409583fd125900d6412803506ea079c153882087fb24841ae86a0873f248401f8a4d08de03ea01ac825143e14dc1538821114623b410c80d700ee2c1c1e5803506ee1cba113cca316b21ba20f8c2a710422bac1bb851883d32484153820306ba0acc41488a316da0c9c39480bd01f22b92071c92d054e080c5c188a316da038a07ac931124603d435c89290a0213fc0f8877511e20d442b9822703d2014a113c48b022a1ae40c1886f0db20e24193892c83e3248c494850101ea13fc35c8931161a079c113812b03e215d40568b0f021907c609681150a061d1c3ad859f133a0d4458784dd049624b40f8876307f9089e4948b0d03ce248c07a86b912620c9c49641e99182155418f8921125a0d7401f863d0d461cbc3fb81e901fa19bc113865304ee178c12588f910de224c479438984320f4c1e141839242092c56e892d03fe0c9a086c921125a00fc0b2876481eb23044988921124618d4098863711e22c3440c839f0aea26ac58784bb125203d408682230faa24b401f816504c1043608a87cb0a3226b408683cb083e03541c4818503061cb447789f8873f230431b863511e220645868519026224c4491892d1252045446088191242140c1ae803f064e075c39d87991286167c396899d011a1f0c587853d0d450c9e1ae82ef924200fc52686a300a9048e24586270246111c50041c39266080c2e683cf05ba070a0d4c353141506965cb86071729067600e801b1335052e0cd819d13b5046e0d281a913b5040e00980151335021e08d812f02362484006851305de2eac4b9813110462c7464b89351a6a357c54d892d1866083c01f8923155e1ae46608103188e140418a8b3107023174570814b0de6288c4df82fb15862c1461d8c4f159a226c65186fd010e21ac5c08acf05e60e5c4a74087988e2a6c5828c3b189e2b3464b8ae11446226c65186ef198234d437489af1512021a17dc58f0b2a1172177c1451269046e498811b164a220a08dc9211262046c1b6892c823724840068935124613fc22c811b0fd222fc0c6883705de2abc27b8c830a26325c316850116622ce441d8985170233044d28c471046357c69a8145163a30cc2ea820f077e2eac409808b09e230ec0e686f7189e328c65c898908620c9c496803f040620941dd8acf05f50c9e68186d1115a26044a28b6907250bbe3b9877511e20d3c32a411b924224c408d836d1259046e4968c330c5a2484491850116622ce441d88171046003449a8145163a175456285f505de2eac5708d5f188e330428983271a06083c69a84f71906325c27d881309e21bdc04586d31906325c68a8c3b039a313c6518cb90dd226244a286d1159a0e7c62d811b18b90c9e1078823028a34d427b8c83192e0a9c412899b0de60efc27886f71906325c6198a230a36328c3368cb918761ba4627847c85df248449882ef06da24b2177c00d126a11644ac8929124224c449185010ee61dd41a783810c5a1eec5988b391076205c37184ff11e2208c58e85d5077e104c5c08ac517121ae418f8513192e122c66084fb1abe34d418a892d18662d7c62e8813174a) (q (ReplayFast.packedGroup 6 0x4541e083c912d2088c012808d05c628b4037868f01ba0754068834707ba1ab43a7885b16fa196c12f8662804b248401f872d02a21444228809d00fa0c0c016803a8043248409889311252122c08a835d054e008405580a90d461eb407c8a4d03ce1f2c39481d7017a12d4181822d1652023434788d5068e0d040934021925224c431a8637198218bc11a8b31163a17544118913102e2b142fa83bf155e083c09884f7192e0084490803f04062b3c09882a70c6e18d4494848b022a00d43f782eb05f60f2c0f387cb0792088c02a86d9083e07543a78755115603445a683ba804300841ba835b1abe25d4641866d03d10086682830b083e330411a8b31163a2a6c2ea88231226205c56285f512422da41df803f152e0d7410183d7041e13dc6238d35192e079c02a8a2b175619b40ea83650dda277461e871d12ee313c37b889b0da6328c65c89890da222bc6af8461121e13640e1802500410c2e660823516622c7454d85d51046244c40b8ac50bea24845b483bf007e2a5c1ae83d7041e13dc2458115188e34d464b838914560cf45d586ed13ba0d9461e871d12ee313c37b889b0da6328c65c89890da222bc6af835b121e17bc26c87cb02ca0f445dc834106310bee153835b06f20dfc4ba872911450bae153820307160e1c39487e10c2909de3128a6c84e310e44b5420786e6121c103426d9266255439685850cb509560eb873b0ce208a432486e704ee0e3c47984af0bcd07c638a827483d324cc1eb8d051a6a07a207dc6cd00a6048c41280fb01ae07c210ac6cd00a60ee409141e98dda115c2788aba83bf34d46af8cc10dd10446490803f0e1e092c31486630c0204444ca41b597121ecc12a8ac4835318d452e4191987a313c35a4035924600d400886cd0ad619f20c4c08d05a9048e101856b0d9a247c5c68ba50f0622745a884d505760c0c234846501ae192403c80ff068e0d045cd40cf98762bbc4e84035924600d43128a6c818f189436585e10ffe24b2050c95303aa074c1a28aa7084a105c19784d505ae031c138806480ef08541814035925a02845d5862d163a190c40b8b6911fe2b84107882312461ae43178b310baa2dcc34e84e70dda033c64184f1192e13dc37b81d700a624c449485031a6a00d4681848b186630ec0e68ca31972103409189210142248c35c862f019e00d449980871262075c02989290a0601da091cd5f1702330455f89890da222b44c08353022a2c9c623842105da05e201ac921006a00fc3954035806a248c49080a1175618b458e8643102e2da447f8ae1041e208c35c862f166217545b9869d09ce1bb40678c8309e2325c27b86f71262075c02981d51252140c69a823d1982311c22b8ca3197226242188123186630ea091cc4f031233041258d35192e20941538123054e27d445f881501c619241ca807d0e5223b2091c0f5133634146af8122831324cc681808709161b44619818900a600c40b284a30f32043c1bd817c8313357c4568b8113022afc1f8835282472b3436881a90fc903d64878164819f248c49080a10d7218dc31a81d700a624c401a89290ff2140c478897501ea0d3c29c8999011224ca050c921007e24c401a87f90a06033c4f7878d014204ac1e381828143048c01a89310ff2033c4f789231242140c0508933117e00fc3fc84fb0ae626ec4a6870f01fe113a0c1c03f10d62b3a091c931006a033c091812b0ff2248428189ef0f1a00fc4358acf078d057e39787950a61055e490803f03f203f43518652824700d446087f9019e27bc4918921007e13ec4358acf0e5e1c3c07f832116c903ee01f85c08143248401f8a47143e055c57580a10c52228c3c68377122211b2074c14f030e248454b870f16460234471830f05a9033e0988923126200d44948921007e1fe42818115091613ec06781231266021c07d879d10560c84315844701d103ee28189310262033c0918933010e22fc01a8921007e1fe43cd820501f600fc3cd8205062226ea07dc0cf09ee325c641820f104618b458e8643102e18bc59885d5158a17d44988929077e140c0988123126630cc40984f10dee340c5c0866d039a328c65c840d18762eac0438d3516d22afc0af8921007e11bc098843d088e2e9407d8b1901ee21220afcd5f19821ffc4c48c470da22c9c50488ac8247248401f835d148e2bac0f486a306ee0e7a067c931006a248c49484fb0916045431b81310c6a248401f87f9118229844788555106e20ac067848b064e0d6c0c1821903fe0f4c4d389ec819f24cc3cd8087040a1c2c384844904da0d3c0c480951326024418281b50bbe1a9c30d40a18f22053a01ac923006a1894536409591e2267201ac9311242248c2818d35163a00d44998d03117e1fbc04389e9012a24b406784f7192e320c54d862d163a190c40b88230c5e2cc42ea8ac50bea24840c88bab15c2046433686ed09e21bdc0ea81d3126204c401a89330fde22fc4f480871a06248c28184fb125201dc0508c3307f9028666084f70c5e04c468a8c9708ae328c65c840d13121b4468e871702023494693855d07c60bac20f8122812b1ae45af872f125a140418a838118ba24a404a812d02560bec5d58ac315c202843008acf078d0286490892d041e30cc40981151662208c68a8a9b192e04ec1aa81df15da2abc66087ff14c62c146238c3b13ba) (ReplayFast.packedGroup 6 0x248c31a862f0c6e04c401080cb0fde00ec36c8073030a0604396860b043207f41258a8f0cc603442ac875280e701cc58e89130f7618bc11a88170dc6208c59880cb0baa2b142fa8129126600d44948923126218d431b8131004222fc3f7803b18661bac36c8d030ad61b343cc84f71a2a311c64b87490d7e054449c8451144a283c3b5891d00fa14a43798c830a7213c41df86f71446146c6518cb9081a1c14080819501a20b0c3a9896704c61b841d54195832a0b7c36c8933117e248c2b589290d9a1e6410286470456255412b8305000628e40b084470d310656159843d0d3101ce58e89130f7618bc11a88170dc6208c59880cb0baa2b142fa8129126600d449489230c6a18dc0988021117e1fbc01d8c330dd61b64681856b0d9a1e6427b8d15188e325c0f786bf02a224e42288a25141e1dac48e807d0a520cec3798c8316ae0adc29c820503fa13c41df87bd0c8e1bdc511822b12aa095c1528b350a36151c42a80031946215c1818cb90aa603dc2068705020210f4220838d00e60c4c15a416189160f2c16388d4807715ac366879909160454459817b00761cb401b81431192247c047873112e904a649180210ad624a43668799026218bc498848b022a009407d81ef019e00ae20a841f040600ac01b853701ba22740b08219076a0c0c52a8129038e0cca0b0c48b05a6023c58340dd84060b745c684b50252071c0938159140613e448140cf8c5e04c449180210ad61b343cc82030cc6033c44e80dc81f7122c396816103ce23241af808f15961eb206ec151100e171c23482ba819f28a43a485b08197248c010856b12521b343cc89310916045401a802d011a0b8c4fc868f044603441a383410d9a032c171884500f6227433880a6819701ec171803f0262032c49987ef05c6211403d8019007e1b3431b8635030e027410280b70e9e216c29380ff0e5e029c46a8159024e2cb2065c939014e247205bc24b1392217413187510f4e166204ec2bd057227cc4ba4093958a18dc31a8d35192e357c4ba8c8309e20a445d58a230116033a02bc5b30a76169a016c03f124600842b589290d9a1e64098862f0c6a122c08a803500ae00fc49180210ad624a43668799026218bc2458115004a107c20a802d03ce0dd44918931004204c401f8929022a122c317856b0d9a1e64012841f082a00b401a82df113a211431b863501261b6401f8203159e04c431b863505d60bec1e583bb1429024e10089750ca2095407d405780761b6420f841500ae005c00e821903fa2a3c567866301a227f202bc9330fde22fc01f856b0d9a1cb40a8814f12721afc228867d14262474294833b0a7208143de86470456255412b8b35054a000c42a822f0bd6216201dc17b01621cb2016c2a70e5a20840a885c7019500961c48b3e80432c74489862f046a205c5988931104613dc494848b1a2a00d464b89211536083c01f85d5158a17d40108d03004a2abc5d58ae1005a234404682e313f22c14347821f0dda03441a38341198224843518c47163a244c3178235102e208c5988a9b0baa2b142fa8ae1155e234458289dd015a04c408a8a9716d20d9461e871d12ee313c44d86f719461b4c65c89890da2347438b803b03ae0754116857f0a7a040201dc72f01be024c202402d804a248401f8931125200b410c82df01e20c3416b402d963a244c3178235102e208c5988a9b0baa2b142fa8921004a2eac5708c47004224cc098803f1866288c1078813155e22fc68184f71a2a34d464b872d029e1afc05b8b690cda28945078ac1170230ec4df86d5032a313c59386f7191a226c6528b59081a33045a44025805a18bc11a8b31163a2a6c2ea88231226205c56285f516d20efc0108d03124200fc1078131126213dc68a8c471252325c54b802511a22a0404682e3145a01bc3478aaf01ba07541a3833d0daa15fc5d586ed13ba28cc61e871d12ee313c44d86f7194632e42068705040e0402012c02d0c5e08d45988b1d153617544118913102e2b142fa8b69077e008449987ef1a06248410786370c6a24c427b89291a2a311c64b8025074e30cc692881314462abc660820712ea320c27886f70da61c140808cb91946073428d805506790096490803f026200b401089330fde22fc68186370c5e18d449889231252122c08a8d351982081c6af8975190602c411a8b31163a17544118913102e2b142fa8b69077e248401f820f188e325c39680250d7e34945d5866d155e283c37689dd170213c401d89d080ab068c507403b83620642016c02112661fbc45f8921007e04c431a89231252122c08a802d04961ccc42e8acf01e211c44d5820503ae1e6429387c3140d00b601089330fde22fc4988929006a00b436c803b011a0b8c4fc868f04462c4a01dc021126600d44948931117e1fbc01686d9124200fc098848b00aa18bc11a8b31163a17544118913102e2b142fa83bf188e00844998035125224c445f87ef005a30cc5118921041e204c36c89231982340c01f8131091634d464b820503fa1cb40a8893712721afc3368647144a283c61d895504ae26fc62783cb166a2b341118003039e274418180d11abe03dc01d40558cc601540c081510d7e25244b38a1480ab248401f848b0ab21ab43aa80d104462c84547893900ae23d201dc1650d0100b6490803f02622a5c499862f0916))) (q (ReplayFast.packedGroup 6 0x5940dc813d04c626ec224877703ee0c72049c92d007e024c0c2872d03fa198c14a80eb005612ca049c031125a24cc45f803f126e24e422886bf0f3215b403e89ff000604f45b281650dc2198c0878a7f11f502265a98b1681032d4c4e682d480372484010804f004e008401a89290ff2223c490801b007624c2027c24b170500ee1538825125a038c5c1803b01ae090c12484b30eaa03441118a8f144203e4394403b925a0eea016c4b30eaa0344563401b80422484498801b026204ac013824b125a2b7401f89230d72055c397401b924224c44948021005a006c046804f04961cd456e892d03f20bbc49186b90c6a00ec530404f925200b404680211262125401dc90f0062006c490892d02ca00fc56e81f905de1a8c0eb87c10f3216740cc844914f900b649082a712622304012824b0e662b7449681ff007e208439689230d72201c296834e804b0084494888f12fa057424a890f125a02240b2803f04c603c45a04021804224b2011c37f108d008649180210c4a29b2010c9231252122c08a893101022c744898823124613dc494848b022a311c69a8c970c5e2cc411a881700421b342b5879900462a0404682e3155e19dc6608ac5175604642fa8b690cda2b845c0859300ce029c46a8abf0dda05645968a33190611040c884f108ae357c1a986f7044d008e0108923125200d40128023008a1cb2011c02d007604c43178923004215ac49486cd0f3207bc011848b022a024c01e804b009e02cc01180ae81270094499862f124600840988c33188e08d45988b1d155e19dc4118913102e2b142fa85bb005a2a641df8a230f761b8c3758813117e340c27b8d151a6a325c35f8451144a283c29a8b690cda26fc6418bab06ca1bdc28d8191151233041584081810228c40414081925228c40404083924200fc35c807b00de0334056875b1305020624589210d7202044b9872d010607f4088408392660d7452686a30105020649086b9007e020405580a9029e04ac1e388dd1375020e39689730916045407d83888103248401f846f029e04b409583c711ba26ea022c48b002e007410c82df038e00ae0688a8e804b00ec49180210ad624a43668799026218bc498848b022a080c030802506ea1fbc0f383a10e5a0c0c0f78729008a03e4533402589ee325c6238021124618bc5988b1d12522abc33b823510462eac045802d153216ec5c082f3187a313c30e8913102e23fc14889dd0322226c6518cb902321bb44bb86f70c6e18d424580250e5a0f344ba835303bd00964948115091618bc0988923004215ac3668799004a07bc01580ce807700d401d82e3125224c44fc8223011a1a3c06880730c5e08d45988b1d01962a642ea88231226205c56285f5004200641df87bb0dc6104c55789230b7604542b586cd0f322da419e86ed043e04c431b8635188e02044998d03117e024c01a8929124624c431a862f0c6e04c4010803b05c627e4111808d0d1e03440398081188e08d45988b1d01962a642ea88231226205c56285f509160efc55785bb022a15ac366879916d20cf44ee87bb0dc6104c3768341068e087c27b8d35192e061c041809d006e04fc12e89bf18661bdc61d8c4f159a226c6518cb901460454424876313e60ad40de843f1659028e6af897506a6278a04ec933117e01cc171808d064200642b586cd0f3204c42458115040a02dc3a7888910b62df43d3890d04ca03fc2a383050e5e074403388d5024e161c15b409382f61b641d8874f1a4a30cc29c8cc1061214a45db89b708a223ac07f80370126212415a40838ad61b343cc809d00cd020608a856b0d9a1e6400c82e3011a1a3c06889f90446080c44e808104060b8c046868f06820d1c2b586cd0f32122c08a809d00cd02060bd86d9076a0ec43a787510746092c114859904d101ce43088690e9d00ee0658923004215ac09886370c5e18d4494812912661fbc01d807301021cb40a181fd039e247a040c129126601cc01e89e5006e008458e89130f7618bc11a88170dc6208c59880cb0baa2b142fa80351252248c49886350c6e04c43f7803b18661bac681856b0d9a1e64245811503de020401b803d163a244c3dd862f046a205c37188231662175456285f518661bac3f788bf124600842b589290d9a1e6431b8635126213dc68a8c9701060efc4098101058612d424580a308961cc41ec81c30cd5028e16182bf091604541be82c10ec6028c0de410192ea320c66084f10dee1b4c38281011972328c33681cc810700f425a82e105ba04c43178923004215ac49486cd0f3207bc01b8b1d12261eec11a88170dc6208c59885d5158a17d43758415083e18dc31a893109ee34546238c9719821a64340824304b2316c3798083076a0ec41df8a23137e1bdc369870502aa2ee40df816082ab25d40ca81008107122c510804b01ee013c0a98849095a05542544081833e034402583bf009a204c04181c7060602043f789230ad624a43668799188e252c12e816d1982024a040c08102da087c1b8837c810325d450282b91472020446a41cf91e203520b6c76302da0b241d5416d8ec6122c08a82d3011e1e544b0816c838f24cc45f86cd000a23240fe80910676169c2da84cc833f0b5c347821f04320ed41d8808f06060ad407b8107033e10ca0e1c07d0ce10656641840e80e704a449980351252) (q (ReplayFast.packedGroup 6 0x18bc5768318803f10840bd81750d6209f44a585ec803b248436688f70ad6014c20d8ba302ee2a2c1418914803702b418c40098012189453689228013006c366800900a6248a004c01b003e1ccc49180090a520d3c5184009803a340c00f8cc109ee325c4948021003600941258933125a248c2b5800919062c7454c86431046244c40b88f71662175456285f5117e106c1df8c33188e2abc2dd857908ae328c65c89890da230ec62787bb0dc61bac40984f10dee1b4c3668d350056023c0468271192e00dc12885b3141e2b341a98981115a357c49d807500fd00ae01e892900361b3400e8933117e122c491856b0836028c494801d1266007c00d8923007a092c45f848b096a0b4c2b5841b0d9a24643388a3911a900164968303000a07f42a382690b4e03ac01540098ff224cc45f856b0012155446b802d0c421f1c3c387c90d9213a4226403d8036008400e8933125a007c399824b117e000c01e852f0a522ed42ed8b65069500f600e801f003624cc49686cd117e00f4009824b04e100b649985b30b6a16e42db879d0ab5007e010801d126624b445f89290916009400d86cd111e1fe401a8b8f13ea25f43de887f124615ac20d801f005a223c496897d0006061401e893908a21afc5b2852900e229ac5da402d805a0c8c0c08a8b01261d3c06883bd05a20b6404882e50096223c2cb867c80971f3c2b58009126624b445f86cd0ff207142d685290dba2ed445e83f509c608c419486670e0100b62b5892d096a0224048808d060627fc00281fd00fa08a42a3820b038a169c33180d1118d007e2b589f510fe1fe43de88bf0d9a14d42aa8505092e1f1c36484e2803b009400d86cd0042223c3fc8929006a007c016824b126224b44d1875f040609a413080b50836248c47b81230286020403c8019003a042430c8a8b0096048402682a312ce0a8416e8341033d01e62c6846901ae080c25a88ed067608a41288547000a29e418180d100f102062d9852f16fd00b601089231262006c2b58009003e009436687f9006a24b41018081005a11a445d88b909620aec2c6807d14520c8c128889f03e2151a016c0350042248c498801b0ad624b4040801f004a1fe40918b1d12261eec54c8643102e1b8c4118b8f1662175456285f518661bac494841b0b7600b46af888f13ea320c27b86cd188e34d464b8bad031a0efc660881309e21bdc04d808d155e15e461d8457189e328c65c898908620274191818101fa2a2c0a88211012609d4052841f082a037444e40a5838a0ab4282409d8406325c25a899b06762b34324835301a6049204dc089145212d401b81090c32028c0d9804b00fa0294026890303b6119c0ec40938ad61b3438a871b0a8e1f5c29481c4810324b4101888f13461ca40388243049203e43aa82b50e360c243eb40718d8a24b2016c021003e24a401a8489121e11844988071117e223c4968203057602044968203007a268c33188dd053e023c0164081940612d2038c92d0042248c498801b0062106c230801f0d9a223c3fc820312060aec10a807d0e921144324803d028e2c5425a87970732112c4b0403b8dc20cda00fc021004a006c36687f9118214d42aa88df11ae007c125892d1246080c2b5872b16fe07ac2f682110b6a16e426587870f921e143b384cd0e2a143200fc0210ff223044948bad0036171c4988535111e2e3c4be815d092a23c40188461083624b41018729134e2a2c30a801f0d9a223c58a876a803f007c1cd808d00e2112c0db401f921e24b4394803b0e5a0c0c0a8833502121864545801f147206e406a81f90ec500ee49681ff0fbe045c08280ef0bda2a1c1694025804224a401a8025009e0202012c021111e24a401a848b013a00d44948021003600944998931117e248c01d856b00121fe445f89f516be122c0ae888f12fa21ac29a8555092a23c422888d713321d243a688fd001e1f3c0488b530e9d00ee2b5800913ea2d7c447897d012618e40c688d700760c8c0c086bf0e9a23f43e78581096500ee499892d0d9a00ec00b82df03fa27fc19d89b701fe053201dc933117e1cb418182ab0d7e114400185290f3a026c5da40258042223c3fc8929006a009401d89308147007408481b3147219c2012c01b004212540188931111e25f43fc88c10aaa235c29a86cd054e009449183210e9a19c4114876b14761abc58a838f0bd21aca00dc021124224b401f801b025a04c409581831262248c35c83c680372484010801b125200d4051808184961fe449988bf125a00fc245888f159e098c1028887015e006404682e30b320202057c92d007e2b3c102824b01e21c3c3968939121a217435c892281470084494848b111e00d404e8921003624cc49880a30042223c00d8933125a05744be88bf124200fc494848b006a1254478803113321f5c29687cd08a202443a480888147320c58e89130c86205c41180210ff22e3c59885d5158a17d4447892d12fa13dc01f820f186622fc6818c47125200d464b80930c7206341df8cc11026288c27886f70da6028c0c082ab08a207945da882b0135028e6af8c83171e13dc6198d03188e34d464b899b0a36328c65c89890da222b44c08353159a313c3368c3a813b02341718088813708c43234093926622fc24587f91246223c496803f0062024c0848181055624dc04d80f70f32) (ReplayFast.packedGroup 6 0xa3c49883451982325c0158c4f155e2b34179802d1512328c54f8b690dde260434183ae806f04c433d402b82a200dc334881b050200aa049c92d088617b40ff8303051901d60c28074811f0d141278a20811324b4221803f0e5a2c7c36c823f04c501ae046806b0f7101d61738556807b325c37b84f6805b1adc143889a805709fc0bc40218fce1772001c0030c4a26344914005926a0d840e54003800613dc64b8c8300ea248c1ea8119005a30cc5d58b1d122608d44c28ae1102613c437b8c4714462cc45c08d03104600246b08d3519821b4c55786770116022461d89890da222b44c08353164e2da455f4003805a30cc03a8b1d1226208c5d58009188e358469a892307aa16ec5988235023226146608ae11026288c0478c33188e2eac58e891300ea248c1ea8235130a2b84511811910262e045988823192e00f45578c3b0cee313c4bb8b6900062afc37d8b271136328a001c02100ea00b449989231982311c6198009126a2eac1ea8b31046a00f461d8c4f163a24a44988aaf0cee244c4c28ae114462e042b588cd0a6a1f9c36688230912358469a8c9716d21f6c55f8b271136328c4178093049614e45b38bb70d9219f4199885d0dce00441b387070056000c0a58a89146628bc5408679000a02444644093926624b401f8c330fce223c4948c4715aa04c404981a10006052c5448a33145e19e40fe82190cc61ddc5474093807e24cc4668093126623340818185151224e4519847512c9024e2fd8a331512316c62e825f0c91023e2ea808b187625dc6278a9917022cc44118c97155e2aa41798b271136328c37d882f1512046c0a5896516d22c22044c82316d22e046238c9701162afc61d8b27189e226c65186ee8057311c18289650d5228cc0154021804213dc64b8c83175601d449183d5166208d401e8119163a244c4c28ae10dda13c437b8aaf0cee2e040168d031266330427b8c971906115c6518cb9081a34540048823188e358469a86e913120d4c36881911a3a1c5c4628d2d1a4a349c42883e50cf228cc5b48abe804324b46238bab163a244c03a80091252248c1ea8235130a2b844118b31155e19dc04589dd02321bb469a8d61005a33045c084f716d22afc6198020807b208c58e803c8043345464b8c3b12ee1bdc0108d031266325c5198b27172a2e5c0d28a2f15021aac4758a2513a100d656681910236067401a4075955e01d2040c921125a00fc3f38131025a04ac4f789bb0d720f1a03ac02d126601d44918025166213dc64b892d041e30cc5d58b1d1046012c5708813188e288c2ea8009125219b461d89770dee313c5b48cc11ac234d404088d10346283c566889b194620bc0388b808103311c6278b69166230cc4968a9b10462c7449480091ac234d464b8609164e226c651882f00e22e02012c0250b06174c2ba853880f30dcc0834075925a248427b8b1d104600b449980091246012c48987bb0c86205c3718bab15c2104c6818d611a6a00fc5b48aaf198201e40048aaf124600b44118c471ac201d203cc079166218bc44a858315aa02b4125807f8d7211c203ccc831536190c5b98d15188e325c2ea83430dda115c2788ca30dee32e436989890dd21b441a98d1d03221c5c1b288c511a2068c51e40778c5e225456a407599822c7454d864316d2248401f84f71266012c48987bb102e1b8c5d58ae10826345469a8c971866204c51180750c5e2254372858315aa02b42ba85391592100c157863a80eb2cc42ea866d1876313c4bb86f700ea0d9401040759a0624cc64b88d10346289450782928043340c3698c3b189e325c0c8889b1946253c68189330206052c550802080e32cc462381b115120674032cc4715120eb408d8678809b2a6c4908191159a109c179404b9226190c40b88fe807b022c5578676805b00b449640358c1a0d92016c931005a09243af402d925224c40048935121e080c49a835b09860664533402b94f62a22012ca3f0c5e1ea43fd89a0804317e44b1401f9366106a00ec44300ca0c0a00dc03f03f20982004c9290916248c498800900361b3402988f7125215ac20d82ed022a162a00dc921001200b44948009003a1fe449189311242007c0108345006a24a4004801d0ff224c4490801f004218bc0988025124224c400483450262006c49885ab0011006e00d8799125a00fc49b4025975200945d680d7117e2cf4499802b00ed00d643586b9049624b418c8add007e02a40fb86b1029d00b60a28499126500ae0508a1e804b2ea44988345086e2a9c01c8425082e09ec13f806505ae038419781d5029d008617681850302035c59e8076803f00240638929001200744988921003e1fe44608bad005a00744948009124624c41a28921004202b40188bc5092900863fc88c10aaa2eb400f88d711be00d4496803f00420094048802b0ae61cdc5df818310fe21ec39785a7040a16fc1c18646805b0084499402b8c6a18dc478809515f206a2012c92d007e0d14168827304c50086496803f049e0d141318add023a09ec13981f913d6059c510812b054d007e0048931047a24b200ec00912521084110811509160f0c491801d001224a449180971266122c08a82210842189c01a8931068a093c17686df011e2f0c00d801f06aa1cec1aa808f06ea160c31187470e861d2c0bc887704fa032200fc01f0dca)))) (q (q (ReplayFast.packedGroup 6 0x19f429c871900221d3a004cc471876313c48981ad102e208c5988677158a17d45708c8308ae345454d804d16d2322c0388ca516b2124437e8989081a26043688d091a3a346438b8d2f04a6173c26983ed156e16846948d251a4e209c1f2885107ce002433c82f511d60bf2032cc4710462cc433b81ad011630ec6278913102e2b142fa8ae11906115c5c0820f102613c408a80030142144c2428d151a6a1c9c2f7896903ba007c0048a9b009a0bcc5b48c8b00ca32945ac84910dfa262420689810da2342468e8d190e2e34bc12985cf09a60fb455b85a11a52349c413857f10a20f9c46186790139021e61d8b1d12262abc0d68817104619dc56285f515c2320c22b820f102613c46818c471982028469a8d6109ee2da437c8abf164e322c6528b590ffa1ba46928d27104e12441f2885107ce0aa2035c92d170607cc0b7824311ba1ac442540059262000c28980a7125a24a427e8005016a02a405580ad014a01ac48b89310006144c053892d125213f42428005124602d405480ab015a029403585f30fa6045404383ef007e1fac3b186b1063e082422d80af0a7215142d282cd0af502be0018513124602bc05940b78db20fe2035c0030a2624c449185830fa612145aa8115010e0fbc01f824b04861b840b286b10412101418f87ab08b603fc05785ef135a25a4035822306aa007c3ad874f0e76063c42d80df04d90296496890f014a2e0a05ac9290006144c498892d09fa029c4918005010e0fbc01f867f0abe135c370816504120c7c095845b015e02ce16589ac815f02843de80030fa61b6420a841f114218043a7887f0c6e1c6454b84cf135624fc4a3874d064a1322002c0051259029e05085dc814b090c0f98a7c81471b9c33e40a19262028449640878956021a050c0030906144a006c4ab0019002600483db01c9027617a82fc81371cc410e82b4812b24a4496823b04ce1d8c08540938752196a047c491194a2d644c0842f0dfa11fa046c369126501d62b7816a80d724a424281150ec62a94393810b0e62016c07640439252065c2c98042808f24b44fd404596622c241798b95172e069454486ab13b500ae39881f70a7e00ac3b08268807b10840238aa703560d5422e4037809206aa019c77108a60d3c5b3402b90221d5c111888a8033272c49a400380060ffc491400981ca0f8407340038032248c0018009125200f4498807500d622fc097848b125a2d1c214803f0056091c1028263008a00cc01b89c50fde0fdc433886d10be256c293822304be289a022c931000624b42418247001200ac01f892300d624a424580190c3e1dd4022407594a2122c110862706de023a035c933007a24a4001848b06b2255c1e881150f9604bc0048931026624b401f802b152e12942508991127d00f601e83ff124500f64988009000604bc01e836d125900f6491803d000604bc00c80750fd222fc0048b4f146a20ac4968429040a2df4323885f0d72253201ec0031252002401e806b0066248a03ac0750c4a29b44914075926601ac0018929007a00244918033825e0a9c019406b800624a42458019001224b401f89231262120c12387f9150a292c36b80458ee60d3c01b89c4807b0d64245821907a61a6a01bc0030942129409781d70d9a03a2015c12f06da24c200cc935000624b420c836b1261004e34882348013248c1ff8921124615ac00180090d9a04bc0098529125a18c433e8355002224a418b848b022a1d2401b8003025e248c49086cd001215ac498892d125218c433e8355062e120c4748019005500de4998037008a1cb201bc067014e277a009c921124615ac366867b069e24c4001892d001205a41a88171090624a408a848b025e2484491856b08321b34318867b0cfa007c4ba80110a2e00bc0bd8013096a00ac4998693046608dc43380450e9e1cb40688188805724b40018247025e248448d81430245006633d88e90c6e123a009c345083a2ea455e40099262000c49a84831259000e0018625131a248a001c009126a24c4001834512521224015808d0f62004c127876300d5004e0048935000624c41a2892d047a01e449483490056122400980190aae0ba417889a9011a1ec44f5892312421b342b5806b033219f43b186b10dca012413f85108057002449a800312620d14496823d124624a4244802b049e1ffc01f80ad0152160c01e892d001224d400187ff015a248c2c18929025600da01ecaab007a11741aa805303ae098c0af872f04f609f40d3813a807b000c4948009126a24c41a48345125a08f403c87ff0d46086c16b82e7015a248c2c1803f007a2ea41aa867d126d00f603a892c8057248c49086cd005618bc260402b924624843668053005633045d58b1d12262a643218923124226145708823166217540458c3308ee204c61d88a712ee00f45c085bb001224d4001892d1252358469a8c97006e01d41918a2f155e1e940168ca3105e2da4584407592620d1411e80790692122403a84210442144440d81670092036444240799262127c18d403792620d142448197084208841b9807914ea2a9c48a402b924624842dd856b0d9a2a644988003125a08f46198bab012600ac3178bc6805724a400489350006358469a8037163a244c321898515c2208c59885d5011611dc4098c3b114e25dc01e80fd03020424517890f1702) (q (ReplayFast.packedGroup 6 0x24c10280ff04d20acc17c815304f227cc251831a8087001c01a86cd0bc100d6004824b126200341a28680801324b400180a1000a001c4988035001a1f9c43885130152010c062823d007e293c18d807904c6053c2518289001100d63ff800d8006144c00386cd000a1f9c447871f125a00d405680bf124628343e9800d0e662d9c33e885d069e00442a280570ea207843ce81bb0126096c2ef853e801b24c401a8923000e031405080050fce1774496803f00061c7c447851315aa2c2c5138131001a053c24f84a30622002414c8262806b00143f380030e3e223c00386cd006a092c399804f0d2a1a04491856b16ce19f442e834f00221514294875100ae169c0f0879d0376081412d84cd000611a416282ba806b0014001888f000e248c2558b0a804b100456b40079262009412780070496000c2898929124600d44408b5f10ba24040788263125a07dc3b1804d015202b435186b10b060fa40878a9706aa2ea4034808900f6164c06681d5051501364968025127900d64918931004a093c003824b0006028428980050fce013401a80a9015a223c3a287430e661cd456d85450b4a0d54210892d007e08ec3588094809b2244317887480971b2c31289c4806b24c4003802504960d143404025800e092c00180a10a2624c449480050fce223c3998735125a00fc012801b124600d4466877103920d3c56485db10ca08144168684806b001c0508931004a248c0018513125200143f385dd015a092c055892d007e020401a885d13761ae43ad81f7078e1c3c3b1810f0912164a01ac0a1000a1f9c2ee8b1d004a248c05685831662175433680030142001400387350fce15cc31a81af1ac2311c0508005186630ec6278c830006144c49889291756208c01289230fce177458e804b15c2115c496820f102613c405685831662001c125801b1a062abc6608d35170201346458ca516b21bf44c4840d16d21b4403888a9115900960508005125a00fc00387330e6a223c0018513126224a43f385dd004a2334491877103920d3c564831f0bb6219435c8205021a20b43cd4025814200143f385dd125a00fc003824b1246009442e807e804b311c05080051866000c49487e70bba2c7454d8923004a2cc42ea8643125a2da43368c3b189e320c5d5862d102e23fc5708457041e204c2788007049600fc3958d030e6a33044118d350ae618d40d78d61155e00d46458ca516b21bf44c4840d0da222b44c0849100e22e02003c00500060284003860f12461dc41a7888f15a9006e496890f00361a8a003c0071259010e35881f71201001e05080050fce2e3c4988007047a00fc49180030a2624a40408a4f063601e413184a304fa09ec14480090a21001e66089311252248c002800306ae0284447892d1616144c0068aaf1906083c6198bab10461f9c43b8881163a012c570881309e2058c51f81af1ac2127c251806b1a062cc42ea8c471a6a2da43368c3b08ae313c5c080710726323404740058006001c002845312461dc41a785710fb60c02003c92d000a24a449180030142114c3b8834f0a2624c408a8485119a00fc021824b13921cd429c8adb1592152c18f89e70bb621fc43d82050d722714131872f0d8e0e5c3cd8065093e128c04280ad0f6a1a8c576875b01821b9c1e28949109e0f8c4a0811f064a03341ee89a900fa019c00389550d5619ba042c03f08e1019600280030142114c02189230ee214e401f834f0d722724564893104960c7c24980ab078d010e00180a10a260014229892912461dc4498834f15aa010c05580ad0f6a0fa44458355010d010e49880030142144c00284531252248c3b8834f007e010c1aa83e90aee26ac042831f0d72059423840439262000c050851300ca0014229892912461dc403b834f15aa0454242804302ca1a0416682cb075611144454087859e087c3b183aa80cb000c0508513000a114c49489230ee224c403b834f15aa04542428065015a1ed41f48355008612f4351406581420014001845312461dc41a786010a2624a401f8931022a12144668065028a1ae43fb806f01621cb4228812b03150196001851312620192042c5c30bb9019649483f30dc2072a011c4f10df100660e98a62800b24c404280051252000c0328512800b021449180ad1702160c00280a51662021c4964005925204540018513090a24c404280ad000a1fbc4e98375121e118402780190d460c444bf81fb03ea02ec15981130e5a02f40a786330846008c3974085800a0dd404286271251021649680051252248c3f987f11356160c5988b81010a0274043cc33000a1fbc5b48823155e102459c8ad716e62eac58e86770686021a04ec6250cc1021649883750006144c487880b1012118450681f30b9a080c03e83a515fe021404e40a58c4a198204ec5410c9101963da8626800b24b400185131262001411e803f125201943da89bd04e6098a032c03f0f15002617f89f305ed001649880a10bba24b401f8923000a18bc30281410be202b403f40058142000c28980050bba2c744898aaf035a205c49187d31262127c251806b1a0624b41078c3312522eac6608c83104634d45988677158a17d4570881309e22e0404580091262000c289812d025605944dd81f70ec61ac435186968013021c223844900ca1b6400486cd09b628c42b58635069e) (ReplayFast.packedGroup 6 0x1cc403086808053115c05986d30e0a00cc2038027014a28dc4c480811866052200cc929124a003c2428009154a1a2c1b98028801324ac49089270d9a248c2b58929124a0454007848509b6106c518805f0cfa27041a78011099e014c004844b088200dc3e984530a721c643ea874f022602da004c7ef1256249c49086cd124615ac02f89c1099e016c49284db14620d3c33e801100320024494841b117e04540078485154a02443e98539049a195c20287bd128223f42da84cd0afa0caa049c4f7012500a605a82cd160200a205ac2cd11b500de36681970332025c01b409f804a115204dc09f01360fb2059c4f70045010655a802701020102016c6d3131200b2026c98901060132058c705156a00cc055c0810155013657b871100660fb401380a5009a013a055c98901560fb2020c95d014900b651b803b005a029402040af92462484495862f0d8102ae51b80a5004d02a649680f902ad029e439840908f1013e697804e805b34b401640a59a5a013a051cc3d114d027e69a8ab8806734d4019409b9a6a1762049c6f50df1001e00385f4811b2b142fa4085810a24aa025c88f009501fe34f808c80e701fc039407d813e24b202fc07d125500f6209803c80b722dc46c88b480b3129c495862513ce17743f88afc801f249c007892b124223dc491400f926a248404d892309b6003c4e08350801f2494051892d00b224d404d892b124624c449086cd0a1e24cc10185af001e12c407c88dd00be016c1d54059924224ac36689230ad619ec496892112561b3449a892500a6026c26d80a31266080c49480930c6a18dc1a78351170e133c54285af1406003c02c87d30a721c644448b5b04d101661018925022a162c09f805904d5028e289809a808f08f402340a19a4a349c41388510a7d027e124875e808f2bec0238a72804b009402b409d9a4a349c32e83e50139026e4908923125615ac04d8ab3124d0276428867900c9026e49589250006249a04bc355136619f2046c9251662023204aca2f142100de49280370135024e4d98798811f22fc03e892e809b0f5c026408d904625ba044c007171100be4928421005e027c29b8216810f17f451940858ee20d3c4e240838d7a12da040c4f702b501fe03c899680fb18d433d407b8c6e0eda01ac33f006901ce54c8073124101a654c892112462abc03440799532271c490407392462abc2dd8a7080e3311c5708a2308ae146c50881a511d501ae0c88c8a80d316ec20540659866102a02bc62d0c2d01461ce88fe809f34d42e7404d9a06207a025c6d9112a1c9a021c115090a17bc4b48a428083009c1f640259046009201ccd09007100f6619881280771b4438640398da2347a01ac7bb0dc5002e00586e280673584390402d9ac21b3a013cd610d85007e01d892c803b00f4492401b880624aa00cc0a31255005e025892a8027004c495401583562492007c8bf0a990026364892a800f190c3d94005926200144998003000e24d400487f90aa2142c3bc834f001e1fe41b1400f8006001c49a80090ff2273c0028933170a003c0278027054e00d2007c04b1245002649480051266025c003893512460054001898f0ede12e4542800f0012040c3168929000a24cc586848d1006005c69a87031702208c62383d71abe33046828bab07fe00342c18507163a205c47f8b31125a30cc57085d5144600cc5b48c3b155e2afc0388b27191a00b43fe4009925a0014499892912460054003893500061dbc25c8a85161a263c24688030ee22c44020834f0d722c3c183893107fe271439780f901fa045404182030efa002200bc0030ee214e4431895b04461f72004c00906050056496801d007206140028933125204544918203002a1b3400f88f700a605f40288662802b001c49a892300321c0c002893316d22a6c316833f190600740818c47041e1bcc2788015002e039401c818510460f5c6af8cc11a0a2eac1ff800d0b062c7447f8b310baa2b843368457155e0d940c88c8b0ffa34d4097893711d10066641801d0206311c10786f309e200144998017002a013c498882312520f5c68a8923000e357c6828043000a24cc0018b85040604bc3f1835913e2006c1e7817f052e0062021cb690c5a0cfc3d48b3116722b5c47f8bab07fe2b8458e8bab15362da40728c47198234d43d48b310baa19b422b8b5d191606445578364803b00744964035914624ca019c7030b060ffc336401d800a24cc1018929000600741ba83a103ce2094181401d92662e1450188a2803724d42d783a2801f2424366880300061dbc485867d001e00443cf87a100e5002646e8212800f24c4003892312520024025892d000a24cc07a803f04c2081400d890f00061dc40b9834f16ce1ae40864009925a24c401984a3000a24cc494801d121e12ec08a835b090a1f2c491800306ba00fc0b286a30d020b2c1a0847b07962ee40048a970d9a15ac319867a806700144998929121e24b4498835d09b1007613b892280330f443c9400d963a190a004c0db00321f42003c005126624c44968481126624b410184611706023446e400580060014003803312450016004804310ba18d43128131001a24c41258007006a030c1338499125a031405c80bf0006144c491892907aa15ac36680050fce1d143a1853900ae15143cc85a7175216d400e879d0376))) (q (q (ReplayFast.packedGroup 6 0x23dc112800d0d7219dc5c080ad1536009c03788011066001c1318a1913c9004600b89228017002449a892d12560014492892b08d618bc0314009926224b44958005124a00243178b830c0a200c40289a1124500264958d15188e24b4641820f186600145978925175624cc68188bf09ee18bc3f78605001224ac0028925125a24cc3f7862f0c0a091449187b707fe00fc012842880131ea40a28cc10e662c744dd8b5f12462abc4d086b90cee07f40fb82630f6e160c28086e500260c7c2ed8a9b015a0a145c0805108c601bc50c80d1002a2b845b4866f13ca00645398a111026002c0f680230022283c3698081001100961318021807e24ac00289250dca271457686b90efa01bc50c8135106900666198c47165e015c0288ae114462e04494892d004a146c02a802a801f01bc305400b970200a44948b2f124a021c3014007924a2cbc33b88730042001c570887d001613444098019084e21f45978925039a0064049819d02361b4c32c87050b9200cc00780aa8057015c59789250bee00aa003c08d000e2dc44078780805702244528aac80532cbc33b8a71034601fa00ac027101e2ab2007cab5001e0052013caaf035a06d4491402595c2115c04a807080170e740054021814e0e72001c92b0042000c4934021925624844928af50b06248a00ec927124224ac00e8935000200ac03d87f911ca24c449689cf0a2624cc4dc820305761b341c88385058a1a0200ec92b124200742b58922803b24ac0158931004200a4021892d047a0074494890f040601f4134872b042200bc496827904e60094013402f92421b3433d4029924624b400e82031262008411e826900fa010c494890f125600ac49086cd0cf609e41398035004f1274014805d1419009631b8635125a118410189210d9a000429a847309d61e1c3c48563069e0c241968a56804300740218931005624ac49180210c6a1f4c0008163111e24b410189210d9a12ac24d813704720d3419187130a8d008649589210d9a19ea00ec92b124200742b58922803b2eac54c862d155e248449185bb004a2614570892b0b062cc403c8043006e00bc312804101462c7423b86ed125a008414780010d9a00ac49980310a42340c5c08929198230cc2eb83b3006a320c0598ab50da602044c4803b00660fb401380a500723304641808318662cc44118931125a00740238b6900d100d631b86350ee203ca017c92112561b3433d4021988e24cc000892b18662eac54c862d00422c74321898515c200d401e804310462484366802b006214846818b811982248c55784110b760124017808b1662320c41982f308ae052405980810da6262401d803307da009c052803901062da402240318062023c31b867a805f00040b18771005d012649086cd0c5e1302021c92512562484491856b0b0500d65b4803480832e0458e882305e500de0128823011500be49084530fb60c02016c92307be078a015c92b00062494490862f0d9a13044914029865a09043ae40099512002200ac5d702910046623806a801f067408d8b4a8003003c000892d1262249c05784831249000600080110c5e24aa008c927124200043608922801326240418a37103e34a400a4001924a249c0148931001e24844918925125200244998927125615ac00080370d9a19f43738011125a19ec31a86e10fa60d6c10183eb01fe007c29a8771010a19cc5bf86490a721c6414d88cb04de227a014c003125500060048927000224a449984c31242003c49586cd124615ac1ad8929124a045424284db089228c402f841b069e19f40dc85930c660044017804b0fa614e426340018012249c499800f06b624c44948485124624842a484e11256136c518834f000201f43b14009924a0024493800312550056388804f0135002654c8921124616ec55780250c5a2eac23b881711fe2b844928b81166201e404f800f125200545b4807310f21bb4493892b0d9a15ac33e8011125a24c43708009198234540168c4713ba010401489230fa624a4007819912421b342b5892d0ee214d446684530662239c1a781390a720c1c19c802b0ec500a6641802908ae10ec24f84a3088a016458e88230086340c10185cd041a0e9416d404381661b4c02182f311860a742628c3300ca0524040804c80872ad400c8081013a0132014c92b124e005454c862d1242248c2dd8aaf004a205c47f8bab15c224945c08b3100f2027c007892916d201cc43c8c8308ae0024242893109c2340c49686e106361f4c23b86ed0d9a15ac33e8011012e330408a8d1501661b4c01480a1033616d451285a900ce01b404882b70366117c1a38341038215fa020cc47186620ca014c0290e0a28cc0198b95172e069420386ab13b60102016c929001e00dc49040159256248449386cd124615ac00a83550cf900661d98ab50166020401640159242248c492800f124e2a94048892b0ad6005403a8453069e270a00ac9251242248c493892b0ad61b346418015002219f200accc1001224c400780191252130c6818a99155e248449185bb124a2e045988079013e2eac41184e70c5a009440b88ff15c2249c02c8b1d05e6115c23b86ed125a24ac2b58115090a06e42c98015188e1efc05986d30fa6345420285b50b66028450780b0802b24c44948925022a1214210823d002a007402482830086) (ReplayFast.packedGroup 4 0x24ac00289250c5e003449580ad125a00fc003800b126a002400289250c5e248c2ba8577138a1a1c31d8acf055d00362f889228017002c4958005124a18bc2f88922801724b4491800b001e003449880110dc2130a008c92b000a2494496803f0ad61b94056862f12622b7435c86530152064a007c9230012001c499892b0aee15d42a5892d007e001449286e5015a18bc44a84e51592006c31d82ae801b005c491400b9256248c00289250dca02b4317892d1262001c381864b0c0a18ec56e82ae801324ac00289250c5e00242f88922801324ac00289250c5e24c44968247015a135c1fd803f1246005c36086b9029e02640074007800e24ac0028925125a248c31785f1015a1ffa003c92b000a24940038899125a00243178931001624d400682030022004c006824b1705004e532801f107d00464958005124a01dc12589ba801b001c004892b000a249449985d300ee1ccc4828922801724c44958005124a18bc49687f910d60e14399800b1256001449285d3120a248a005cb83126500264968931048e24ac002892512461edc3728641007e10a413181f70c5e0082003c92d001224d400384c312621b845c14007925a30cc004800b002200fc58e892b000a249449980770496330468188950c5e34546238c83165e2eac4918aaf0b06)) (q (ReplayFast.packedGroup 1 0xb2004c9210956248c0008007111e000c58589210d9a0074436867a800f00740038a1b1259001e0018001125a248449e892b0d9a01ec1c840059252) (ReplayFast.packedGroup 0 0x124e00144908001124615ac49540019256000c0048001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400900000440000000000000000108010a400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400900000440000000000000000108010a400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400900000440000000000000000108010a400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 85, 87, 92, 103, 108, 178, 182, 204, 207, 218, 235, 250] 0x40008000400900000440000000000000000108010a400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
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
    exact (j14.mp hpred)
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
