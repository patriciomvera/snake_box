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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fe4456430585a201c416a430384420f02180c7f10fe604fa172c8cf124d0b262da8144858f1b343688921007e034215fc7330e6a04fa080c9230b5204042d242b5903224ca158cd251086349a157c7bf0f8a0512155c65112490a9e1e5896f07890a965ca81cd172d0a8e36986bc85431ee43da8144853725b40bc429796922d72139c35b04e50416492817d12de05da07ec0fd020a16aa0abcd5502ae355a149ccab05ca32b2146cc7d19250a2e675815319d909f66bb827c85131c540a2415982b2360213ec1591afd09de41e883b128109d646f88d7128109ce230845484df237c373891684db189443a426b8ace148a134c3151261099615b89830571098e69283d71a4d09866b584691ad905666bd81591af909763bc825c84bf03cc09f425d8eee04fa0bec17d1249096608b811f0289095e5ca81c3172d09561e389890791094e093813e84a3056424e424588a224d2120c241047604f211fc925022a10640b94237822a0f0211ac9250bf21942119c2e305be050a0bbc177124908c63ff8801027d08be1ad8456845b1624490422b890a1132114c9310629089e2c58920844b24a4244808f0361085e3b68771027d084e490820f80ee033a106c931048e0c52105c92100fa033a104c287051a050a103cd9d1b59062e0c58bf68403062c5fa41ff83162fca0fdc18b17e107d60c58bee82c3058458641ef82c22c2a0f6c161161107ae0b08b0683d30584582416582ca2bfa0f3c16515f907960b28afa83c7059457c41e182ca2bda0b4c16915c1076e0b48ade83b305a456e41d182d22b6a0e7c16915b106f60058ad0835f063c53f41ad831e29f20d5c18f14f506a60c78a78834f05ac52e417182e229320d2c171149505fe0bf8a3e833705fc51e4167945e066c0b38a208347066c50e41a1923613ba025c91d009506462e185c51281062e5f5800117d905ce0b9892482df295452b816d8a6e249a048c091125105a656a814d15ad05965798af502330464494416395c625ac572416196020544581415d8ae624aa060cac315822a644b38a9a8017002c5578abe80170684060818f15020634539818b14c605c4529816302c205940b4816d02ba002c6d58da913c5002e00589f082bb05744ff416d82da28220b4c169142d05960b28a2682c3058451b416382de2912060c18f031a05ac0b8817f152a2a5c5428a7f14de29c45338a5f149a28fc0c8816702c6287c5108a1b141e03045064191945e064451541a1831e06340b58aab155a2a6454d819d152229fc5388a5d14aa257c52b419d95362a6454189651509066e0cd8a0b028e28320cdc163141d06462cc8922831f29d40a78a76831b05ac0c58a6082d706340c7816b02ce058c5188a331456287c5108a1b141e02ec506418f82fe29020c6c171149d062e0c5817f02de290a0c5c17114a105fe51c8003147505c6523814b149105be0b0816b146905860b28161144905960b48165142905a60b68169140d05b60b6816f1b52369c4f0416f801627ba0b6c15d13f905ae0b08167144505860b28161142505960b48165140905a60b4816b1b4e36944ef416b801627b20b4c15d13f5059e0b08163142105860b28161140505960b281671b4a368c4ee4167801627aa0b2c15d13f1058e0b08a0102c605946d08d9f13b1059600589e682c705744fa416182c2058c6d18da113b5058e00589e882c327dc0aec91d13e5002e48c89e4801300244d1800a82b700244d0800a82b300244cf800a82af00244ce800a82a700244ca800a800f00244be800a800b00144a8800682a300144a78006829f00144a68006800700144a58006800300044a48002829b00044a38002829700044a28002828f00044a18002828b247c48d893c8287247448c893a827f246c48f8938827b246448e8936827723fc00541398e56001a09bc727000d04d6392800682671c84003412f8e02000a093c6fd0005049637a80028247186400341218c2e001a08fc615000d047630680068237173400141178ac2001a082c55d000d040e2ac80068203155c00340fd8aaa001a079c521000503c628f800281df147400140ed8a2e001a075c515000d0386289800681b3143400340d78a16001a065c4e30005032627080028183137400140bb89b6000a05bc00709b20012059c00709ae0012058c00709aa0012057c00709a20012052c007099e0012051c003099a0002050c0030996000204fc0030992000204ec003098e000204dc003098a000204cc0030986000204bc4bd0011025625880088127126c004408b89220022044c42f0011021e1a88008810b0d340044083846e0012040c235000901fe118800480f308bc002407584560012038c229000901be113800480db0894002406b83de0002034c1270009019e092800480c7048c00240618242001202fc0f300010176052800480b7028c00240598142001202bc09f0009015604e800480a702640024051812e0012026c095000901060498004807b01c4000403b80da0002017c067000100b6030800480570174002402980ae0012013c055000900960298004804700bc0004021805a000200fc029000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0x2cf2005c17100162d020bfc1a3164905c621781db03de079c0bf817115dd10be0d18b28885b068c59341af9b0e06ba0accd7902b109866b482608857359c13043639aca0d8a214cd6306c5055e69f8156869b34f40ab433d9a720d32197cd37065d080666e820083ff336c0ff428b99b20a2c19e8ce485170a2c6784427990a1076639841b98be0d66624834b866a30d20f6cc0703d907ae60281ea83cb300c0f2433f97fe078a19ac007067e0d2c5fe833518190d2e1a58c1a867f0cfc614418b979a062a0e8cbcb03a106a65e481a883eb2f140d24007881e07d40038bc306b22f4a003c00717c1103e5d6840b9732101e5c1840596da10065ad83ff968e0cde59981e9839e2c7a0f0cac70335073e19d833703d207845738ac5039d0cde19b8b1286772acc19cca87153905be50d816e840f28640b741af840e06bc19c8d92835f06bc6cd4207840e0cec19c8d90867706bc6cc415782ae354c19d8d4882af055c6ae434d869a354419d8d46869b055c6ad432f865e353c19d8d44865f055c6ac420184020cf46744201851633d20ffc1ff067a339a0ffc28b19e507ee0fd833d19c507ee1458cee83db07b40fd8335182907ee1a58c2283db0cfc61841eb83d607b419a8c1283db0d2c61041eb867e30ba0f2c1e503d60cd460841eb8696307a0f2c33f1859078e0f181e5066a303a0f2c34b1839078e19f8c2a8317062c0f1835917b5078e0038be883a308040e8835917b107460038be6835307fc0d4835917ad06a60038be4834b07ec0d2835917a906960038be28347068c0f6817f15d607920d1c337162d066e0cd81eb03c60744574419b866e2c520b7c1a9065e05bc0d2819b03460d321fec5e3124d0fee3ec892286bf052c293852282b7056c48840f5829a0d7c07c80f48647052c19143f98296159c1914073829601dc03943f78fa6248a137c14b04d50026004826e87eb0b544c482d687e724842c389a7044d0fc6299814f0d521f042b240fd81fa248a053c14f014d0fbe226893487db115449a43e98ce2249a1ecc66f124d0f5e000870287ab206c49940d381a6248218dc31b12610f4e18c893087a30c5c49843cf8d7e24aa1e5c6bd12550ebe0a785648233046448f860283e300040f84357829a03d20a9c15306ad0eb60a8861a819b033449040cf819e2482068c0d11241035606a89208063051c018417982f2249211cc005047104a60a8812882eb05d44924065800601921d4c14d0ba506d60da8928836f06dc49441b3836624a20dcc1b91251099e133892c874b207449943a3903e24ca1d0c82112650e7e0ad8910873b22cc49a439b8d8224aa1ccc66d124d0e5e40b8932872b22c449a4393915e24d21c8c44f12690e3e2d589228717052c29143898b5e248a1c3c5a512450e162d689228707169c49143818d8624aa1bfc5a912450df635d892a83b3002426041ab87b20f7c49f417f83b206ac5658acd01820df40d58acb01822b045618acd0b762ac455a8a9f02fe2a0c0ae8a8486fb24845578ab5153e05fc1bdca83150a02b6056893083572abc0d542a199560a84656437992561af44e086be86ef122c08a816a86df2484366853504590db64928109030205f21b5cb430cae2d121b2c7bb0f8225021a6c34d145906ae0d58ab884c309846b8436384c235ba0b7c16f14b10cbe1978a68851f316c1478c5c86c332ac3d88cac86bb00140a1435997a2063c5e74355974a2e245c0435392620c6a1a8c6e50d750d3e08a83c8860724a4245808d036108ae2818922837b220419341ad84660aea0bdc17b1249069e1158934833b122c0d8418f92561ba4491418d8c6a18dc09f416b88420c0a0b4c14709c90596318862b027d058e4938675137619c20b0c5db0cd902d617082dd127d002e0b1834f02c205940b88af102d206b40d3800b02d606340c78ad115a606740de8a8515062b0c5608a5514ae02d42bd8920837b297453881bd150a2b0c533858d124506f653f8a6d14fa2a4c5538aaf1575069e0d38a8d037a030455141ad837a03040d68aa7157a002c569434f866e2c6a0b1cb2d16560d3c0b18b1c869f05c457681e703de076e19b8b1882e3076c1a781ab157a05c40d68aa8869f2b3c0d58aaf157106ae0b88aa5154606740bfc167151105c60b381a7151d059e0d5834f06a205c40bf834d02cd0d460b78a5a869f0cbc535434d924628a42818a2a800f2f740038bde8697305c0028c18867f24b46128c27049624c219ec92319be1f64670433b925a104c6a1426184c235b41728d6a84c324cc13043399b1a056c6c741af9b2a00246cb41ad834e2a4c0d7832f031a29ba0d3c1ad067205bc0d34339865e29b20b7ca5514ae05bc03e8920866f2c3c495863916210cd66058223181106c60d88928866717843364331821606040bd432f94ca0244533432d98aa31a46358c5b18ba313c4c98c46865707dc15d4329828a053c0a141358eb21d4c09a84fb02890c963ae8324864f21d44e48870864b1d8c0a243238eea14ac291429d853a24b2190c73704d10c7e298814b0eea14ec135411d9a4a0f7469340ed924a194c08e80ed02890aae499881d1386207a08ec92505560474329431d853e0a540a14313925a104a0dfc929037206c40468143038a06fc49f430d811a050a184c935115a273445941bb837624a2183c93511ca)) (q (ReplayFast.packedGroup 6 0x832065c0cb024e097a2c0c8e504ba22d22bfcc4718ce30cc2134195925a10220c9cb43168a064c0ca8142859316cc164457b843e12d22bcc083028501ce04780728a7b2abc060451b924a042c0c0817889d705440a244e5840a24b21c0c56b0701081e1038cd30a7a31ac63d8c650a3505fe2728b31124a2c74287817f16722d32271c20719a614f42754463840e138a216ccd308c507ee29e8cd303f50cbe103832e8517334c145440189ca10b20fac4ef03e9079627781e482df13940b78401176907ae27781ea887713bc21d41a389ca068a2b9c4e502fd073e0b784e5039d05c6272817083c705bc27784e503c6326a003c4e509de05bc003433789ca05bc19b43ff89ca05bc1ff433582de13bc2728334834b05bc27284ef034a31d21acc16f09ca0d62202c4e502de10122b8c16f09ca10045d741e989ca05bc0f441e189ca05bc0f040c189ca05bc0604433801610ca1a6c2070699055e10381568857081c215433d840e0cf2233c53d08cd119629e846483ff334c0ff420199a63344100456d8a7a33f22b4c53d19fd159e2b78571027d1596089835681ab1b3406a435186a224aa2b1c115037115861aa8b6916e5157e43d887f1281157635586a702890356372862f0d89034e06a895301a5156e3b98775027d156662d832918b9155e17482f1127d1556121824902790b0616082c303610c5e18b89308aa72b0c2dd8ac086f72a0c542837b0ada24820b3cc830526059a2a8c929091604540d9454f8fd212fc1d1454d9a5a34bc1588d151a31152e69285311a4d0c6649883188337081c68f819b08e210ac19e854982b2151e214827d0a71150e4988247062915061a282d0886324cc45e87090569002e27284310016143c597400b8346002a29eccf706ea33e2272cae309ca2b8c07f8ae489cb24cc1fe8ae4840f3534272852682df24b4103804302dd13be277892c8a73362c0d7453786d62c72079c0f301e20e1a298c85310a20512211c423083221da297c221068a0b6206bc38f01ae0e1a0b6c16d0a6a0ae2076c5b70b722502019c925112a14040b280ec806300cc02280308a4f22544924523912a14043a7411f8732047c1f44521843a07c201bc0370061147e1a283528a3b0f041e4821900ce050a28dcc7909d7324465184ea8a33121422b419b84c634b20b3cc8b193e32d2060c1670182066a28bc07b092d145661d8c4e8a2734944298d268a2301ec17182648a1f2d0c0c48b4485eb32ac17a8cac8a1b050c24b8039098d142e6848d188a13076c0f742af99560abc656450788462492282c753138a1d52281cc83191513f65ca86a7172d13ae22e848708c6332c23281ff09d513de5618ac101be03940a144f5843e0a9a278cca3197113be5fc820517f513b6024803489d711ac67f84e31a1a13a668e8d2c85fb0bf40a144e59a96108c6a644e3869a0cf40ac842903b609f40f744e192620f444c7826889bf14b41c54121856a04841d044dd8a5a0f6226dc7690eca250226cc4891251135e05480ab02791356494808d0366134e02c805501a91346445887b10ed133e4968402899b06d44b681b6899702a40558498899312dc0bd44c792d20552073c0e901ce24fa262c091070d04ce383870f07ad03b63a78753026603b21bac80706ea24d2261c12b06ad1306317889510dd040e0818117071d04e61d18139056912fe41f884102890d7e29d835e897310fc25c44bd82da248225dc18f079d06ee49481b912c206ea14dc925053605da25cc2e5072512de0ee81df127d12d60fb81f0806b00d4055812d006112ce10f81f084e709cc49a44b1926a12241f784af8332065c09e44ab831e0df2252c6dd0d8e0f3a250c181030a08ca24ec1d7079d126e087835689330dcc1b8813c892f06040c2814288d324b420642e585ca11a449941bd8c4a06f224ac0f70285124e2ba838a89231fd43fb813e891f1c641eb448799720a4a240cd071a3511ee6838d1683f733ec66b81fa88ef32c46614475990e3282239cc87193510be6308c74884f30dc625433f986e31420fac1f5067d10765cd8bae88372e6c5da4337866e2e12207cb6f1709102e5b78b8a83d307a45ae41cf839e2cea203cb2116750d660e78b3486972c8459a433583c6109c64e41e383c6107464441e3834a106c63b41a5800e0d646314007800e0d2c6264007866a06940f1800718010cd619a8c38834b10140d2840f178d1016200840b176110061ff840717390ffe19b8405170d0cde19b840116e10cde0f483ff16bd07a60f08337169507860e781e9166d073e0f081cf16450ca614f87610ed60a54194433b8c521fb40a685f90bb6174a135c7790a52052c2a2826a8673242447a42619212181a027c4af009d059e0b3842e8337059c55a819b06762b220f0c16703c20ce455b415782ae0982215c15708550d361a6842a88e3348c699446f9a4234ca236cd231a6111ae6908d3088cf340468944659a023442231cccf040111766548cbe88b3329c65f4455995232f2229cca71979114663e8c94889f315c636444d98b231b2221cc5918dd10ee0f68c4283172eec0c54439977a062a21acb93175110ce5b38b7c8017002c5ab443180162d52217cab503c1059e2178167151510be5438aa0835f36140d741ef9b0606ba0f3cd851b11076e6c18d8882e305c459f41a382e2) (ReplayFast.packedGroup 6 0x328c22e8487085a148423584bd1a3a34b432cc33d0a91195632a892c83e3086c0f846578bd6082232ac95704cd13a62098876880b10140fa446389d2118a329c31512611946692861f1a4d192e6468c9f052632d207cc19701f1192620e81fb03ea18f423946478d96249a321c5bf06a1190609f85d58a8a124a019c923124a00cc28087d30ba918fe3fc88e50b0918f6213842e8c7724d4460839287db0afc1f64333924e23341994639972a185c5cb44db98b6136c62e4537965e14dc49246338a6a05864668160891f0afc247453786b214da247c7090fe2123a30dc709091d14e630b81428a6f0a5c29b85388a9f24cc05780b10bbe153a303c9330e1618421ebc7090e360f5a019c2bf124a14043e98101006516963b08144885310a413e453996b2181c2d2419b8c36066a277c61b0a71081e638861b040d138e30d84e288c7186c231442f98e210ba0b7c60716b205ba228cc7108a10a36638828c839f181c0e741e398e2181c5ac84ef03c5001e3038b59000d0cde3038b59066d0ffe3038b5907fd0cd66388b590c0e13bc19a41a58c0e31c45ac81a486b3181c1ac44058c0e2d6420245718c0e2d642b841e98c0e2d640f440c18c0e030214bcb59052d002e5ac800b16ca2df20acc61b02b109f630d827c8c6331c463c462d96b22d8a315cb5916c1189e6388c7a8c4724c449f83410635151e15f854687db1f4c27f874e872324d41f68979072118865ac8c710c0e001c217861d0349152630d842b0a91187e2f2814f0a61106e20d81a8869324d445f839280d301a40a141d9869207620ddc929022a06ea033c06700c20552083c10701ee0d5a30ec477188d186e6b9848d1ae910ce5ac8b6308650d565c783548c3324d43fc839c8c2f072c49446158c6604c44924259873209641f440f981f2126a2b0cb81171a1582309c4bd1a391846499883f0741183e213860d883a07d216bc2d712c20b62305cb95038e2e5a304c92100f6034a0f0c60712462abc2a981e08a7b14f4303ca83015a2a12302cb7517121772301c56d18a5180609e85ff811e0b422c1c931094e16b2275c4990442160a177c2ef0f7e13aa2f6c02d0bd90c7662d831d18b90cb6634832d18b631742f08c3b0ec2163c0d48b9f176517f662d859318b9018e03181428bf7059c2ce45f9867e15a202bc2b300ae0aea07ac11301e906a627781a883eb13bc0fa41d189de074221cc4ef0871062e277818a800f13bc00341a589de06922fbc143046607f415c45f58bbe0b222f9c48b011a0b4a275c4eb0285104e209892c842308440f845f18ff2223c43b451785760adc0fe85168bdf116c22f85b08bdb248401c80d0824704e401ec123028900ee01d803d03610f3608a83cc8bd70b6402982d08bd3120c246839c8bcf1fcc0de45e587ca0f9c0a1455d8aba249a2f1c4fd124d178662d876b18b917765d08b69081d161e1f385868bb30ecc68a45d7839a06e22c3c3e50b0d17562a283868b03141c44785c2821b04342c045d38842170a2e8c2e508c20e72277cbc103ae2efa0b8c4ef02e2173c59c417182e22d422e7cb43168a2cc44bb8b2e8b9b249c45f8398872f0e5c4e882b48b8f17042e381448b9715ac491443785ca10dc1ce45c98fde24ca038c06d00e20ae22e2c08300fe0ae2107c921027a135c107405b80f6033402d82b88b87121411b45bf8aea15dc09f45b1830e060c49f416b82d610841108997078516b649883450b5916be58e8407169a2d3c2878b2f069516b6498823d063516ae2ad85468ad33194147857e886b10d45c68b808993086c1a282d088cf02b41e5437b92462abc1bd80c081b303ac06c838488cb249417082dd09421322100c20108cd07961008464835306a40f241a383462d42277c17116a5119e2b48466851715a468741ed851632c466441eb83d613bc0f68c448b2f07ac620456d83d630fa145c28b0ad907fe66681fe8a0f226c28341d7924e1b640eb8920875300441d445478142151a04fc09f0b2d13960518803057e13941eb454f8a9e24ca06ac56b01a90e0649586e5070116a64988345047a0f4a252c4a51255124e2968492869f12141a7423b86e208ea2c9c761063a1dac275452b9a4a349c08e85928a4714ec2928492880f10042034521999607fa1d4c4990a410e7e2ed83a880672494019852284df14ac13740338e3200ca1b3c8cb073d05761b38369027902b6056815d124110b621684648b4f0a6414e893e8b4b07840f482970a1e2cba2cec56d198e0a2a266c4cd1251153600d801909ee24842a989228a7324cc6818d091a3e11c41a681590a7209f4214854d06790a7662d829d18b9151e180870907ad0a6662e8c5b053224b223bcc5b132631720fdc47703f5066e6858d1f033611c4681834d09020564697833d0a8d166e31a87fd10dd16660aa895681a7034c4904597842e137a125c24b12590cc65c48b9e854b0cc44924257854a095c49f43c1878201d41e4423b83ee08ec290459387c624fa2c7cb950aba2e5a015c02b005a03322c6ccb90b1734b42c4cccb1a3a07fc25ec5691a190816102892c80fb01f425e45878a62000c0a14585918222d22c1c1110781160603083c4811322fc45a4087810e022449f43fd8fd2160212fc379079e063c0be40fb924e03ec07c8399117e24ca07fc0ff07fa24ca106c931094e))) (q (q (ReplayFast.packedGroup 6 0x26404f4369814213921b3c37509710c1636b830481f30da407c404b8456012a0fac4bd09dd03d607a869d0ac905fe0bf81f486bb2b0c56085dd09ed05860b08926865b065c0cc8554862304b4095813c823715c40fa41198236177c08c43058f920d9a14bc1b100a206e213ec0ff0b31089e5cf841a83532e0430240e181c2089a019c92512461b94019416f82de06a20e6c71f07d906962358462832b0a5c205417f96d215c20afc4bd1a12347468c8d2d1a520cf413e41358fce24ca089c17f0c5503b62d7862a81c70e6c4da83ca812f319c3184093847a147a016c92d124e024c496802d12661032049c9350c761fbc499840c810f15ac1a8402d9262120c619892d12562c742b98171086618b45b48b77086a249c2838d3501da00fc4948b81171a00b44948927125624c4076892d0a0e18bc31b8925082a25bc0af8087012e024c18580e304860924283814b093212c43f784e881c70c0443b8412812724b418b849f01261fc443b8412812709243178925124618d430a8483031a16fc0a584930aaa12640488197020e0c141fa81b1036a024c02e84bb096e050c07182c6812f24ac49880ed1252057c0438c33163a15cc0b884330c5a2da45bb84350c5e24945d5818b087605fc3158561176e07442b68927125a1a7c6238c5308862e045b98b89065a189c2288923082a18dc2838d350caa0f4c209840d07f621dc681837b0fde1f9c180857f1ac23454291835d1a4a349c28983e7065204d2016c67f0d32092c39a873306ea1fbc3f387f30602065432a840d082212cc6b08d151a06044c19083d3012e159c1a08bab1246095c0c586430b7e2e8c21d892507962edc4b784ab058e074426a802d0ada1a1c2714113815a0bcc26b84df031e044c35040878c5e24944b7841f082a18dc30a892d0a0e132c055808704860c4425887ef10ee104a043c0a9124624b449388cd0caa104c2088877060214b42498091010d057e6608c33163a15cc0b884330c5a2da45bb8435126224a4076892b0c5e24945d5818b087605fc3158561176e07442b68927125a00fc34f8c4718a6110c5c08b7317120cb4313845112de248c20f850f082a2cc431a8615119a120c64b8d3504961ccc15f86550b7e1034208814b0a5a124c6818091010e0c841e98341155e0dec12b857f173e103c5d9841d035207d461d85f9084e18c46488ca308ba121c2168521097a070c0eb86cd15360694325859d09de358422481b1036a057c25b8155039a03fc1ec41c38976058c0d981cd038624fa043c483099602ac259813d032e126c0d881b501fe07741ec81cd010d1a86048819703611a7e2108925082618bc19387f30fe2190c49140ed9246249c49589210d9a15ac1e58c33163a15cc0b884330c5a2da45bb84350a7a16bc3158b7306aa10e421d892b1262248449489270d422eac5db81d10ada311c629844317022e24196862708a2330464b85070c5e18d4492857f082a143c20f8605176606a461d80ed124215ac49386cd0a6a24b412582bf04de058c25d80910aa207340e18411010e1952076caaf0c5e2cc45d589210aa62a646198b690ae207d42fc84270c621a7c648864b1946167422e84870a42080414589210ad6249c3668535119a34d40b18399094a0f3c37386a5124215ac46687ef116a21dc268813b10fe157c07686a28d4b358435284ee8a8f18dc2a3818c8d4b205440588768d471f1c1b74087927e021c1a083f48d43108449289230c5e15ac1a8469f96d2249c217862118b631742f087610b1d19e64928b310a1e1882337c13d0aaa00da32bc2210cad14260ab859d02b23424337850886c72b0c560867909ed09f60ab832f02b20d8c0f3827d035d1a7607f83a28b830d0449f41a5986624b421781a518b631745618ac10a9a17042c946918dba0f3a2b3c6cd0ace0f2a32dc69103e9131e2638569119a24ca2eec0050b8d15a6263815501fe0ad229ccb95172e13f60e3853881f304ac07c44e382fe18ac5b98b89175630cc32a819504f6311c6298443065a189c228835d06f615fa1aecc33081e17745d981a91876313c660892d06ba196c04b849f0c6231942b4829903ea095c20e435d925a325c66084e30c6217e40fa841d172a2e5c27e81c70ab2081c62785ad188d072e5ca8b970b1e072c0e3835c8d372e545cb81cb038e082234cc87508251a5e38d818c8d2b0a2c68e46938ad6248a348c6730839169662d8c5d0bc216922fccc330bf224b233bc9251662143c1ff457f963a2494598850f0ced11de31884770afd1a3e627867a81d32b0c0748ac085e702b41be42eb995632b417582f3127d1a3605a82d88d1724c426586528d132edc0e846879a4a17946934685851613ba341c18d060221d2340cb4d0c5519fe43989d310dd0596180816510e91726209840d0b9221d233ec55509650ea61d4813c8cf73194318467982a2171a0c8c191097d19de1a582968a3f147c498424b849624c233ac29716e919ce14b840e8ce308cc186466f9a3209f4694832f06c50bbe6558cad05ea0bba336c36304f9183e307842e8cd710740fa84270bfa10ba334cc3d189d0bbe3e282ee8ccf31943188c8a8ccb0c7c0a243798d9a0de232dcc971922196a186c2d905aa08541864663976606a22bcc2d90bd615e2330c21b05a1197e54c892112462abc2a983368cb7) (ReplayFast.packedGroup 6 0xaec03f82a68a3b009c28e817a83b3128c0ec4397927e0f74128415f992e320c6458ca50da207940b381ff097a11b40af405d872e24ca006c42100190146028805d05a91bde49386cd0a52177c1cc45ff8bfe249a1dcc3b7077109d613a8941116e22d211cc1fd047113661bf84d88beb0234494448d8abe17d20c8c191124509b6440826c86ff0dfc1c2809103610e76246848907391bd6084818109f1158e0fb860481d703ac3a840639252045401385630c56014403143a18742104a2b8c925084205ca1c7c935090a0fba011c02306350a1e11e892c83e30a1c0f840d7924624cc30383a1024209dc36e80d70ae20e3a379c22b0a0e193c0b943a5874226ec1d246f196d205ba338c1fd0ca917d649988cd0c0e17d415542f585ea24d221bc3450ce101ae2468436804701ac011813c8ddf182c1ae422f84660ada06fc461045d033606f807b01991bb610282030741003e290859d0402003a14ac29512590a8e495862505451b5603d86d481d704041bf80eb0289190e3218928819f24840eb803f019d1bae495862507351ab662784eb8cf613ac62e440b96d2102c2bfc53d0afd14ce31c853283f3347423686ac83e307f4133415d82ba04f40fc81f0845f120c117464792561b341e54103912a249410f8102869324d43f483488a67163c49480030c16050a1d7c533075d13e6492817b12b205f21c9c92b0c8e04ba026c04d00b206ca17ac7ef07250a86150800305e90b4e49388c10a6a0fa2085c21905be0b4a031c0630216050a248c9350ee612421c9c8bf07250d6e172843d0739091649a846106b609120b4c4f902d11ba632c85588dc7013426643b9877205ca275c67b09d61d8462d46e18cf6322c36946df8b3a1b0e1498cb486f71ccc1bd46bf8d9a12ea31dc48b0c0108d64928501113208d2004c8970fae00221c5c9350ab618ea183c93504ba0c1a0f4c5250a760e2a058c0b30162171c49141c3838624a20d1c1a3168605c42b98b1d12ea2d120d0c48d11e5010e4968043034106a60f481a8839b07a436140998132073234cc69912491a3635f8924879b10841e6439b873624aa068c0d1124117762ee892a826b100c09a452d8a5a24d22e4c4030b9118fe3b7863e89db0dcc0cb8564872724d41ce89cf07250e0e1c18922849f093c276412f825e24aa2eac7710ba90bd617a8caa8b83170434646db802e004c0c94659803a00640c9423792561b3409741b1831e06c2081c507111e122c11b40fd820603f432c462784660b5a1cac7ef06910846313892a80c705ec013806283e70e5449a405583e60842020c055008206ca029c05d00a606ca19ac20505650bf619a81fa85eb32b417a82fc8a7f248c16481450a7e0e1236cc8bf0739073644781cc8daf24ac366812e804f05ec013817282eb25cc0ba46d585c60ada369cca508ba10b4235834d02b210a419e8d2d1a3a12f429086d1852632e2365c1f705710e4617288bf07211b1e111871f05a51b1625389308d8706a433146c188d6057a35cc0550d711afe0c0810902f51af60c7849c848b091449a46bb924201ec06e80cc8d73017415b46b5868a1ace11085ea8d6308f449641a98a7a100459c868103511abe201892c8d5b34b42a4c33d0a911a96492817b0782125a351c82b1a291a860c280390ad10d7e1af81448d3f2e0408d469d84660aea320c64112611a660c2804705351a1e38f87d30e9d19f6206892c8cb3249c45f83d8801f34540074245890a0912248c935117a12420cec929022a0672248c4910725190e047862a8c83135c13441d983be0762199c535066518ce49a88c1072906461bf810103210f3624583cc87070e144da8382879b08841e643dd87c60f7449f463189ae0f4a142c1430412011c142462d842e190223fc50f0d0107d66468d030c96327c2ce8cbb0a4207940fa4191907620f40c841d988fe0762315c929090a04540d84563925212142b146278d960f2a198c3310cc50036241800c82bf325c32584870b3a07fc0af439b8d9604ba1cac39513ae0e4a097c3cb136a0e6a093c12f024e21da30dcb9f03a104d6209840d026a21da302c67d0279034601f80d086c314841b08cb88a1b005400980170a1909366348450835f09340f8415982b206ba267c4cf124d142619e850882df2e040b745ff8d9a058a2dec59718a515c62de8144899f14d4366811e83df133c2b841db83b607ba2fcc4890bfd171e56185c715810eee1dd83b707dd178649386cd0c650dee3f8837a8bbb1b341c045af81820d2a2d5cc69083915c60168507125615c449385d51245039e56180e7158115c6231848e8a5b120c1f744eb8cf6025c2f084270b1e183223dcd0b1a3234bc19e815702b206bc336832f1a5234ac1318d0308f513a66528cb889cb088c15344e3815a0f4a25cc923015a0d42247c67f0d321cd4180429f853e1942231c635091e0632042c3d3010a195221dcc8d194910e669680a39a4a161c693400f851613bc68e82631a5a11c432c400d801e0034275405b9242016a04ec09d014616aa0f5c43903d5062e0c581ea83cf10e421d415982b2079a0edc15903b5114631384508867189c648441d8c4e323a0d1c1a30c5905c60b8862c83a32ee40e8441b969e18aa1f6c64312550c5618a89308127024c4984087810e24aa1ebc7eb07ad0dee3b6861a813f)) (q (ReplayFast.packedGroup 6 0xec01084990af6069a05dc92d12661032021c131046d001e491859f025a081c0d086cd124626d42ca84fb025a233400387e70c9a167c2d186dd0dce14d419985e102c60e6426780430c9a24c44968929031e08ac05d814b022a05d41dd83b7032e0cb437d8035002102ee44782bf0269010e11683f30f8e1f2405d804304ee13cc1308119111e035c496840c81af09bc44782770fce1c2438d80d7107204ec2af426f827e09bc3bf80d70abe04ec1f88288840f24d41ca83f90ee6063411b41a1924604b4003859f07f2178411b82bf07ae0632096c933125a1032003c721119a30cc4968535198224c43268b310016063c366822b12522e0408a89230dce1b744da85530b2a167c557870d167219240d18685086a079c1998b1d0a1e05d42d7867508422e2462384fb09fe001c366833307f204b446687ef061210642838929125a14d4366872306de0fcc3e3804309e60ce40d0813b05a506862af81a106f61a0a096c0a1031a08da003c9351ac2001c496840c800f340c5b485e10732133c33980ff03a215b43018bab0b8a30ec2288c4f000e24c4103812b025a01cc34586410021081e498811502ea106469a8d15198204141b684ed030a15640398651040e19043928c96800f2a64003812b055e04b409589351252122c08a803b0622126400842af8ca615541968224800f0abc08a81750842311c59885af0e1a2ce4324850f0cea2e242e28c3b189e19cc356843308aa106469a8d15020a0db40c285590ca2072c003843b06c11c96000862c8e4724c436682370262063407d800100e6135c1144721926624b4206441d8afe1072319c9350ab618ca2c6c46b0b191c765b486728b37223c2cd4717872a24ca30bc929011a185c02680a68e2b24a4244804088c3080c23082ba8e27080c23082b2877f0ef41df81748dff092c447886e87d70dd41f58413064d1b8e206892c86130c2435788b48c1f14cc307458d8b1a15222ebcb890b8907e668a842f19460a4c22a8cb9085a14840fc45bb9756249428781130cea102c2e2405980b21b8a072c5bb01ca2482032c185008e019223cc92908f2175a36dcc33125a2e0458e850f02fe1b6c0d486c9987a0cfa1ebc6af07ad0f1e1e1899b078d07c60f8892c8d67120c359431d863a24b2228c24d08fa1142348c56b0d921a42369c931099609a21b5c40706d62c7230ec6ff1261173e68a86d2883b16ac20e847d8c3a313a0dbc08d08fa07240db4361885a081c0d28c9706c212f220dc69f0c79101e20386810836173c1a54351925618bc1a844c783ae104c263417582ea24922e2cb690ac62e0433940738aaa0cb412184d700e501c62e2807107851c4649281730536077c17b84968e1f1554196824309ae01ca383c923155e154c1ac46498a1e1a020cdc28b033619cc3244215868a005c10a86268dff0d1411e83d28de3143c33946318c6224c2176c185030210da173c49705ce0bb42d84193988e064c2fe817f0c791b66241810a8d0b14f42b046639a06320c2d5863d08aa11dc2168ca50da2167429086848cbb18f40fa465983ee24b207dc0fb09d90cc6619892d0b5610742ac8c4f0cb2182c61d86750661030606086810836173c2d74597896614f421a85610e1d09d63f48274839f1c340e7441d98d61072219cc6b086511466358450885f31a42194007800e10ba221c597088515fe2cb8c548adb15b422141d1974207422b1cba10cc5068e0d18b788017068c005417182e22dda29ec17116f112ce0b8800a880f14f420344018a7a1002060c0c1080d01d603a8928802300442b1406380c624920d4c1a90de1090600884b2834f069c49a415d848205720b7c1a902dd0cce19989268a6f14dc49141d9884a0762067c6cd019d124636c893484db1fbc13640a1814212421cac39512690e2632e892a8137063c04883888133026c04c455d815e1572043c62f010d062e59881a302261bfc5d5818b0d1215fc38340ed925603b432e892281db2c742b98171175614f407686ff16f2062c34485608e1f1a240c5470d81821002383cb7916ea0d52382c7ef037905ae08a816a8dff002c5bc843482230534088812b06e60afc37f86a48e07112c377c64309311abe49587730eea063445584130d5e0c9a361c1d7025d18a612486c2846b24943148234896712642594235924a1b9411a46db8cf6025c2ac865902fd1b166238c4f05f51b0e121803f041d150e498823d07a509a622382688463248c2ba85770462150c3618635064e104a361c543124615d415f85f10825150e05686c50a8624b22c0c92b0c6e08da293c5810a4d1976312839a89cf325c0b3411b8c1a046c2f186ee88ef320c23a86c284a703bc129442796862d1436d86510cba143c49242fb88ee19ea144c2891071025e33d80970c3a109a10ec21d0ba50bde17d82f70b6105a627381688e0308cc0a1821905b1157605b855c8dff141c20c867e82eb05d40b946fd847a24b20fcc4bd03f11bd63f7832686d72494597836b0df9048e09182aa8a6f16e43e78384834f12bc0d3440f8a6e103a330c6f5124913763a185f0889b13744934075924a0d3c2e1807500c5110e221844d0c3a314a2b8c66102790d2e29e834a85f304542b8407980f60be415c406d80da01e416c46fd96721a0237dc9310aaa19021d2c3a512651be60a182330432) (q (ReplayFast.packedGroup 6 0x10042808b311672192458e834b006e30ec62780ed0d0a1a242b6860308a2325c5c084fb0aea124c0f485910a962b0c19b817f16d21ab42198ca308ba121c2908201081a340c360863d0cf2178c2d240df95360d2c4908673023501664968059045624a44918501111e248406f824b0269037e498823f0a32116c22f811509120c6c18a857b06820d1c05483110bde081c0bc8415096d016649184fb1246037c54d8401047214045988b39124224b402c8aaf0c9214f41498c971982311c6818d15190603b4619850f080634d45b489290ac22eac34483890ada2c74146834b08a616ec2168c3b0176328c65c8521097a34742388b810ce605d43568b95172e182c2f186390b1e1aac1ae80050a96064c360417596620d2c3398293192e320c619892d15361ab430684e70b3a11ec0fd84730c7a19e462d8c5d0a9a02c42c9405988261bac6418921125a03b4619823912522eac200850116622ce428786810a7a2c741a5867506aa1a242b6828d047e2da428c838f090a08bc08a84031a6a00fc66084ff188e340c68a822b064e18d4098825d0b762e043398c3b01761ab46458ca50da211740f28521097a3474238805915361404598834b0ce6248439e82bf18ba2abc291811b0a9618f41234059884605d41e08179015a125c02c8608848f34b423b850882eb04542428921045621dc2118175078205e40c781df092e127435d85ee847f24c41b88373044908e649685ac834f069c5c4422f86ea1fbc1f7404386f6010a116c1850c3d05d611585070c9e05d2112c0730c81085e1b980730d15081e1dc81050bde115a0e8c1d10ad6248a0e8c0070d9a0f3a0dbc6990c4d06560ca85c4812f025c64541ad82620df20c4c22b0c8a062414d4037970200da0d3c50f0ce9068e0878174834319d4071415d815205720cdc635060d061e33d843282fb0e941728334827702b41e5412f848e1bfa096c243096904662ac860e81c72e045c4871d03a102ee61d841c80ab30cc4968c4f0d5a19ec3748672808713fc31640378cea175a005c131025d001e49180430c9a063c4918929045602ec4da8007126a24c42cf8037071201545c0850f155e2cc43868b390c922c742d786751712320c3f788bf073a0bd46af800b034610d43428c3303ce330427d80e305da061462381cb0c3615b4301828d175616ec61d8c4f05da311c250836d0a1e0a4c6418c33077e08fc2f98d35063a19ec6458b6908d2196c33140e3831e041202ac18f0176248c4da859f000e00dc1498c83125224d417a8c971abe1934598800b155e1c3459c8649034610d43428c3303ce2e04660822b022a0be4082823f0de6311c69a826d09f62c7428781850b5e072c33a8b890c3615b41468453175616ec61d841d189e328c65c800f09ce13ac5b48672806f24d41ca83230ee6063411b40078c9a2cc40058923155e1c3459c8649034610d43428c3303ce24b449480071262063c366822b01c6128c3128bab163a1a2409885af0ada0db42dd8c3b0afe11440968055023224c449680550c9a063c49186cd000e038c494822b02620db4251849f061e0d0418580370276061425085b10bde06b419581fd095e06dc0a1413b8c9a248c36680e3031e08ac0988104823304ec250892909120efc08a82db02ea04642fa83b30bde125c14882388277193449186cd01c6063c11581310209032645f83fc80ab08ac0c7864d0176248c4988007093e128c36680e3019218d4098805502fa041202ac6cd124624b4498800701c6189429a80bb186619345988aaf163a16bc3868b390c9216ec61d800b034610d434281e717561a242b6857f08a204b40c7822b0262128c24f830f06820c2c01b8929077204540828187030616c409d849700aa12bc23c8162825b1934498800712461b34071862516622abc58e85af12521c3459c86490b76063c115813106da1a145d586890c6a03242538d350946127c05d8cc11a2a04540108105188e060c0c284fb189e1944096817d1906128420e811908c210f422d8d031ac2169c370417d8306061c494811509121b3429a813b05ce125c10c82d906f618b209dc9290912155c38a861702c504b60c18929022a1224251849f061e0d0418585b1006e04b449485f503921542096c497043206ac1538445044a126206bc21708c502ee49689330819008608a842102e9001e0038cc10c9a2cc4005822b125a30cc2d68c47124613ec557870d167219240d18685086a079c05d80210d260a8a010cb1d0b5e035c496818f004224b44948931031e1b3408a8175083e105411b813106da04140c181850232117c22d84410c46190c18185550bee01f407d40d79abe0bd406b8c970a1e2e0449482931906063c08a83bf02ea106469a8237175616ec0988689088630ec1b68105051a107462784a1030a114c65185f3039632e418e85210cf608042738b690b3a066a06bcc971702143c5578b310e1a2ce43248b1d0b5e002c0d184350d0a079c49482931906063c68a811502ea106469a8237175616ec0988689088630ec1b68105051a1074627818508a6328c3288cb90a42003c10084e7034a19ec27584bd063a197c2888d02804324a4498811501ae00840ba817d06360db420f8119068217ba08cc18509420aec11781fd0e2a125a06bc9290486092419686ef096100864948489062a) (ReplayFast.packedGroup 6 0x94c01a820f09da03ec07f86b701f9016e4988131023a10344998001117e01fc4948921007e1fe41d0820500b6024c1878413074603fc2cc8185030205cc24b4093823a0a4c64b8c8301da143c2008b1d080e14f43178b31069619d41aa893100fe248c49481a1045610344998c330ada0a342298d03170216ec05d8ca31972079461d8bab000222fc27d89a51a6a2da43398127124200fc1058213026210343178231087a111c01e80930d3a03dc27641279abe33042d48521188e12f4356812682e7086431341278bf613ba08ec07f124624a427d848b022a18dc09886350ff22304319855b061220dc415840d12660e8400082050e161c2422481ef031a062404a8523012205140da85df0d4e0eb203fc92300fe18941cd40958ab6124a03fc6e312661fbc0b9892d00fe0a4c64b8c831536100458e84070a7a143c3178b31069619d41aa8921012a2eac344818b0b76110c146845303aa074c49881310dc624cc3f788bf0bd200046818923045613ec49480ef023a30cc0ff411d99820a4c31781311a2a325c1128ca31972079429084bd1a3a11c404e8d251a4e04741f181ed083e049a0b9c3270825049e1d885c081df04540ea81d303ae10f425186d50246105405a82b7065601f403b80bd01f619ba04ac92d125201fc1498c8315361b8c49980011a062484491822b01da13ec04a8447186607fa04ac22b0dc624cc00087ef117e17a4098862f00fe2484494803f012a141c0ba8395024e1b8c6818933117e05d4660807f0526325c64180ed1866143c2008b1d080e14f43178b31069619d41aa81a10ada0a34229842d17022e241ca8923045613ec4d28929026234542ba80ef16d219cc01e81cb0ca2089c0b94127831a049c20941ff9982100458e84070a7a143c3178b31069619d41aa8d15192e06842b6828d08a610b40ff8421074e311c6928603155e11ac04e8cb9194602ec2d581a9045302cc00d836283ff18bc098829b030a19442dd817388d602ec07ac4f1013900f649987ef030a04142cc8413031e03fc1d1813907b203f401e4095822a248414d851b02e609541e0818501ea077c0458497012a1aec2d841ed822a0a6c116825483c719ec0fc4175986624a41bb8c47124608ac49884fb124200fc076811500fe0a4c6418401163a101c29e850f0c5e2cc41a5867506aa04c437189330fde22fc0008d031a2a34d464b843d093e11245d586d516d216ec5578689088630ec05d828d1946114c65c81e5024605ac125885d006a15ec660820f0a422e041ab84bd01fe347409c84710b1e05d20b5c4230825048e14d87110a2d027669a8d5f0a9233042c5407f9536100458e84070a7a143c3178b31069619d41aa86370c6a1b8c49987ef117e17a40008d031a2a24c449089231a6a325c1c5855b0946127c2238bab03161a244948b81006e05ac2218aaf188e13ec2de812303a62da406f8c3d0d8a114462784331946116424381e5045e063415f809d0266088c39f858f0b860a9c62e802d082a01fc619863d05d60d8c0f1864b03da07fc1458d1d08e211ec66081fa824724b431b863512621b8c49980010fde156c494892309f60e2c2238131117e17a4490822b0452148c0a5809309da03fc2268123082508a6098863504520632117c5750926167c24e422992661c243f783a10452104c350422989f60afc30f84e50139069665186d1001d05ae245837702d6111c38b40b7972e15745ca401b803a006c18e40af814a02bc2d240b3816602dc2d241938026005418e400192620004358851e80030004201892c8003000449a892309fe08a40d287e9117e186441b822f155e0a4c64182f5192e10042808b31167211fc3428b811982311c2878d5f1a6a1c1458e8c33069603b40d08bab0ada00dc1468c3b0176114c6278ca319721484100867d1a0612f4277859d09ce2da40c9422f8ee61dd42ad818d073d06960d28403125906964968c330802248c2808b31167211fc29e850f000224d43828b1d069619d41aa822f17561a246af8c4719820bd42068d0301da34d41498c83192e13ec2b6828d08a600dc2168c83192e345461d80bb189e328c65c800f0a42139c25e867b034a316c14f8c5c845f08bc201892c845f000449a82290ee61dd40c687ef064e104a114c0010729089661980ba842f0bdc28b42078b6217bc24b807b05fe0ada0f4c55f074900064968001125224840f4819712621c3c26b80ab03ee09020f4c931065a08a20ddcb3115360d2c33c86730a9a02c4335411b9262046a0c9ca9b124219ec2758c5b18ba19cc14a876106c60d6208dc199032e0cb411f857b0df503d636a86f8819b03344904093924218a401a80598af604f2000c92100b224a4000892d0456010c49689310fce233435785851056085c28c8093025603d42094093925a24c43f3870f044a00d41c68241040a0e82021c931042e14b2000c92300b2248404985d50086053400040939242248c4948bab09fe24b449884031a6a345402c8aaf198230cc10b80930a5a311c35787ef0e0a046c000814d025603e42b2813f01fe10c42094001926224b449482170a5a1fbc242845709fe13ec20188cd04561c3c1128229006a0e34000824109ea040c056818d027e081434184a505e612ac2ed83d510fe21ec37385950b3e06ec29883650d560eba08dc50f1536))))) (q (q (q (ReplayFast.packedGroup 6 0x2b45578bab0d1200942a6808d05c617cc03d81cd07ea087c22183fb09ae330401584ed095e13640a480cc8057357c1c58c8305720a34112825b08a6328c6198c5b00bd009658e85730c5e044c29e850f16622a6c1a5867506aa24840308bab0d1224c4557840d12661fbc45f8d0301da18dc31a82931a2a311c4948035192e104c2048411004a30cc2b68603198200ac26583a707163494641828d08a610b4235809d1972328c05d85ab010a0732015cb1d0ae618bc089853d0a1e2cc41a5867506aa2484491806117561a24623840d126600d44948931117e1fbc20984090822009461986030846092c01f848b022a15ec26b85bb1876313c015821903fa0f1404082668057340c20989330fde00d44948921117e10242088025084633041498c9701da2c742b9862f022614f42878b31069619d41aa8bab0d1230cc2b685bb18761144229842d0c6a0afc125841f015a00fc09886370916045468a84970056104420484131a0600fc69a8c97040a096c15a812718b603fc0eb81d30cf613b412f80b51abe05d469281f88057099c015849705ba0b8405a84b703a604142cc8029092900ae03383fb005602f40a482b909da0e2a015c4970b3203dc0a18003005200ac03e803c80cf18dc31a8c9706a60b641fa83b10122349404a846b19060aec112843d01e9017e65c8c3b001e313c33d8166804b02b449981310c5e122c08a8465004a132c1ca805f0306125c10c83c301160b5a02fc0ad007e18bc0bd818f093a15a42cc812500be063426b80f3043e01ca012c03f091604541e483c10a3a125c0c781dd03be0a6c24e859900ce04b407f814302020e8c012802907f6054c1ee408b87be0d1c2e0407387f60b5a030c40d12661fbc6818b1d0ae618bc089853d0a1e2cc454d834b0cea0d54490803f01da04c431b86351262248c494848b022a311c01a8d3516d20684030841308121044045862f02262cc458e834b0a1e15cc29e867506aa2da40d089330fde22fc49080ed0c6e18d41498c471a6a107c2118c3304960afc2b68603063233040398aaf07f60d046af83950716095c12980f301e2320c35b8383051a2e040b1811f175616ec06f81bb022e169461d86c5191a198a045c4650116153431c808d0c1217cc26983f5155e036c06e83ab068e19dc0b7852b127e2eac30684430b7a094461e86c5087e33042288c4f0866357c1c585030b9d022e49489310822122c08a80a1030a06040c184970e0208641a3808a814324a408a862f02621044030811316622c7454d834b0a1e15cc29e867506aa2da40d0840d12661fbc681892101da18dc31a8931052634546238d35192e05ec5d585bb03ba077c5578443198201cc6af838b19060a341128453194610b465c8521001e12f40b38d1d023a11c434f809d01d214aa045c34103560f0a042c0b10bf9018620689330fde248401f8635124624a424581150826018421187330b7e021403d80cf09761352042c4110812018420f892912622484209840d12661fbc211824b06320d0412b83fb0c6a248c39985bf155e330428388bf007e04c4317848b022a345401a808502262cc458e834b0a1e15cc29e867506aa2da40d08c471866180c49080ed0ada104420989330fde22fc681803f052634d464b820503fa096c090849718b6049c12681d308a62eac2dd852b085a2e0461d8055037610bc03b408584ce021410c8081078902162088409124204c408a84970116075c0e9814904be24fc01480850285022e4998921007e082c2f68599028603fc08681510b9a04e411186b701d502161f081c5025101de65186c080c310442048413081a24cc3f788bf124204c431789311252122c08a83c908ca0184046860900f60fd406d80dd068e24fc1ee808b0dda0af2030c929022a102431781310822119424583c10792104c0898b31163a0d2c28785730a7a19d41aa81a1081a24cc3f788bf124200fc07686370c6a24c44918c471a6a147424b818f03ba077c14d85bb088616f40ba8cc100ee019c03083e707c212741d2893f0b7e04941ca808509da1c3a03bcbab155e2da454d89211662143c1498c97063a13dc0a1824d0d3e00940228453187a1b1406982c701a210bc03b84bb0292328c30285bf197213b4050817282eb096c37683dd0bca0d04012815282e7059c0b5cd5f001d01ce1b9807304d104b64998587092e09f41d14127882615a2091c6350a8d047661e8c4f05f500d64918035000e1b342b583ce81df30ec34781f8806b248c01a86250735031e4a981d503a60d1434c8425082e02d413282d7018e09c4032407f842a050a01ac92d006a2eac2008b1d080e14f45b485610d1203b428789230d8618bc598834b16e6102c2e2844300fe320c1468c970526114c0eb800b126224a41158d3508d2340c2458c33187602ec6518cb903ca0474490803512461b0c317807f08d224cc000893103ae002c494822b01dd04766af8b81198219cc29084bd09de16740b381150d5a311c21082ed02f101fe4918921006a1b0c31b863500fe156c117888f057e04d201ac07f006a024e44785c880b7223c46087f9082604d42a7860706be0afa01ac6370c5e04c431a8923126201fc4948921007e1fe41158115134a13ec08e840d1266000402d84bf1056053c044849106b608c424f844702460ef40b5812d0496) (ReplayFast.packedGroup 6 0x143c06a8b310b5e19d41aa8529117e153c0768d03186633041498c47192e005c01681810212007400a856b0d7e122c496803f0d9a17fc2e684fd01fe06e40aa8449018a0c82016cb81034215b4301828d08a610b40254017806a24a4008801f00521cd4234892d1246223c499873308261a0c0158c83163a15cc55780c10a7a143c06a8b310b5e19d41aa85c901da340c6198cc10526311c64b831d089e0a34229842d005a00a423480351252004400f8735125a248c44789330e66104c34180d50a52052c2b586bf04961b3400b86d301f6125c0a1857b00ce0412016c1a10c0600b2025cd5f1906340c6198d35192e2eac2dd83311876328c65c8521097a13bc2ce816716d20152015c5290ad61afc44785c90c6a24cc45f84130a9e002424586cd0ab60c14191831f00b6024425283cf0006168401282330d8e1d443b3832504e900a600885f10825009600e8109036613f41f4401f802224b400f81310125007e490801108d224cc496803f01da30cc45f892909160ac46818b1d0ae62a6c203853d0a1e223c3fc8c47006a34d464b8293004a092c39987351982104c2e4854f0d0618bc598834b0cea0d544918aaf003e15d400c814f0a9a023417185590d8e0b5422781a107f6180c3a8824d0652114c133842d0dda12fc06c80f117022eac04486db02fe1a8c217804a803f009458e8573080e14f4287801108d224cc496888f006a24a42e4862f16620d2c33a83550c6a1ccc39a84130d0622fc660829301da30cc1588d03188e34d464b8029163a15cc54d84070a7a143c0088469126624b44478929124200942e4862f16620d2c33a83550c6a1ccc39a84130d0622fc2a78cc10ff20a4c0768c330562340c6238d35192e0c24319855b0c0e2e040d0823109be15b43018bab12462abc048853b00b6171c36d817f0bfa000c217863d049a328c229842d0d821a8c36c83a30dda125c00f81428053320c0268c83163a15cc203853d0a1e2cc41a5867506aa24cc45f854f19820a4c07682b11a06325c1188bab12462abc344856d051a114c21680290c1600aa014cb1d0ae62a6c203853d0a1e0d2c33a83550d12180c6418921192e0c741ae85ab039a328c61d8cb9189e148433d84bd02ce11b42ce8d091a3e34b419e815702b219b41978d29090207ec0148472809b07cc0d080cb0ada180c1468453085a00b4305802a809718f403b402d9abe320c31782931866340c6238d35192e0c742d58ca31972148425e84ef0b3a059c33d8c4f0b7630ea015cb1d0ae6101c29e8b31069619d41aa8bab0d122abc4918c831a06325c5b485bb187608946278ca31972148425e846d0056317405980af0bfa1ce4292853b070e0e0c35b82588057320c6818b1d192e19ec0b3859d1a12347c696833d02ae0564336832f1a5212040fd847303762e02014cb6908350096008888f125a04d200fc0ff005a166435e868c802324b449180110c4a0e6a008c061163a15cc2878923052624a42458115188e34d464b862f1662044c29e80250d9a15ac25d80110c7202341718aaf0b5e330433a8bab03160d545b485bb0d122e0414b80410c2e1544339844305a61ae43068c830882047414682251abe059c22981a4802300944918929006a10340088017092d004620689330fde340c0158923004a15ac49486cd09762c742b984b30c5e044c29e8435166204c431a89310a1e045462380351a6a05ec082841f082a007c6198aaf0b5e19d41aa81e7002e104c20889570846092c15f8cc1029614a400889230ad624a4366848b022a0b7401482c3038500a616e8cc11866007c491856b12521b3425d850f0526122c08a8c471a6a325c18d8bab006e1a2422185bd1876114462784530052005402581bf009e112402640298526325c18e81430cf600a42198267194619641548cb9027a059c07d816a802301cc1fd803d014617f4227805f01f61c0c008813c80e714a40a58cc1186622fc366850f022a311c64b82d707ea01cc10f83b10122064c5d5813d1a4a0fe422780370d122e0407d8b690dee320c2de8c3b1abe015414681f880c3018437a841280c324cc206404d895a12a200bc48b002e007410c82df00fa00c61fd86268057248c012856b12521b3425d81310c6e18bc31a89310916045401a802b011a0b8c2f983f504460fec1a38341006210342098409082224cc45f80810ad61b3425d804d030601842d886ed0392029c1568396810305ec21182bf0a52070a030c56b0d9a12ec030804080632184434874e80572c742b9862f022614f42878b31069619d41aa8923004a15ac49486cd097612cc21a81310c6a24c42458115188e00d42068413081210444998d0300561fbc20f84231866092c19082bf03ce33041e9814b0a520fec1a081a1007a15b405185fd00be03ec13484490af604f41608031037e01f649988bf0d9a001408581fd012205b41c185b504b101ce16b83f5043e08641da83b1011e050c09e80f7020e067c0944067808a04f2030c2bd057217bc1c5405f8cea18dc31a8d35192e357c1c58c83051a038c5d58603006e03ba01ec5b30a760e0a015c48b022a05ec01382a50306125c10c83c30116189a012cb1d0ae618bc089853d166204c431b86351262143c1498929022a311c01a8d35192e248454d80ed007e0d2c33a8355081a24cc3f780610156)) (q (ReplayFast.packedGroup 6 0x21743738007060a181c0158003015e18f4306860b0c7214cc002809102150136496888f026900c62878b691702311c64b80370ce630ec3568c4f0866328c243402b988e05142c786a90c1a00aa013c0270526325c6418bab006a248c0438b31022600b40c58b1d0ae61a143448443051a114c55785af170211a4681893319820a4c64b8c83044a328c65c81e51a2a00242878c471ac234d4007852102ce12f408e8d1d08e215246968d251a4e21441f285330c1a2da43394027925a311c5d58b1d0ae600d400489291246021c08986850d12143c5988aaf0b5e00dc2de818b088634d46b0846919822e041498b690ce630cc013402d8a1e2c7401840279a2a325c61d845108a6009c6818933192e18343568b95172e02dc30586390d56156405181f8803719ec08e80b3003600b201acaaf08d224cc026892300522cc41498c97125a03b46198bab163a143c01a86890ada311c301834b001224a42dd8c3b08a2114c6278b691982358469a80590a9a02c42fe867b0866328c0fa804b170101666238c4f16d22cc4619892d1536143c58e89290012358469a8c9707fe1ab42198ca303ea012c5c0402980520d4419d8575057d01561b98106809b24b41498b1d0a1e11a44998009124600d42b984b3080e14f421a8bab0d1207ac6818d611a6a2da45578cc100aa0024557892308d2143c6238d610099015602a8b310c5e22541a8867f0aea15dc3998165082501566418a9b080e2dcc68a8c47192e0d2c0ca8443044a0a346518453197210b4290800f097a059c68e811d08e21a7c2a4854d016210e2027c62f112a19fa026ccc1163a2a6c2038b69052624cc01a8573096614f421a8bab0d1207ac68a8d35192e30cc2b68603009a18bc44a83510aea123a026cb31069616ec61d8c4f08a2114c026869f004d01366818933192e153405880a30bfa078a013cd03085a30ec6278c97023a10cc651865d1a0624cc0c980af0ca2009a025cb31188e037c31e801b008b311c31e81bb016614ca01cca9b1242047433d822902fd00d62b984070a7a1582018c037155e16ba016c3630d3d00ae26d863c8053166c31784c10ff60fb2013c2ef0b1900962e586be803f0d142108221036d00760aa812701ee08140d7813c802f082403281428023081432a40099252122c491893100220024366800b01aa24a42b586bf05da045427c40098052005c3fc802b1252004400b87f9124624c4490801d004a00d43178131003e063c4908017124624c40088345001200d4098802712620a1c0084027802a12ec01386cf093a1fe445f892d08d2166407f8413074613740c84027926619f200fc661003e0e7403588bf0daa24cc013807e80570c9c20940298e0a11a44994027818e143200fc661126210dc02386990072007c13d809100ca03941c1841309b900961768185030201ac36a807e803f1504176827f02ed007601380171252004449189311242007c0128011126200741a284e30022248c0c78035095618d431b855b0052024426280950e8e048a014c9290022005c49883450ff223041ce822105a10096499867c803f1fe4460839d003a223c496801f012200942e440278cfa24ca012c6350c6e156c04a86970245007e4968345111e1324168828104fe172431781a30c6100760088931047a24b200bc0111252248c245811504420ddc01a8931068a0bb42a086fd002a005c0c78375098a1d0c3a588770825005e00b86e50c5e0bcc18c4017884205ec09883ea802b02b418c4011802218941cd89228023007c36680110016248a008c01f002e1ccc49180110a52063411b40118cfa340c00b8cc10526325c01a89290022007c00a824b1266248c2b5801d004e320c58e8a99080e143c2b9853d01aa2cc41a5867506aa22fc35f81a11866311c557855303520894259843503ce15b4146845305621b3469a802501220234209854f000a1a340c081090c162cc42878b8103522da41f48399080a071c07f811d025217645d5867902bd009600e8929003e1b3433e8933117e122c491856b0d7e0094494867d126622fc24580170022007c49689230ad61fe400e87350e66092c00a86cd111e00d411982d50d8e0fec3a88028800b24b40a1800503fa0b2432a838300de00c2014c41312ae153c3418329007a099c10286ed0c2212fc16480e0804f1fe449988bf0ad6002418488d700520dbc3e387870f921a4413b81e8803b007c008867d1266005c39a8733111e007429486830625007633e8d03002e33041498c970022223c00f8933125a1ccc39a8929124600746418c47163a15cc25980151532101c29e84351866143c06a8b31069619d41aa81e70326113c1468453085a1b340c281a10c0616ac6518cb90a4212f4557856b0d7e154c1258d3508261a0c0a581a91876313c33d81670b3a13bc6af8115020a009c02280fb076e0162014c9330b6616d42dc85b7097e123200ec933117e1fe400184130a9e1a0c3038664802f0044496888f0269005600f8011111e1fe449480350052092c399873508d224b44998923117e122c209856b0d0600ac00a814f011a0b8c03d86d50d8e0b5415c86cb07f60814376875100ba12fc07f80d901e20d241b38441087a126c3204015806a24a4008801f00521cd4234892d1246223c499873308261a0c0158c83163a15cc55780c10a7a) (q (ReplayFast.packedGroup 6 0x104a004c00f088e1124012850700121b3413582370ad618d40c683cf057e1c64003874e8013311c61d8c4f0ae6030429e850f166216bc33a83550d12320c1128d15153600e45b48c8b00963294368847708ba14840f2859d097a342468e8d1908e234bc23d833d02ae0564336832f1a523494693851307ca21441f380090a660a842ac82fc804b311c2878b310b5e030401b8c3b189e15cc29e867506aa1a246418225170203b42b6828d022a000c02682f5090a345469a8075069e0f040ee802500122a6c01c817f16d2322c0228ca50da211dc22e852103ca167425e8d091a3a34642388d2f08f60cf40ab81590cda0cbc6948d270a2614ac42883e7053214cc023400f98762c742b98aaf018214f428785af0cea0d543448c83044a03b42b6828d1a06311c660804d1a6a35841498b6908aa19cc3568c8b194a1b442e7800f1a4a349c289847707ca21441f38118800b24b420640019262000c17a8055125a24a411f800500ba02a405580ad08d200ac2bd893100060bd402a892d125208fc24280051246017405480ab015a11a401583530fa604540008641095e053402c82bf0a8a0e1c16681b080b3000c17a805900b5017e28386a48057000c17a893112460d443e9848507220454000803f0496090c196870f06220dfc26180ff00b20d3c2e183c10056088c0c7802509561d3c24e80fd10b60334096405d9252000c17a892d047e0f44190805900b70b2c2e140598846104a002c0051259015602681bc80a31b9c1e7404d880624b2000c1d10001002600483db09ed011e15082fc806b126410e813c806324a4496823b03e212bc031402f82fa0e8a016c56f013d00ae4948485022a12bc315807500c612640178070803f24a40cb829702210076496867080332cc433c817f172a2e5c05b863d0d561692006c49903ee14fc00687610ca9005621080470d3200840c781ac8027012401040118baa0dec0c686d6801b14143ab82230a4d002627b83e101cd000e001892d0805000e00186250726248a001c003124600244988345001a08f4496400d802a0d42004c003001a24b449885a9047a02a400481310622086c25a83ea801300344968003001224d4498824f12520d14110801f047612bc02a863a801b2484491800d0c5e1772006cbab163a15cc54c84071242248c34286890b2e2e042a98009001a0a4c641850f0006358469a8c9716620d2c01b8443051a114c4968c33051e02ec61d8ca3197233042908201081a340c64b8521097a13bc2ce81670cf60cfc557817e801b002449a89290912000c4918931068a003400489351262000c1a289290912004404684c90026093c25780308027002449a800312620d14496823d00ba24a40ec80110912004c00c830d05d20bc42d8808d099217ac49189210d9a15ac0188199079e12bc18886e5009209fc14d400d86ee00342108221022a14bc35a83710bf200d430083c7062224840248083092e021c14d4011801224d4001892d1252007402689330fce014454d8011125a002449a80030b5202b44918351125204ac02d4011802204c419384128023000c4948009126a24c40ec8345125a08f402e85a909ae086c16b82e7009a340c6608bab163a15cc55780c10a7a143c056892306a22cc42d7867506aa1a2401b8c3301da15b461d857f08a200ac2168933007e00b40a88661031e0f3c24e84c700221c2c2e386da805b00b44964051801224d40018929125a007402689310b5202b4491823d06a202a401f824f068a01740ec84890d9a031402c8009126a000c4988345125a08f402e892903b21224087812b0976014202cc4d70ae2086c16b82e700b204c41e54059926623343f3892d0b32049c20980ff040a1c2c1558655108208240e882c901361982026c931049e03e4026401d92462484366801d0c5e0e0200ec92312421b34005805919822eac58e85731532101c49189210d0a1a242878b31069600dc61985970ada30ec2bf845100562e042a98009126a000c49689291ac234d464b805b005a05443058aaf0db6007465181f516d219e2016c931068a08f402e81d9091200b42108221053617e4142804900da0ea202ec931093e0c6a02dc931068a12240cb842104420dcc02a83cd0d3215e202cc92d08190146330802d09f10136498815d0b5100b60c2802c806b0d1412786008063023402884cc805b0b9c186402b992e114c149401d885e11f42194011815224b4001823d049e002449a8345007e0a3c68189331ac234d464b842f1946121c29084bd09de16740b388cd090614bc35984cb05ce007426386570021009e3f381bc8007000c31283931245001649a811b0085000e0018293192e320c01a8923010e062c2348c3317562c742b981130d0a1a242b6828d08a6311c3018b311702340c28780091ac234d4660842d155e16bc01b80311876148425e84ef0b3a059c3568b690ce5000e6198c4717562c742b980351246021c08986850d12180c0c5856d17022cc42878c97005a2abc61d85af189e11445b480030ce6116435684331945000e013803508d224cc4918cc1188e30cc00489351756021c5988113005a30ec6278b1d12522abc2d785730d0a1a243018b810ad6233429a87e70d9a143c2448d611a6a325c5b485e10ce61ab42198ca303ea013412582bf0dae1bdc34883cf02c6) (ReplayFast.packedGroup 6 0x14aa00fcc471866145200bc01708d618340108b95172e02dc0ed86ab0b4a00c2009c92900c6004c490400b9256248449386cd124615ac005818f079d00460c38667000a016c00f400b9242248c4928063124e18ac048892b0ad6002c016837b031a191a005c9251242248c493892b0ad61b34641800b000e0f3a005ccc1001224c4031800b125209146818a99155e24844918553124a2e04598804d00da2eac28785c50802003c29e85610d12249c0338b1d02fe08942cb8443125a24ac2b58115090a06e414b8011188e19a4002842d0fa634541bf85b50b66010c2fe803e802324c44948925022a1214210823d0022005402482830072126401d83d2802f0894002842d08d600840ed801b00d6184c290805b1866025a005c929124a018c24280090c560fbc1b98022801324ac49089270d9a248c2b58929124a0454031848504d61afc11b8055079e16040c6800704ba002c004844b0882004c3e9837b057e1c641b4874f00ae017a004c7ef1256249c49086cd124615ac02a858104ba01a4492826b046e06341e78007002e002449486bf117e045403184850c5602443e982bf026614dc1bf84d11282157c2da82590afa056a011c06f059a190c011406f859a0c5a009c6cd032e066401a801280db003c0d3400585260012018c6670036016c018401f885a148400f403d8a42017401e403f88d6199c010805b00d900f634a846f0042056400d806b007a00fa036c52100da0562018c58900d5007e309802b003e01ac018406d8c2601ac00d403f9a5e00fa00fcd2d003d01ae696803e80b330f42bf40219a6a0082025c0590095015602a892a805f07ac0174069916e236445a4067894e24ac31285e7037a1fc42b34063924e018c49689330819018e17a8062803b08f400e40439a4a349c28988510a7d007634d801d0a71003e007804280cb3494693842707ca0192031c921124624ac2b5806306f2249a032c8510a660112031c92b124a000c4934035831e172c1e74013924a004c01a4061917e01541fe403d84c600f202ec4750dbd016e14984e880b3013437840558c6a0f2a028c637033500960b8802480972a640258920808f2a644908923155e011a026ca990e0e2482025c923155e154c20740478aa61882022cc330c41010e200836a807f34d419e403d9a06142a01cc115090a0d3c1e080688063006c0ac400f8a1e003a014cd09005100be619856c805712f42364029897a347a012c4b3086900866b0834c803f3584215401b9ac210a200ac0151249005e028892a8023008449240098d2224aa000c001126624b420640018006000400480111245000600f802910ba18d43128131003624c41258009004a030c0f88469125a031405c80bf00060bd44918929010e15ac36680010fce1d143a182bf007a151425d83830cc216d400b84bf074a00bc10280ff0caa0acc03c859904f217bc251831a8053002401286cd08cd009600f824b1262006c1a283d2803f24b4000888f0269006e00182f500121b3400087e7111e1c7c496801b015a02fc49187130fa6007c39986d7079e21740c680070a8a00f43a880d9097e0e9401781370bbe14fa00fc001125a223c09a401b80021f9c001871f111e0024366801b04961ccc23483f707a6248c2b586d7079e21740c680070a8a14a43a8803d0706036425f83a5040a04dc12c800305ca0b1415d401b8002000c447800912460744343400f839e1a02004c413124624c4007824f0012092c001804d05ea00043f3801f003602a4056888f0e8a1d0c39987350d0615141c3818f084224b401f823b062200c200fc8910c5e21d200dc9310012003c125834507a5003e026800100121ccc4478003001e248c2ea818d091d003e2098c47009a0004619800312521f9c0de8b1d1536248c0148b310696101c4968b690b7630ec6278c831756100429e85610d120894076856d051a00242348d030e6a33042878d35064e18d40648d61155e006c6458ca50da2117429081e5097a13bc2ce847700962e02004c92d0002223c09a4001925a00044918003009a0dec2ea800913921cd434184128013000c02682f500020dec49489230baa24c40c6867f001202ac05684cb06fa149c0c7800e8013000c026800106f6248c2ea818d0012063c1be857706020c9c20940099262000c02682f5001200041bd892912461754027818d0cfe0454242801f0e1e0f4c16682cb033a1114293400f859e087c257819c8013000c02682f500020dec49489230baa24c4027818d0cfe04542428009015a132c1be818f003e040c26b4009809a0004001837b124617540c680090dea104a004c00305ea24c44948653065a010a002c28d08a900060008375000a0ddc4944005925a000449187f30fe216fc1a88b31170210340028c3300021fbc5b4850f155e1c3459c868116e62eac58e85af032a003a002c625042100064968003009a0bd44988001000a18bc1938412800b08ec4948421000a02a426584d70622174c276828102820a6a002c4e10946104c0028615064d00162708543093e0d0c141829b040e17bc10b4001809a0004317832708250006026800305ea00040de8b1d0ae62abc060853d12461f4c498849f09460014681892d01da30cc4948bab1982320c2878d35166216bc33a83550d1215b41468b81006e00240268615064e)))) (q (q (ReplayFast.packedGroup 4 0xdc5988c830a2a05fc1128097000a016c2168521005600840ac801b00d600a402e8b690031009611880610c6e0f2a006c00701321754006402392421b343178380803f24944958921124615ac1a8401796d20092009cb81163a143c0bf4011801e143c01b400d92420dec2f0813e8017248c11a8032801324ac0018925124218bc36683811245001e003892d0805001e00380090c5e24aa004c9271242001c2ee8922800f001c499892d0819001e4928007124e000c4954007953224844918553155e003c2008bab0b2e14f42b08689124a2e04598804d00da018c494800b16d2012c2b18443124e24ac366856b079e001c4968931065a00246608d150026311c2de801f0022248c3e9892900c6066449086cd0ad624b42ea8535119a0dec0b084cf031a18b415f814702d2003425740119906005c112849f0946019c58e850f0022340c2064011800a10b4008817f05320a7412b8c33008a025c02d803c8023199c008805b00ca00f200bc92b124e002c54c84011242248c2a98aaf001e14f42b08bab0d1224945c08b31009a01b4031892916d2012c2b18c83044a0024242893104e6340c496832d06361f4c2cb84430d9a15ac1e78007006a330408a8d15000a10b400b8043014a16d405183850082014c04882b70366117c1a383410382) (ReplayFast.packedGroup 3 0x18fc17a89330ba2080c15d86cd027604bc16283d2800b0014496840c800b24ac49080050ad6248a002cbab1532100455789211246154c00786850d1224ac1a88b31009a007c00880170c4a004c02c8b1d0b2e110c496800d051e001c3668009126600941588d03170224a46608c330d92061c00c8c83000a199c216805b0a4200ac0108159003601ac0148cc1190601746198b310a1e24c44968015003a2da402340198c6e18d42ea80d6802f248449586cd079500366238933000e24ac6198bab153210040138b1d080e1a143448017005e007c28789210d9a002401282b11a062e046608923155e07842a98023001a)) (q (ReplayFast.packedGroup 2 0x11a4004892b00022494499804f0e661cd444a892306a215d40b284128013002449a892d12560004492892b041a18bc25c400988d224ac0008925126618bc004892d0805002637a8412800724ac0048003124d00264958921124a1a4c1a88922800b249c490892b000a24d4003800900a21fe44728931125a) (q (ReplayFast.packedGroup 1 0x2400540059242074449180070012223c001868712421b34002886d0795002600280090b0624b2004c003000e24b4490861d12561b34028813a8003) (ReplayFast.packedGroup 0 0x249c00089210006248c2b5892a800724ac0018005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400900000440000000000000000208010a400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400900000440000000000000000208010a400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400900000440000000000000000208010a400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 85, 87, 92, 103, 109, 178, 182, 204, 207, 218, 235, 250] 0x40008000400900000440000000000000000208010a400000410200040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 54 ≠ false
    have hv : Q7.OrbitH7.ext p d 54 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
