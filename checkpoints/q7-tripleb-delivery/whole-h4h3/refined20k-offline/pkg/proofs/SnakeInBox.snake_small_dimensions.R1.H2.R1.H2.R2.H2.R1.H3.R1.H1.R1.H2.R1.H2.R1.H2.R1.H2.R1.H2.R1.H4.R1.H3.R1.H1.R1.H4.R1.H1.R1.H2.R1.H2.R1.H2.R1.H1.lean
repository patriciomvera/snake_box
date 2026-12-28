import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x19a324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xda1942682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c22844f899) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161ef)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1da2b45288d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10e1e9)) (.fork (leaf 0x11518f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2d459895) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744888d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda19431845) (leaf 0x120890))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61b43582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1da39452865)) (.fork (leaf 0x2022043f879) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1111f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219422825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6604c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d636c668cb)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2444688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b859)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d452895) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744680d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1a232462889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12581a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19631c61883)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d8d3)) (.fork (leaf 0xe618c29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043e861) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16e2644b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742681d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x10f1d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d89f)) (.fork (leaf 0x103163) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21742a84d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239c53867)) (.fork (leaf 0x19226444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ca33462845)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e891) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba1540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043f841) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1a432825) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239454869)) (.fork (leaf 0x11018f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c434851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744688b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c638a7)) (.fork (leaf 0x15623445883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4e821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1101ef)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d452895) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c821) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043c871) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da394668c5)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c69857)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e434859) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15626c45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4c821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xda19426845)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846c8d1)) (.fork (leaf 0x104a07) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x15226444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63857)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023f460881)) (.fork (leaf 0x1422744c821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1b432863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043f861) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45588d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x10d18f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6704e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1722d4598a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744688b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d1c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16626c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f89d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10f1c5)) (.fork (leaf 0x1ca19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10d1ef)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45683d)) (.fork (leaf 0xe619c31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21a433829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2744680d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1b232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d459893) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043e841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee2dc53897)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10e1dd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1111d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f891) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xee19c31827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4778d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10c163) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc31853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1d432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224447889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459833) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec39833) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043e879) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11218f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52895) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e899) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1111c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0x120810))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61b43584b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3b472865)) (.fork (leaf 0x2022043f87d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de39c53867)) (.fork (leaf 0x13623c45883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x103145) (leaf 0x1121ef)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16228448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10218428821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x10e18d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x106a0b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762b45582b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3946a8c5)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162a14ecee307923b9214dc3590b0d0a563498b40851b3adc765414f9e56053c796427f9f8a09fa143c4550b010a0e5db85888503112c2c1426384c63f3a13fc2631f9909f65198a3116b509ee21a8b4a84f32bc45738b5a84ef232447242758b2e162a139ca29169909c640e881684df2bc44368b2884db165c2c2426b87362e941ce4267968614d40d942659ede132c7b842639f92054c7e5425f936a1abc4ea825484bb1f243e3813084ab23244cd425395e62d6a0dcc1b91685094640b8bfb101d093e3e08af71019093648f813084970cd45a5424982a61712123c585169d091616a82cf025d090e56a8abc84830f1c1e18140847f0f142d383b6836706cc5a1423d95aa2b5c1cb423b95862d3a11cc4450b1908de3768b3e846b26b44d28b5a84670ddc1bc812e84631bc459f422f8b661602116c903120e04c2115c37306e204ba114cb3f083a01ec072422786760d040a042259fd63fea0c0c1811c59088e0c08e2a84430604714421f8302389a10ec1811c49055e0ab8d408437055c69f421982ae34f210bc1571a7508560ab8d3882b7056c699421382b634c2108c15b1a5d08360ad8d2c840b056c695416182c234520fec1611a2507ee0b08d1083e7058468741f182c234320f6c00b1a0907ae0bf8cb483d305fc65941e782fe32c20f0c17f195d077e0b78c9282ef05dc64141dd82ee32020bcc17918e9060e0bc8c7282d331940c1816918ad075e0c18c5283ab2cf445341d3967a19220e8cb3d0c8d072e59c863c83772cec15a41af966e0a72091cb37024506b61b6812e83572d2c29681a985620cb20d3c7250e4e2d6a0cfc88f146a27ea0c8c1470cea2434336418f9c7e39040c5c2b31695060671080011c4505ee40d881d103e20840a188f711f62d6a0b9c1af168505c66458c8d02db1a045a241619a120524685415b9a4e34a409fcb43027e1d8c5a641599a2e2e1468c41579a6a053469b40b399ee33d46678b8119a1002e0058ce519e5002e0c580b302fe32dc0be8ca902f632640bb8c8902b605640b0816d02e2055c0058ff91fee3062005c00b184d055e0ab8c3482e305c461f416d82da31320b0c16118b905660ac8c6c82b705cc63d40b382fe05f40b7817702f2332c6668cbb196a32946538c9d192a320c63a818102d2056c62a8c5718a231140598c42830331940c08c60831705fc0be816f19c2338c6678cd1030e331c65a8ca71926322c5bb8c8c830f33446678cb916fa32ea0c1c18318820514621418382b631120c0c701168105fe655814b195905f60b7817b192d05be0be817f02de05a40ad8c6718d2318462a8c5718a231140588c4282ff05e463b417d82ee32120bdc17b02f205cc63c417b82ee321a0bccc6f000631c20bbcc7d028e31fa0b9c15902de31aa0acc16102b2316a0b0c16d02c2312a0b6c17102da30f20b8c17102e63fdc7fa8c1682e7002c612417182ae30ca0b7c15902d231620acc16102b231220b0c16d02c230ea0b6c16d02de3fd47f98c1482df002c611416d82ae30c20b4c15902b6311a0acc16102b230e20b0c16102d23fcc7f88c1282d3002c610416182ae30ba0adc159186e056c0b08fef1fda303a0b0c00b1839056e0ab8c2a82b305640ad8ff11fde30420adc00b183d05666168157967630a2005cb37183500260048bcf001505560048bcd0015054e0048bcb001505460048bc90015053e0048bbd0015001e0048b9f001500160028b6b000d05360028b69000d052e0028b67000d000e0028b65000d00060008b63000505260008b610005051e0008b5f000505160008b5d0005050e59e8b3916ad050659d8b3716a904c659c8b3d16a504be59b8b3b16a104ae0058b31001104960058b2f0011046e0058b2d001104560058b2b0011044e593800a82232c94005410f961a002a086caa70015042e552800a8213277c005410793ba002a082c8c1000d040e45e8006820322ec00340ff916e001a07cc76f000d03c63b4800681df1cfc00140e18e7a000a06dc6a1000d036634f800681a71a6400340d18d2e001a066c695000d032e32e8006818b196400340c38cae001a05ec655000d02ee32980068173188400140b78c3e000a05ac61d000502ce30d80028163186400140ad800e185c00240a9800e185400240a7800e184c00240a5800e184400240a3800e183c00240a1800e1834002409f8006182c000409d80061814000409b8006180c00040998006180400040978bca002204ac54d0011024e2a48008812310fc004408f85960012046c2c90009021e1638004810b0b14002408385860012040c2c1000901de15d800480e70ae4002407185020002037c275000101b6139800080d70564002406982ae0012033c153000901960a8800480c7053400240618296001202fc11500010176086800080b7041c0004059820a000202bc0a500090156051800480a702840024051813a0012024c09b0009011e04c8004808b025c002403d80e2000201bc06f000100ce0358000805f018c002402d80c20012015c05d000900a602d8004804f0164002402580a20012011c02d000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x5dc6b8400b82ee002c6ba417983ae35620bbc43d03fa086c109817902ee348a21ec1d71ab910ee0eb8d5a83d73f540f542639f8e098a188cfb506210d8e7d8836282a33e340a844399f160542184cf8906110c5e7c3830884473c6c11142219e3208820a7cf17029e0c5c792414f829e3cca21bcee7086b3b44218cebd085f3ab4214ce97067f3a0418dc18f1cd9086671e8218842f38ec10b42119c72084218cce350419063e10e8319063638cc0c78e4286370c6c72843198632397a0c0ce03030107ce70081f283c337fc0f0431d9bf6077210ec425043a0c746fc833f1c110c7618e8e16884b378c20fcdcd083736dc20ccda3082b364418fcd7b061b359c10ac1f11aa5081667d818283e30c4c1868215040a346c67c81f0861b0c346a3431399ce0c3e65e8cd282e331440b84225989e05c20f5c22503d60c3c7f041eb83d63fa2112c22506260c3c7ef431383d63f9a0a8c1511f420c4c7cb415182a23eaa184c3091f3e0c4c7ca430982a23ea2111c223062e3ca2111c14f1e6d088611083171e4d08860a78f34843f087c18b8f22843f053c79842198432087c0c78e4a843f0c6c72c42198632399a10bc2170432063c72442198636395a10bc3191cc908461088217031e391a10bc31b1ca9084618c8e62841b0834108818f1c89084618d8e52841b0c6473041818302083419f8e10841b0c7470f41f3844607cc19f8e0e83e70c7470e41e18442078419f8e0c83c30c7470d41dd843e077419f8e0a83bb0c7470c41d783ae08640bc8d1f0421075e1868d4a8307060c10b820d03e634720c1c30d1a9105c60f0830902e207740c181d7063d0dde3ac8b44822f05240ba8137022d05560aa8b1e86672d342d7833286b729bc29e8b4a860b000418242ff86ee0bfa151c335168d09be5a78597054509b61368b4e80eb051c03d835b00e90026004826e88270ee45d583ba83231b343d98190881b014c02283b68813011c02a83b6880f26645f289a0880b16245a744038b022d3a1fbc58b169d0fae25a8b4c87cb1f9c5a243e18fca2d12003c00710e90f7e000887e87bb28b45a643db944e2d320a9c15316290f665128b4c87af05542f340e981d22cfa1eac6e9167d0f4e3758b3e879f20ec5a343cd906e2d1a142c00105090ebe0a48116875b051c03a40e381c62cfa076c0ed167d03960728b3e81cf039c59f40eb81d62cfa018c145006106d60da8b42875712dc5a643a9897e2d321d3c4bd16990e9625d8b4c82bb05340ae41b183622d0a1d1c1490e850cbe1978b4a8743055458f4337866e2d2a196c32d16950e4e5618b4e87230024594438f95762d3a1c6c83d168d0e2e3f18b4487132af45a7437f8b062d3a1bec70f16810dee0a3866c86f31c4c5a043758e122d021b9c70d16810dbe41c8b4686db20d45a341fb801217b20f3c4cd09a62d620bcc1fb03ce33fc68080b3168233946748cd502f20ba665c86cb1975079e67281e685c70b8c174812e86d32d342dc8b4d027a05f21b3c9971806267218fc31f18c5079e0f38cec86230c447df436386223ef20b8c171191d0c261848c9e86af2d1440f87e686a329d453c8252869f3e6454b8f9a86973a4c1a18e94869337244118dca868327445a0433f9c0e07b4702433d9bae37245cd8dca866b1b1c41a4333856212fa0dbc1b716850cc64348b4086532b3c5658b5a864f14d40b2850086432c5c31f41ed90e22d020f4c6910e11077e1998b4a830f1e0c3c2813082ff12e45a6417d8a760bd20b7c1450c4905865a287eb17d61f9a038c05f00e204ba0adc90d121204c20acc3c507822d620abce9306a23a5205fc99b180e265a005c1590642055c0ad81771a4a05840f481df001605bc0be817f1a0a341c0c381ed197632e467b8cf51916323405f86d1167d07b66498ca703da32ec67b8c9d0dea2d020f6ccb5194632cc6648cdd19ca33ba0efc1df198607b40598cd883d307b405981e919ba33c40058d0686430c346a741599ac2357c19081591aa10c860bb8d210426086c0fec30d1a9905de0fe832103ce33c40bb81e919bd0c8668181e719ca33b20f3c17719b633640c3817982d232fa0bbc16903be33120b4c1e706420c9c0bb8179063e05a2193c17119210c861848ca0863f2d2c5a18c61009e317a18ece13000e385218dce4d000a393a18cce5b11a6397218bcf1d04f63c7a189cf91151a3e3a188cfbb05e23ee2187cfdb02aa3f720f5cfe300123f920f4c1df199207ac184817d1949077e0f4830f02e2077a187c309194505c66458c8d02e201fc59f430d9a862d1c3c38d44861704d40de81b68613326c14a8c9c860f2d3c56987ad15850c1615582e305090c0e1788ab30b150bfe33886750cee2cfc2cb840b051e0e5a17ec7e916890bee0448140835b0da40d642f78b0e2d3a17ac2b109690bce0028a4b09c90bc65728b4485df1bbc59f42df898e13240a042dd88c2117c09742d98a0e14445ac42d7969609ec19b42cd91ea23fc0a140d196821c3406887088597165c225858c85933dbc51c8f70858f2d3415484c7058b12fc5c484b884db0d6413642c392421b344cb424d92420932160c8c502610afe35789a2857b1ad4490899885772d1c43487c110750ae65c381b4856b0cc45a542b39afa364a13ac44504e9094e5748252854f14ec19941519f4605447d242a38896)) (q (ReplayFast.packedGroup 6 0x3ce4211821e829f108c0a7443b844a10ea18cc52b063108462958210842f14ac10b444f8a56113a0ebc22503ad17a6112817882ef08940bb4419844a05c420c431f844a05c418f41f182e208940f84415844a05c420a4215844a05c410a4205844a05c410240b3844a05c4059430d844a05c41868dbe8873084c21c415184260542184c21306110c5e109831688f33ce423c44779e7211da110c4230441088e2118f0b0445179e79c8f408bcb3ce47a145e393820e822f0c13b075d00a60ca80290335177e13d89d116960ac41d940eb968a1e9c40f816081d303ac5b680e88bbb244448981308bb733dc38e8cf48baf3aec14e81828bab2d1c3e08b47057621a45f788348ba712ec4fe45cd9ef23dec1648f5d1ec5172e0b882251aca08522e2c9ab1331170e09e81b68b8339fc5a58ea11d4616fe1a58e871cd239ca2dece9d1d3e0d2c734842487cb084c7b483e50902054418b85b584c616b61b1827f03d516a64078bf31019169e3d78b448b4b207c343881089b728e426d8b4c8b3309ec19645518a6a150c464843d94f629c21a7c88b13ed002e112843d001607146b1400b83ae002a112cd1706ee3462109c34f169a084c5a1417182e2154459f863b0449108e7878f0d0846270c59f41eb9fb207aa2c7c6c10d160dea11dcb4f15ee08ea2c5c52d0a0116265a682b10b0f14b41f543d9956e0f620bec17d169909d65a785af04e9161673f8e868b0729345258142895306f42544581936e102c20342a796960ac415344e38a92138c0a0457f852a1a441db457b84f627441de453f8a7e14bc53845798eaa15c644489f68adf0ac421683bc8adb0df405e8374820b050c268888f020a23b2177cb3f0e2e18cc1778bd707a50bbe1778b3e82db05b433f826a8ad714bc2804569950a239a0aaca7f02a9159e14782ad855a0a12148c29113ee29ea01cc0390061158e09f81b4868f0d1c0a043e59ef23dec1328f5b1ec5060e7618ed71dd905a65a283e117ce0f92059c1690166060a2aecad31689155603e848c8aa3089402181708a9f39cc74344098d1604c2013c0e901ca102401381408a9b3dbc5268f708a9703a401380e48a9301f41e3826a838b35dc0e28d788a8f0504246803b09c905fe5a6817f17520e9a2a2cda11b5114f60c583bc81e3204c078880c8a732a0c5344537910e0f7a299c2e705c204ba298cb4d1eba099423e8f671ef207f2295ce2f112a38c2211cf0d08463c3a294c81b0a4913d640e84f48a4f33dc67a80f501f60502292c82116b5148e02681628a3b3d9c7bc42139f3214fc7cd41fd88720c5c131836303fa09fc109451b903e050a28bc67d127d03e64fb80f913fd05be314816e8a2b29ec065c89311ca032c47642ef8c661c5c177450f94f6081a284c50d064d1416346837a81b30e2c06c82fc840f12ec26842018402081c0b94503815602bc09744fb815602bc24744f9895e06da27bc5af0b760e3a27ac75f102913ae1f583b3027e0a5412844e794ee29c2073cb3f007603ec07344e5832e2e0c0ce44e3852e0f0c1cf44e186da2fbc1e744df852a0dd226ec77b0eee04c226bc139075d134e0a6824081b71b1c59f88470e2a19e44da823681a7034c06d837c84e31d7c13844d193fe27f444787550285040e4fe810313ed13364d389b304f9132e44483de898b21143be883e897f1a1c40f84bd902e2fb440941cd8b6616f41c741c7838e073412044bb946a28dc0a144b988aa2b4c1c444b582da2cfa259c1ed079d0ae65a182b9036512c657b8b4c895f09841348b58895b1274246807d04d5058e01a80af02c600c2255c2af050909d613a8b4e895304840cd44a790d220fa252cb4f0b66100c251c1e503c604ba250c1ed06d9127e4328841079d12760de81c10481125e0b3836c892b096c1e74491826e0eba247c45d08b604ba0c9c19317160652246c1bd03820502162c2c516990bb635f837a85d70bac176812e89171eb45a24487853a3bc2076cb3f01da2dd40734485967e03d403e80e8886f3d2c7b244359e963d7a10fcf3d1e26087a218cee91df910be75f8ed288533a6475744259cde3a0a18ece6f1d110c6618e8318883f373c6f2441b9b9e37aa20cc30d1b710cfe6d28db8863736946df4215842a364a10ecd551add07c60f88d68841b35546b441dd831e10dc77f418f831e10d4775418f831e10c476a418f831e10bc760418f831e10a4758418f831e0cfc74d418f831e0c6c742418f831e0774106821d1c6d063e0c78e7083bb10540ee84251bf9105620a841f1bcd105618f841b1ba10c7e18684191b750c3618684151b4d0c3610a831f1b290856102830d1afd08160f882151ad507c610281f11aad120e4ec865086272c2c457431196321932187cb1714a104a62a28128856f178c273421b8bc60ada0b4c1690435060e0b48ce903060c4c67e420582d208141878cea82a30544188443988720c42240cf6d1efd11fe7b68f7c88fb3dac7be44799e8a3d6223bcf451ead11d6784822288db3b7c77b446b9dc23bd2234cedf1de9119e75b8ecc88cb3a3c75244639d223a9a227c2191cf506066f88180889b37cc0c044499b8e376a220cdc51bb510fe6e38ddc8017002c6c5443d8016362210dcce9040905a610d81691981086e65e8cd683d73f4c0f542139fa207aa0fecfd11fad05de0bb8d7283af) (ReplayFast.packedGroup 6 0x17162ee830a839f3dd418441c98392073c120444990d20db20a9cad902a510fe224843f1b92372c6e08b9b1b6916b64a08945132d15de56989f689f3234453444d3801e00540d682ab085a0eca23cce931d2a23f20cfc20709760bc45f58ae313f6067c44a814309a60e7a23bcb43078a0f0424e84f88447088c23c4211844611da0f0c1e10421075e0eb8d8482ef05dc6c344798bca11e210fc5e51ea908660a78ee91e05077610f852b02e208940ee4217842e14ac10c8e7c8acf085c73c455d842e39da0a7c14f0bcd088678382208a87150c5a1425b968a217c12d8b3e8a4b1b245a044a78f6e1df442284a6876f028c1db42ad80260ab21afc2e106be159a270c90b0c09135e2168b4a85230a3c148449f893e2d1a176c7b30cea0bb222dc7b5168904ee22d813a896f24642f744ab923e017222cc7ab0cde1a141bd445789c22d1a228cb4d00ee023425b44398f621d2c3bb83a2886f1ecc341866f05d9087621d821c886b0d542b7443191a2233c098442388ae116409744058f6a0e221f2c45516990f6678282208063013401842ad891e0ab21dbc4bb0eaa27e21b1c74f074509fe2288453025d098e2118476809f013c5a141eb9e8e10dc7bd815104c607ac13f836306123dd47bb82c91eba10d21d3c5e71e02053a1d0c7bf0f7a04c21c5c01f003a149c59f85db16810d967a38f4f1ed2120421c826303d609fc1b185cd062d0d5e4348b40867b2b741d0430b91160f7a167c431043d0b2e7a88f6907ca12047a38439086e098c7bd83170b590b064678186853f232c160424f969e0dfc5dc8404843706745b8819a81d303a459f4087810e05020ddcdb5069236f46e941af86162d0a0bacad313fd05ae48a8919026104ee1b2828b059e0ab2096cad30ba5047e6ec833d1b6a36f2089c3590b660b2a069c91713a20d9a02dcb4b03be2e9c15a405992161712015c457095500a6015802d01c500962ba85650ae6156c012861b0052034c02d80590b122d2a02dc55d168e17fc1bb805b0aba2d1c55c890b0a7a107414985f30a262d141c58119008205042fa81c1168503662f28f5281a715d42ad80250c3600a408f8b470aee15cc5a1855d02ea135c1d78b4d025a1f042ff890b0a7a107414985f30282000c5a284bb06ae2114425816b09e100a630d811f004a17645a3855b0ae615942ba86210c46044c02d80590c260ddc08e8119168a2b4c4fb8a8d01b22d0c485853d029209344658917168a2b4c00a8b4701a601cc0c58141035e123414f8029043614bc29a81ba81a70ef41db8619168209ec14a849f133626dc26685f3001221b41f08a071696093c2b680d3027503665a28ad3168e0d9c06c8ad3158e13645a1827b074e2bd41de82a5169503660a0800300762d0c24685f501b218aa089c623023e00942ec85730aca15dc2ba8625168a2d1c310816b075e044c0b583af0c1a2d34518813f156e245c5a389a713662d0424f8b43022e0f643138b4a87b32034408886f0a49044e0a4824d0c1a2d3409f88cb122e2ad45a3899b04f60ef40c583d902262d044e5849f0c5209f2315c58309760e9a314c84915120e82313c2950c2118962b985770c4a2b4c5a246258c4a2d3426b8b428c4b17fc5a34623968e1b1c5a046218f6a2d1230fc8950a7918765d0839a8277160c25d8b4d027605fa30dcb47167e187430d8b3e8c3b211c5a2461b968e1aec15d8b408c332d3429783ea874f2d3429783a689b3136451c8b4c8c2f1b3c3668130852f0a5c29e44d782ea135a30ac9b713560e6a303cb470d9e181a309c895112614f2308c3b9174e0eda29ec39f16ea0e62258c8a30a79047e08f8ad31689047e0128b470ae615942bb8575168a1ed40b584b1023a047c4fc89fd17f912c62588b468c0f027404c8607168d12c61d7813f0962245c55b860d07b6062c1db8b41052a2d0c08b860f90d22032306c139168512c61d78ac709622d0a305c9b7133112d64ba815280ff01fc25a44f18a2613c2304c58300060502303c84509ba0f32302c7b515aa2b1a301c9f917d227fa2ffc7c115ee2b1a278c041032913a609c83ea804b00945a185351695076e45183de83b32b4c563402589d2171c2e785730aee0092031c8471689017646284ca804b00940ba8b42804b018c0128b47075e17fc5a287b5005207640ed815880532d1c30383cf108e18142fa4025968e2d14012884509e100965a387b500ba01641e1802910960f3c0f68b43091a04b40cc8025036513c65a3877d0f820f32031cb470d8e2d02014c05d00b200a40cd8063048113a62b9857709e213a43014025804a0902303c1ed036d15c62b881308c07181c546850d168a182402c813f168e2d0c08b81390c062d32304c3af030a2d0c0da804b1695181e2ff83af048204b45a144b1827212c2302c03b167d180e56987b50006081c57b85a5168118063638b408bff046412045fd95ea2b1a2fdc3cf03da06e22fccb45023e2b4c1c545f786ee06622fac8451096065a2f9c93100fe0e6a2f8c6cf049917be360850480cf065403381968bdb26d44cd408f811e050203ac08b00e90a065a785970501013e0278b4a8bd733940594395872a2ed41cb4213968604d40de81b483fb084c7b484810b9a07f20bcc2251aca2d0c6a881c502f235b46c04531842614c223ac21303f9108e2118474843f))) (q (q (ReplayFast.packedGroup 6 0x1c045a346218c422d1a19ac335168d19d63108b4687ab0f5459f429b85362d3a1dbc0a7076d178e1e385b906aa10b404482b1077d07be2d381ee8a4b178c5a34453921a19d2223c4530d6d0f5e2e483d6846308c459f41c98a4a07221afc44706bd048e1bb812283ab062c0ea41d3809e074a0e8c04f03a11c4606c83648e1f1d84150460f8f92061a150c6910c1d0a1615082848e1b096c1e6470b90d215b220dcdd308350b2e10f82ca8e1302e409847078b2e093a382c9d10d651b862348edb04c63bc41ec851d9eb62d347a382c90a391aa632e86a902610ace159831a857f23244e882be8333066c5b6819882f305e434e45db8bb61a72350ce9f0d41178e35688690c41164e1a48dd2805f00bc1de41fd94fe21742f141839de23a1c1ec8e9d0446060c0fe4527919210f2213ccf719ea1b842934411884e2d621ebc51f0b26104412c83d68e031e9c224449182be1242224c5e708910bb634582ec8d472b8c35145378f06061c32e853689eb12fc27a814281c3038409846ff9192150c21e46fb829a0d1a37ccae30deb13940ce837713ed1ade0af86b6894b12940f2807083071a840c183a68d873d9c24082c90d851bce01980e4866b21a419a46bd837e1af213fc27f0ce11ae63d486b88de33d9c11080d880af35445a18d65038a015a377ce870dc517ee12d85fa8ddb0d5c292836c8dd726ac46489988dd30d540ac83bc8dcf37b40f946e59ede13647b846218f4e211c1e740878c422d0a017c051005e021a36ecd810d39196e0d6865a8ceb19d436e42ad84560ab409746e39d3a1a82370c14d0c19069e0d384ba80af083415940498092015c30846df8086010447246dd8f56163a36cc3d90a391b5e1598daa8dab0acc19f46d386aa07e612082fa83ef07dc0fc83b28b7b16f435046d184f22b1a365c8930cb11b265a582a50676092a17dc3bd07720a9417d41e19bd20782047c3bd00a2023a362c2ab07651b0e7bc8415862e054218cc4150631147623e80d90a3a11d235fcf6f0d2a3dc235ec257032d1ae63b083628d6f078c24846b595c6143a298c531025d08d611a89a28d6726ac46489a28d632b8456d8b5a8d1b1a3417646af912629ec57189f68d570d2c7344429884a10a2354c88703b508be1b5822e8d4f2bac5ad46a5968614d45a546a38a2a143a339c221043218e623e80d90c71194618481508b7b39fc5a58e751d0e16f21c8c9d7072118e67b38f4f039f3de47b181cf02a118de0a581428c2709ec26f43d58d7218b41ea453184560c12174cb4d1eb63d8c31b4237846e19420fec237043e07f42988638859708dc16541eb846e07aa0a7c6130ce60ba40a741dd8c260ba433981dc86cb08dc1b245cb8ce60ba42e54475846e11d2214c6130851119e3098466851b184c146441985d219cc20c431f85d219cc18f41f185d207c220ac2e90ce6105210ac2e90ce60852102c2e9040902ce17480b2856719cc159430d8ce60ba4186400b8ce6002c6cd8db28d43184c759469f8ce6366234ec6731b2d1a6e3098eb48d33061c5394697969e0fdc5cb837e8a37207428d45b58d7620fa0a8c23702a216d234ac4d90296160a349c37713f11a2653e877d14d11a1654681968d031d3c2bb416f8c8605ba20dc41b03c110165a78ad3080919fe09a84c08cf7047429081948cf329ec53444c590d21e9c26241fb886607ea035c06b00d2067211bc237169a3f045818fc2846f3f042dd8fc2823f370c08f41c983da0f3a0e3c1c703920562118c23717a608c233bc1671685124608e84908ce736342d38d8e8ce32d3c2cb836106fd195e5a7836b0b66195a336ce9311ea3a5232bcb4f0cae100a136cb4f08962d3c2d9826c883f107c18c466b87762de41de466982420662333c13102d60f7a332cb4b0a6a0b9419645eb8bd60ba61748b40853716cc14d4663935619860ad84068cbf1574745465d918e2334098465b825e022c1d9465994f627fa32bcbc305ed186e3d887b3026114ae348895889d32d3424782b109d100b601680ec844b07846e98de8831f0ecc5da83b482e30e5c029839e829f186c0a782250a5605c40c78f0283c3186c0f041dd8c36077218cc61b063107ce30d81f2889b186c22641818c3606021fac3ef07ea0eca32ac14104820a4c1ce46538d5e26d44d146519eb62d3410f8f67090211d41648f788aab0e7c1cd82930aa919362c885950bc901965a682b1066601941f546498b2a0f5a076cb3f007603b2323c27b0af60144043420f841e082c0b94645827a130231fc761027e18645a14051877a01441d9463d8b5e16ec1c94243969e242c121463b8d5a211c41f45459bae047c1a4854489b3136426d81408c733d1c7a7460989b6182231bc2c91ee90d1e7498e9502ae0d1a304c4d90c1118d603283a88c6314b426045878b0e2d32317cb4d027a1862311ce93059a3a521d1c623074518ae3b083a28c4b232402c4623827e1d845a18b4d0a760faa310c53b1695186e6fb825b1be905de0bb8d651ad9184e755835d1d51150e2a18b4a8c1b1c8c39481428aaf0bc42ab83928c17102c30546058d2215b22f9c07d01c601541ce45ef93f22ff44fe45e78d7e1b0c09845e5838606fc5ac425d84ba2b1a2eecb4d02fa14ec1588bbf0755176e6a8821d1b02360c0e28d630419174e57e83908b9b2bdc3d68ad3158d) (ReplayFast.packedGroup 6 0x71c120803b009600a40cb84ef0569020e0de8065016a09f45698082816b05943b840838bde27fc546819a80a32a343b4404580e609ec44a8b470f6a07e40a0833510d221244e9827b0f6a014402282b1169a2bdc270824107320ee414a85a9102603bc3eb817b0bfe262405a824c80e7020c039857a816b02d44754061837a0a2a01acb470f6a176459f8717006a247c4908186806b26d45a387b50e2e1aec53289988063127c13e8646801f072415e8b4b03920a3c5a18165136e003c2ba855b0b8e173c5e389ab072e05c41cf807f00f600940e3812f168200d4018804d01922d1c36383c5078614d40b287b504ce06d406985d508ae141c546819d06ee018456983e10482048c40f8003024e146c09682b705e60cca15ecb3f13690a4612685cc851f26dc2ba855b136a26ac59f839702e201ec3ad41c99682072448f8b470f6a24840c38334851704cc0db41c98bb207244cc88c883932d1c3638b4080db01ec074400f978e01b4007419b86ee1d5c0cd40d3839217d40b28b42801f005400780130a622d2a037cad30bf901b65a38b45000215d42ad85650bb2171c2e78bc700da01bc5a2828900da15d42b285d9070610345a5406f80de034c3638b4081a70f1c5a58b470c2a2d04069857b0c220d9c4cd82950112248455b88cb0b5218fc098406f851e01b444a8b4700020f34147828b051201bc036889500022d1c14888c916862d2c29a8b41057a191c1b38ab70b490f3630a83cd0d8e2d021e6cb410af60d9c4cd8921119604c43a78a7b0aed0af61e083c5168e1ed424f816514f6123456987350c3215dc1bb874f0eae0af41e6850705b226d44d989a7099a2cfc13c886d13a6002412b83cf140e1da43e988150ef205021e6c99911ca093431680b5167e1c3431742bd968e066c0cc825b167e0f344da82bc8ef304cc23b45fd922e17f2317c6df0de90af615e81868c332b4c32c45a595a62d1c3da8619058a18bc09f85a5057621a430488150eef1f4c2f74775968e210443183ce85232b4c00086170e9e0a42206cb4716821b1c069857b081a18441b38295156e2d0c0b2848d0a6a1dd443487528eeb06d409f82b90b5321a42d446a99686059429a875e875328c45228b4d0a5a0ea2330cbad065d0c16449827794f609da0bdc6a911e205ea079c45f0609014e59f807d082e03cc071404580a601141dc404780aa011c1dc461d886219822f6c8c90bda266c59f807d0c290e6630e839889ab10ec5a18d651ada13523b9cda91b8615122f6c8c90bd9115e2928b3f168e21a43d686c702ca0aec22b825b0a8e1dc628684a88edf10b42c9c2b100a10c362f5843b1ada1b746d5830d0b262d123b6cf79062f0c5c0a8476b8f660dea3b4c1c100761bd23b3cb4b065e2ecc1254765969e09341c447638f4e125a3b0c7c1071d0afe4da8917057d122e120853c8477112c5a7848b08862d345a28ad304751d7e0e0804b057119a6120849d0cd109967ae826516990cf64d6833c8ebb197418581308d5314a4479817a835b10b4025804d035a023a0f8cce503e10a7e4d5829f080d08b611686a880ef0ad403b832c8b3f07b42cf44c596822d1436384c48e4f1b1c26245b792161c9a200c42d06d610021b9c1330281090e134875483f72d3c3da8242834f16dc0fd40d186e603440d3434d8b720ac4322433980960d3419c475b804a0b8a200c503081e1002367c9d10d8e0d9a2cfc13f02e513560e286dc80cb2d342d7806489831b3c366861702b610c41ef41df8b3e04d426a84c0810301cc04081de8b5716ac5ac4759969a16bc2c4464784f614d45a686470355069e5188a33034d1d562d581fa8ea7013c1ba45b18b6219123a8c8450c360f32323cb4d009a012c2d782b109d2019416b822b0c8d1d36289832683d321a40f444c9969a16bc274417f969a04d4264817e8e9710b420047498f6a21141c6469994f61a62391cd9f1b521c8c5a2438d879a2f8c1c64717908e1aec1e641f39ba607ca1eec1bd005d09ce1ee8bed04e51c3e580870e8d5b061c35c81308c672cfc319871707a500663568674802f006400b801b0a8d1d1e75084668e8b107c1a48b448e872d1420c8349083d1d0644988e48e7f001428d473d868e052c31146ef969639fc1a586ee8e771a1c40b45b5908e16d2382c6c70e0911d61088ed708fa11d239cc68b06e91cde0f982168e6b2a1c51889fe8e67159c74546fb8df6188a398c42f0431192612c86488e5f0b74298451792c2145a395c10706e9065636f81948ba7274c2e9451d84221472393cad10bfd1b8634f86e08e4b1d3c4fb46a58d4a1bfa391c31b0b251c8603381408e3f222c0ed451d844214720ddc1bb03c11c7667b860d19e91c4e5e2837e812302445ac46f181660832350cea10d3d17161b585c48c77146c1f0447588ea3bb43788f788be71e9c31d45c58b5e100a2c2ce69063910962c286e2863b0c743508e7f084910567b786091ee108a657c8ac6827704ec114812e84cb087c1b28f6704ca3de424084148aab10742aa44e980220034274444d8be62cfa04fc09d013e171210bc44d042d06060c08216889f1134227469b8302113a233c69b08cd1c0634d8ec88d3f1a6c76341d783ae1a7a0bbc1770d3d07ce6f781f28d3b360c34e45bb8b762c0c5a6464793a2191a13fc27f169d11262248b468d6f)) (q (ReplayFast.packedGroup 6 0x1d820fbc5f713ee2b8c5a240478582011a0f4c8690ec50736168840080a308540284175922e08a20b6cb4f06c21764201415f8ebe2d0a0aec7a7168d055629d834c825b1d245a3411d83d22d02079c2d30e9903a6210864881bf21b42e940dd8b8a2d3a06dc8690be5027e2a18a98812f11740f185e081272d3c141840281072d3c1c98c0d071101d61338b4680e72484041407186e203ca031c2e70a450186483868c80ab104437440478f0a061c3c1815b0615008e5a08071079a0fb41f383fb07e60ff4469802300e62d1c5a5815f079a234c01183ed07ce0fcc1fe82e105ce018c097804705c20b9c031812f02be0f344698023025a2d0c1f683e707e60afc030805500fe037406f807d168a1ed442385f9033a123424e809e80ab234c1f983e707da0f34038802302be0b9c1708063025e018415f8b43029201544c58075012e111c0fd8b4480eb234c0968b43023a19e421e8a7b0aa20e643c28093073a19ac44a818b13fe12ac501825c80ab194c12687850cf1011e023891715ea19e405a83990c1e2b1a023c8d3167e05b40748b43026e01d40ae8055008e16ec5a284e10f6a155c1cd407596861b1c03c866b093a2d143da849f14f60552039cb4f0cae16cc17b8a7b05e22d1c096843d00f229a45a58543152a1e0c3c2867700e601d45a2853301b605ac4e8828f0f0a1b1c05a89a3030e186c4d389b3096e127c03f827d16b617bc32c8aeb0fb222540a983c90739036e5a181370ebe0bc40fc801d02ba19ac1c28387012501ce5a286c701b601cc287416d968604dc46986c700fa2d143da849f02ba01bc5a28079168619ac24e8a7b02a905765a1832506460a9424681b482ab1ed45a18137029200243638a6914e21e142a1824d036e06d40e681ed0966013c1d9884909be272c1b7409f854a19aa04bc679087a2b443c286cb1406281404f825c81272d0c3af8137093a09040db81b502320c940cc81f702ba136c049865908ee225404b8396823b124408e826b093a06642378471072d01864da81490d8e01844e5871b0ca6093431683d3108e2d12030c149001201e40aa82bf136a05243638b430e32210c1e9862d049a149c2a1875f168a1ed425981cd00c207e20aac175136a052400486c700f22d0c2a1875f046218cc0fe8715168a1ed40aa83290966143c030824102d905d65338785049a05d45a24231908e2d120fec9b50292002436383d30c5a09345a281758f6a0ca40fe836e8013274c54a800882ab26d436387b5108e08c41ea871b0e32093432989d306de0ca40aa40799526139a031c07107fa018c03883fd01160fcc1d6801105ce0b840af88d30d8e2d0c1f687830f0a093422d807500f2073459f8b450ca60afc42380250cb612cc24683230515057e0388b4307fa057c33b8b4b0a66018e22d8075071a018c59f402380462d1c3c383cd11a619e2011cb4d0b7201c41e683ed07f60fcc1fe88d3168e08f4011838f047a2d0c5a6813d0b720cac0ba8b4d027a16e42ee8b4a82eb29ec04384ab1112062c1d58b4b0096178c26c817516890cae5a183cd168e08f41b68b4d0b72234c1c1824d0262051c5a5832b0a6613a42028b44871f2d3c20182f7091e29ec53487830f0a16e404585df075a01d41c28b3f082605ac32943838f0619e21b6c8d30f0a19e211ec3ed16862d3409e85b916960ac429d832f036a11442f1848c80e301c41738b4a80e301c41708b4a80e32d041f983fb079a2d1c5a288d3047a00cc097867903c6052401980710b4e0e0a11ec5a7168a2d1c46983f307ce0fb41fd83eb06da00440a381e5081a08f42d38334847b1e0c0c3824d0eca0e3c0e6823d112a0f7c0c589570cb510365a385a7013602743c2844886db2d1c1e68b4511a604bc038836d0f0a19e21b6c1e30292169c1fd83f306d90fae2528b4e879b0b945a543b98e6208da1cccad316890e0e3c2836c86e70904335436f86521b421b6c1270ec90cde5698206860716ec181430d9e8e3b3c24385d70a3905f65a684f702f9092e5a5824b16e60cda179c44b0a11073e7a381ce85d33d6c7a882e91ec63dec32840ef81de1c22177c895072d073e7a781ce857b1ed45698392839f2d347ad82c9039d0ade1728b4a856b012c0d9428f92021c1200cc019168d0a2e15c81b700960dca133c36f17ea0db20edc59f03632e2c0d841d9878e0e6a0e4c13f02e5071e13d842d06cd00a65a5804b00521d9a0d5cb470f6a181c3a8417b969610b40d541718a521e9c25e412d8efa14e2093c2f115a61a5a069c63507d503264b2896916b502d644481da81071f142c74073967e26d41774051861a0782022c7b503b100c62a58240801f003c5a2402587860a942bd400f96962d0c007891f124200c2007c00f0bb200945a04035893a1552018cb4716821ed40c38334804b2d1c3da86c7132e299419a400f801e27445a0400f84f600d40078895168e1ed42ba855b0aca171c2e78bc716821b1c24f89d31396011415d89b304b6211406480b5006201f40124031936615942ba800f00e6272c4e98b470d8e09ec0b28035112a1ed42ad85c70b9e2f1c05a807b00fa0b8c2a380310c31011629a8165112a2d1c3da86c7093e274c4e582bb04b621144248083168e211412d8165112a011401d81c1032e2b4c02840c98a6a059404140b5936a26dc29a81650c2a) (ReplayFast.packedGroup 6 0x16bc2c94347868e2d2a233c56b08cd16962ae856b9cfe3a1a271c27b085a26821e8c90b06ba06e210ec21d0d3a359410643cb84b617d454686f882e705cc5a143c9968a0d24112439384b60f221b9c2f115a60bda152c21f0d85006e216801b054a0dca194c9cb134e268a13cc32904f20e4a1c1c1c1037a0e0a1a0c35509c50aee24683cb07a21792095c3410ea504965a386c70575046e2b58b4c822b049408d8115025609e4022458b807a1bca059c0b30d3a35943784567801610ec21f84490b1504ce0998b4281db03b459f455d9d461a7a2a0cea30e01119e751846688c7159c231452d8ace3a32228c55d08c505de0bb8dac887705dc6d7400b82ee002a19fc5cb067d08762f5821c86b717ac21d40b3816608721a6c35b0a590c1e228813080db2e245a581a9027214ca009c01300d90b4e169834c85eb0b74183426d85ea2d3200ac01504d908be1178b4e899313245a3425d8d82097207bc54101ed039642380e4857b0af45a7423986b208e22d0cadf0c5104b60968b468aef07b414a83788a8b240c38f40578b4217ac21d81770bb6151402b85770e461cda2d0c727168115964e8816b134513560b586ce82b305643084423918a075e48a80b48303377c6b281d71b6a15942f5818109aa108a12ac9a704a90b0e46482c28b3f2d2c16881a88b171b9c0c0442388461b9a2bbcdaf1b56047a118c455046115ae09e85dc889336d41a484488a8b002c6d7843e884736bc6e08544860f2d3c21183071699006643480188acb36d40058441087e0d246d08dac8ab70d7c2814431886229ca2abc5e503310c7e18f87448a970ddc4fb453d99ee1cb467a41db968607b409f81da852f0f0c14b44bf9682179c385412d8efa04b2245c359091511be76785d685270a4c289872085eb16bc17a406d967e140c03641138f4e21a425f4015801e044a008c015001a00445a782dd08dd091e123800f08aa163229cc2690a1514c629d81a88a5b29a446981a88743233c4688b4705820e845a0452b960214aa21ccad304750e865a383a106690b6e16d85d90a010f961f2875883572d1c0d584390be1090e5a684230b1106c65498a7714e5043e120814104860ef2052c0a50142028c0878a03021618245274173836205ca293ce7f1696118c23286ab0ab9148e7b3876c839f3d6c23e81ce83532d2c21681a8848f0bdc5e3824684bb248412e424f85e22b4c12744e99d7639fc2b384631d160a342e08f4709d114766cf831e826704cc284c5b30a11142e2a087548a130d640fc44ef82662d0a274cebb053a1b82231c4631cfe3a2a0f0cce50166176c02b81e089cf0d641e1857e89c3367c3b944dd939605c2115c12f04561b12106c5eb04190bf609e82fc89931aec31044b38e1e05aa255c88f146a0e5a252c18b012912465a085e70e7204c2244c6e71bbd078639181e11bbd11de3458b40845f1764117447195a60f32203cb4d02820904154839f010a0b1212bc90f06d6101a121c2a5169503de2e8824281db0564120825701ee03b2237cb4f0bb2128c117445b968e21a41e74457969a14ec2644451913a221433344499b82375a13acb4f06b209d2210c42b078219aa20bc2dd01e5104e0c3865d0cf10dce1aa8372882306f4047440d809e234c158842d0a760cb2200c5bb09e90c1e57b830687e72324266899a87db127430843eb88a60e3421843e7919210f2068c0d116810f7e464869887ab2b4436541b983722d3a1e9cb4f0b5e024a1e6c5bb0b660e4a099c133037a06da1e4c37703250eb605d88e6807f00fc0e0819687331a4c30189ff151a064a17ec2fd168503c6434869101e10bf629d817285132d143da82fc850b0a24142439793fe2fac4fd43959336302c4cc43918eae1e521c7c8c914f629a21c6c7830d710d8e57d886d152a0e420e4c1c906c5020e0418b4e87132d6c56c8206870710b4369437b8b76155a1b8c35906450db63838b4e81af2a0c06b42398b2e08e21a6c50b0a6a140215acb4303820ad2195c7830c390a2e22a828a84cb0f641d3822304c90c962a1805a8647165c27141d980fa076218dc9b30a510b9e4648678806b00d40cb41ab923e24845a384dd0355039659f825b00820392170cd9f063617ac02b41cf9ece073a15fcb43093a06da15bcb4d0a5a1154199428786b209041df42398b5e08e20dcc5af050d035e46482b681ab035c06a8394836f2d0c0db8b7303710ade3be8a6884e72d0434889d110d21b1c1be409584e62d32048c09501210a2e28982d30b150a0e1ac838881072b4c041426b85c60c9a018c0310735099e4d58740849319dc2a1815e84772d3c38982f6819f0bc456340c7818e033c1cb415d968614bc2e1404980921e9c5a2404980920d641ae8405168901263be8b430cee1434090815d0482297453287850f0601245a086c710d21252024c26709c60a5c29e89b70842105c2a388950dbe1af40c98197047612240e1826b02d609345a78b4b05060fdc02482490b9e2d62141c5a10b5509ae2c08b4084cf0bc42cb876482bb1df45a18b4502ba19dc00b8b410d8e21a424a4121824206f40cc425d8cde1a0c1bd423d83c60794171423182ca15aa0bdc2b702f508a605480a70e3a2d0210acb4715a211545a6890b0bfd075e0eb8d7702ee17a46a88b931af1072e59f8043039507f65a783bd0b76)))) (q (q (q (ReplayFast.packedGroup 6 0x2de04a8027169a17cc5a080b706ba1b3a05bc7a702261c3c140837f05e2143c32184d4815f13342d0827c814b044c3d388690801027e30d8187026212840e44095967e0d845a58b4105ca14d42058027169a013c3d38869013e10b43a5805b0d8e059433280ab015e062c16e824f14f61404464833506021dd40248a630bf2029c04a80df02260b3426683ad0801027e0138b4d0be62cfc1b0804f16960b94205842d0e96199405580af07620bd40b640998382142421581c70c9a093414d4027804e027c53d8099016e029423b8190816f232405c8a68814b23244d585e30f0618745a0409f813229ec0138455119226ac4498b4b098a03cc06e87410162072c320831103a61b1c1e886ea813303e41ac8439047216bc1a480271df20d6c0058b3f009e2d2c29d82b1013e0d640dc845516960ac429d843904721e9c04c8b4106d216c419885ff14720a8c48f89210bde02e4070409994f611544648b4b01e603e41ac81b90b5e091c21c8239013221143ab8102813329ec22a88c9169603cc07c8359037216bc12382b10a7610e411c87a7014a29ec22a88c9169603cc07c8359037216bc123843904721e9c42088490132031405d80dd11ce2224067874f0fa6185c0c180b902de2d0204cc25b01f20d640dc823902ca29ec21c8b3f01321d3c3e980cd017202dc1ab8074819b11545a5853b03060a4444483330cb21da434a40a582061d3c1ab8175049a0a4405280650666000c06e808f1112185c0e340a58f4e0934148817d066604fc03d881f01d60334128409f9f0229ec46485d50d1229c45348d6502f2354405c8167041a10ec0e282130dae10fc08f8185052209340228af3013e0ddc0ea83bd0ad6043c24e803b033a096c0928b40813f29ec5a589fd0ae2042c161809f04f62a6c550856b061e120c05281d083ab18040e341c3849a01ec0e880a90c9e0c4c0ea84cb0c2e11620c2cb4b02ce07146b2820d1cfe08e47a38359053a3b3c75d8faf0476367c2ca8591056607cc10b8527051a11a413181851b6a1b5420d87330aba3b6c77883d901b20d941d3846f0b7a107c6ef4185856214ec21081c280531b1c5a58359167e17fc2c08367038e01942bd80290481001e42088631036001a0bac0b9016e20fa081cb4b06b21e9c4fb80990512222406280bb1036239c4d980cf934e115415885af13fa05d41d4861704a6033c12680b902de2d0204cc16508aa2d2c158853b0b5e1e9c08189f713fa146c44483e102ea060c04c80b9086228241f28333027e160c34a80cd056a07b440b41838c2e11545a582b10a7616bc1ab813882eb1e0c1d14139849a0a440e384ea81f3009c07c88c914f6175453480b902d61b3c5a04105908a1df41c840ff8d9e0a8419a891901dd03e622a83d30f4e05d206ec0c50b8501ee2c184d0805739cc232828d0cbe15742348edb0305009e01584450f4e009c0ba867080632b8c44980f9135624040658517020900ae0278027005629ec06e82eb06d606e422e8a690baa02e45a08b3f081616bc1b5837314f621a434889d11696103429986c7028e004c1be8187060e15e4306402b8f4e05d2013c23905fa00c444983d50f6a16bc1b583730b7e283c53d868112160bac579807b05fa16bc1b58247167e00ac013407b8cf229c405c807b0eba0bb45a0407b821603fc04f81d506262a7a018c2fd05d629ec29f87b50b5e0dac0278031009e01ec1fe840c80f70bf42d7836b004d00c62c682470cf2059c5a0821310d22cfc27d840b06d61b1c24a803100f6123c0318b4a80571ed437681670abe0bac53d853f009e0dac2d783f107fa08c409c82af070200aa09cc50302720ebc0c281b487030e041de42db82ca0b6a013cb4105d629ec29f86c703d22cfc3da8b4110d21b1c24a804f0426009c5a542fd81ba0dac0dc8b3f09f608ec17e8a7b05d629c459f87a70a860dac2d7804f168221a40f4849504262d2c013cb3f081610d415883c3070a009a17ec6c71681070e17e82b9038612ba206c53116950bae2068b4a82c70b7417581628c07056c359405980b223222fec40b0a060b943a5445988b204c21e4c2b307910e7e3d3839e89bb274c26e4401840e12ac2008372873f0e7c42386bb079d17e62d983830571137638184dc819303240a9405d80ba0e3a2fbc16700e902d646289150169017605c805c814f028c05382068b4722541cb42f78c9a17942d182f68be71ed403745239eb62d347a382c90522036423e8faf0a4516d63d887830b690bce17285d905e5044608886a68be30b9419345eb8976143c177c39705e20bba2f3c9b5119215922f1ca7b14d105d6569817488e31a5c238858c845b39cc2d2406180c208b208dcb4d0b72046a2f0c13d0a7605ca2d2c52d0b490e7e4348b4087272b8c392815a85332d3c2d7845507ed05a614c8597073d05865a28ae302c205a41c983e08b7f242c563455d8d4216fc2ae45df9bbe2d0c0e281790dae0b841e443bf84820d541df45db8a1a0482163cb4d088a0b1a2eac78314d10eee5a5832f0a762d0a02ec13102d6228c02e42d388960b4a1dac3b517720eea2e9c131030e18aa2e5c50d02420c8a2e2c003011d003600684a3022d170e05d88e8874b2d341d58bc5074917065a089d10d8e21a4302443985e210e22d5c52f0c89164e40981db10210b6e28982da8ad7) (ReplayFast.packedGroup 6 0x29ec2d3857d15a6158412681390b021f543e980cb0b1e005c2b840cb83b2101a04ccfaf0a3a099420f858508dd016e00a8b410b4e0cd40618015009e2cfc5a58b410d8e129c020841d0b4e21a424a858b03d22d3429d80b90f06084c02d859f09a9016e5a68b4b0a762cfc20e85af06b2115c158824500b60cec113809905f21132061c01501862d040278b4d01e1030e53d89ab1192099c06580b101861b1c25381cb0c820c440e840c3919229ec13380b11356032c0e9864b064213140e54047909229e419e400796961b1c321804f071a04041f5815b0616062c0828b4b07d6190c1c6815b02020c2c0c585451116000443480c3017603ac36387a7092a114c05e800703d20104571804f09ae0dac16881cd08b60cb4023867b1092150c2d9839901be28c451984dd0469041605f81050a6a03ba082c0bf01de1bfa080c4530d59011e2fb8075079e061c023888b03160f2c1ee824a81f31b1c02787a708a60fac07a80bf066a011c0c580ef0d4903d63d386c710d2125439381e908a62d2c0208ae305a210b422d83350d92061c02380011116227c0e683cb0cf612341db863681e32d2c29d859f0d8e0ac407780bf08a60b043d3833481df2d2c13d86610b3103ae53e810481c71ed41c6829101720cd2013cb01071a1e9c59f804102261c9c4e880f10976050c00288a1004e2a34289852101260e5c0b581010a55035e2fb85f4814b115416d409986b22cfc3d3886903d21254033803f032e09040a083bd0aaa014c219864c812702e427c40278d8e2cfc20e87a710d207a424a8197091a01f407180f504e500560138893002a2d2c53d804f1356035c464855107ce0e3c2ea80b902b602540e8864b0642072c3a080930686138c192832f05a2062c26086ea804f005405280c314f602ec0828003004e2d3459f88c9071e175405c8167013203ac5a0409981322d02075c6c70b2e1e9c148886906da1254239847b0952122a04cc015014a030c53d80bb020a009c1c781670172359446485d5169615446a88d79017a33dc7c0804f0d8e02641ad8015014a030c53d80bb020a354410e843b1af2009c5a68d65041a1b5c08f838f02ce02e446485d516961544005843f017a33dc05080a30c463aec7c0804f053a170476785f91b6a0d2407582170a4e0a3423482911bbe3ebc05b40999df21354767809919a20d6c10e843b041a1b5c08f800b087e2d346da8349052236f40758faf042e13a420d8ce5083102de6da8ecf19a2087410686d71d7639fc0dd87330d423b6c18685bd19ca1d0a052c027169a00545a58a7b167e013c06b88c9071e175405c8167014a00540138b4d071e02e44648a7b0baa2d2c59f805d0be605ac366860b16821ecc0a38a7b0d9e141421b806306c209fc03f85ea814b2d042a886c7014a026615c81bd013209a40d340a58d8e0d6453d80a50f4e0a44434859706da1254239847b0952005c2454095912626ac04a4015816e00540778015051e2d02077cb4b16821b1c0b28535009e03bc2fc805881df2d2c02780f8819f12642ab40b7802a224c4d58095002a009c5a685b706b20a045a081130d69025606280bb14f6024e46488ee810303cc4648a7b04cd005605b8b3f012a00540018165009e2d2c29a8b410d8e190c15c81bd0a1210ac219864d013205240404015968202dc04a8027167e013c0498461002a157c0404015969a0a6c2ca8b4b0a6a16cc1ac8373002a059427e850f05721aa402d814b037a1234284834501dd024e05b80150b660d641b98027169a024c3d38a7b0956033c1034081969614d42d9835902ca0ae435481bd093a122c30880890116123417180808207013c07040f98536165429a835902ca0ae435481bd0a1210ac077c43305ed038615c820f07d9033e12e88690a3617fc57b83350d0e206448f80ee812b02540138b4d02ca013c5a58535019e02d45a08643013f1b1c3678919013d033e5a58535012a009c02780cf089603345a040cf816e009c5a685f30b66024a066c9d10d8e2d3405a88c90d9e0d8c1ca89191366269c0c381b100ea076c432811107e62d6c1ed8ad90b5a143c4148152816f033406180bb016e2a2c08240b7819a02dc04a8ef9004e354406780e11681033e6a880cd017603140018165038a02dc1ac8e7f1696025477c8027167e03cc53d88c9049e39a447389b70b96367c7a380cf168103ae0e28cd106b635b436e81f31b7a07c436b40e188963d1c1ad821d0876112405e8cf7038a0a74767800b069236d42208ebb169a0b243218d65041a1b5c6de81f3042e149c146846904c603847d78ad30bfe0e3412640e1838a334410e820d0dae36f47a3829d1d9e39fc5a58ebb19ca106420d87330aba3b6c77883d901b2073c1d3846f0b7a367c18c40cf969a0b247ad829d1d9e3aec05080a30c460d241ad821d087611246da8da91b7a07cc32f86a11db63bc41ec80d91ece3de40058441089e1194146846904c611f43218d65041a1b5420d8e731d0e1b8c23783a71e9e3d8c7ba830902a23ebc2ff838d0499033606687271681033601380cd1682112c1ac8b4d14f60292066cb41049e05945a58a7b01e60d643d38027169a2cfc363811310d203342ff833715ee12542ed84f5002e0e34191888f049a26dc0588276819b0db428740b786b22d0405b844b004e2d342e08a7b0149)) (q (ReplayFast.packedGroup 6 0x2cfc031842d056214ec22b844507ae16bc03283330ab604bc21a818f098600dc07685d1047101f6569876480df1a1437a4021873e00845a080e28037006c0a04035808200d2016c4ad09c900865a68021009e01f4016806f168101f61a68a7a805b00840b387b5169a2b4c31e8007009e021c10983551696103421682b10ede0fe4087802d065d01be12d812480432d04393802105cd00ce4e58254804300843c18785049a1732010c021123e24840c382e680430b9c3da8b410d8e013c0038167169a2d2c29d82130f0a1e0c15884f700422d343da8b3f16821b1c43484950066059c5a5853b002e23242c080470809008656984050aea15cc19988c9038e29ec2e281c2803f008400f834680bf0284051862280af02a40568622808f2d34222806506e100ce3c182ed053d001e0038b41169e1ed44348405123e24840c382a280632d3c3da8082804f3be41d340159aca0772003cb4b006614d40038015047a05940f181e5172e00ac59f804f008e018c119816305e6128c20b88c9024e17c454682b9004e06340c484d30062102c142848d02961134103889501b9011e5a580330a6a059400a8007172e00ac2d3804f0d520ae401381bd00b601bc05a8b410d8e027c1ac80b90c8609bc25085e1019900f62f2864d091a01f41f1839a806729ec00a8007172e2d2c59f804f11920f9c0498551071e17541248167057206f4013803300c6128c21682ab050d00ce2a8802702ce0ae40de8249172e2d0426a805a804f07fc1018172800f2d0401580071696005459f85510066009c03182f314f612ac205836105ca232436388690226169c027842d0e960cd424f803d14c60b7406f8047018a02ec47381a9065a1334252404789ea0c0c287402791922d0401580150b4e009c58081d701fd009e77c80071cd233441ad834916821c9c015817901e2078459f8b4b071a29ec08988c90066011c75d822d01ea39cc296800b1b6a110421d84e1042e11442338d650d8e07a46a882c9038a3b3c1ac829d1db611ac77883d9044639fc7438ce5016e11bc1d3821f08fe038c02e82cf085e009c3638869022611e407284dd00ad009e214802719ee33d405e86fd01f6266c4db85cb033d015e4db899a808f2b8c04a8267040e02c417986628067001c07a8e69002a2d0439381e11ce60d6c1a4802b02f203c4296800b1b6a110421d84e1042e114423386c7169615444648869022629ec1c685a71f020f9c04980791cfe2a541488e870066232403c8a7b01261b1c434838d008e137430140339d7608b401980f900ae1a44080856480af2cfc205836119a20d6c1a4817901e2078475d822d1ce639fc743852d001636d4220843b09c2085c22884671aca35440e28ecf053a039476d846b1de21b8c2378ce50442009c02b403390d2044c26a8ecf053a3b6c2358ef100661b8c74a866d02ae188c06284f5029a09c42dd805e8203269c0b84057844610a402b40f990d233dc29e86f702e103d64d985a081cb3a540ab86fb018a15240cf40b78b7a1b8c013838b0df5017e14a805a80bb3d447b48f511f5e0ba413a81ea80af3ebc75d8ecf02020a741dc40339f02013c77c83d9044600cc580805d02d61b3408840339f5e11bc1d3821f020a08da013cd9f0631001e5a580150b4e2cfc5a0805f00c6103c0038417007a00cc07280ee800f00ac5a080070b82009a003cb3f002a00ac5a58b4100be001c75d872703c2015c1ad8d51043a03c4231828d0b4e1b1c434849503d23e04168834b038a013c767842d053a04e42348ddf01c629ec6b28faf081a1b2405b8427095503be363845a800f013c00380f480bf2d044348b3f00822d2c00a85a70e4e1b1c0f4849501de144c07982d309e2019c02f8123025207d420e858b03dd03be1ad801516821c9c6a8821d01e22cfc0158b4b01f203bc2e0802681df1c9c0f0805708c63aec1468f810b4e21a4363849503d23be41c6804f1d9e0a742348e7f0e66157476d8ef107b2088c53d88c907ce154404981390a460ac450480ef072e23744cd413986b21074020852102d2005c33440f980562cfc00380f882231a3c4cb89990b26272418d410584ea0d92080cfaf1d763b3c14e8275085e3d1c10c871081e310ec270848881870fdc2c382c505e204fc036807a80b70d64120861080572d0400a85a7066a016c5a08b4d0056013c05c878302f6135202dc02b002a169c59f8b4100b6030c19a85a710d22d2c5a6845506d20f9409f806d056e0ac429d806506b216bc4648a7b01721e0c02480f1169a2d2c29d806506b216bc5698561049a070c2c08003019503c614c82f100f6000c06e8241111215ec2bf84be80db207c39d402b919229ec7c08a6900b639a400a8b410d8e2d345a5853b0186169c59f8869092a07a402780b90f06084c01584d5169a2d2c29d85af0562115c206842d065e14cc1fe802d006e0efa015cb4d0d8e07a45a5853b042608041ad800b094e354410e843b087e138422784890b4e2cfc434849503c23aec2d78359005603ac092402b853a08b47678edb1de21144146846b169a2d2c29d82131cfe2cfc7d782751e8e0844078815700da00ac2058ef880db2d345a5853b1cfe2cfc0e0803b02ae06d42c5802b00da3be2078cb4d05623d74120857b0ade15fc2b68ef90d7e1b62075cb4d05620d642d7853b1192) (ReplayFast.packedGroup 6 0x17a037c9cb134e266a035cb4b00262d040108b4f00021b1c1ac8597052e16cc04487a710d207a424a8547024213bc28c851f04c209a4105815880bf2cfc00c8b40807316cc0f281ff045500de277801d036d00be2d981e5041208aa00ec1c105760bea000c021169e0d645a58b410d8e114c3d383350582005c3c1845b04b6006459f802d03d200845a780130b6600045a6853b056204f40af83a50822017a00bc27b085a02fa000cb4108a600b43d38335030e00043c1815b0d8e006459f81e900422d3c00985b316961bac29b81d500c6062c258865b076604dc10582be8027004c77c8021169e00bc14e8ebb16821b1c43487a7006e125424b80171e8e2d2c00e8b4d056214ec1a48db51aa217a40e28faf1f023b3c6ef80191aca06040bc820d08761b5c22481bb0dce118c1468469007201040358072807335446b28cd1041a0a7475d86c710d2125424b8b4d056214ec0e28faf169e3b3c7348073007239cc116806b1db603047788ce519ea0262009cb4b00422d3c00e8b4d0b5e00bc1ac856f093a1dbc14e8ebb00262d0443487a70d8e125c00b8f470a763d741a48db51aa217a40e28faf1f023b3c6ef8d65030205e46cf820d08761dcc36a85df0dce107c2318e75051a16942348edb00de16f404f406f882a1b94036804b0ac500be5a0802f08a61e9c19a802d07421e0c331406b969a04d403583a4805f00745a68b4b00422d3c1b585af085a2d0436388690f4e00dc24a8497056214ec19a802d0f06017c0e081bd005e023c1dd81a3075500de5a08b3f0a49004e037829d1d9e3aec6ef8d510bd21e9c5a08179087611243738181038a00646b2820d0dae06ec231828d08d200845a7835900263be43638869003a2d345a58037092a125c00b8f470b5e0ac429d83491b6a3ebc7c08a7b007201cc06981350ab20e9403584db0b46031a01ec359092e16bc158853b056a016c1208295077a15ec3a9856d0856266c0b981b3136e04fc01e873f102d01ce6b2829d1d7607146a88ecf010e39a40398e750b4a3b6c77882650dde175a043c263053a3aec7ae8ecf1ce608b476d8ef104ca0f642eb80d91ece120418b8f790a9a1cf43718e7f1d0d01ce106841f1b3e1b5201cc1c5007239a414e8ebb1d9e39cc1168edb1de209942eb831d083e367c36a40398082021c02682d5007101be5a08013002e114c3638a7b11261bac4848393030e13e2009cb410d8e21a43d3801d169a00845a78b4b08ae00dc24b85af056214ec216836b0ade17241f483ff0ba20fec1fa806300320a541e2806f01a6084c0d78135091e013c3a98577074a004c16b80fd012101be158853b01da0ce4120405f88a62b8c1d08131111601bc020804314f6099a01bcb3f0a49005e5a088690f4e1b1c24b8b4b00422d3c00e8b4d0b5e11140bf82c70a7601cc15883590b2e00640778b3f006e096c00b8547011e090413d85ec804f017c02b86230df613d413883c70b76189a00ec01d19ca35445a081c5169600847d78b4f1cfe377c2f4821d0876112437387a71aca083436b81bb0e66159c293809506961d1c7a383491b6a3b3c363833501ea127c0568ebb053a15742348edb1de2084401385bd083e367c36a40959cfe377c2f4801919a2087421d84490dce359410686d703761ccc2b385271e8e044c7678e691ce6119c74380950a823b6c23684870422009e01687a71f023b3c363833507ce03d424f8027015a175a013c38d1e8e088429180d90136009c1b240959b6a161404a80a881370dac21682b10b5e287c50d83b3052a16a2016c09b013a1e1435b401d9bbe35442f48b410032334410e843b08921b9c2b381c50f4e359410686d70376118c43486c70bee2cfc24a8017066a03bc424849f19ca044c1a48b4b00423ebc5a78f811d9e23240568ebb02720a741ac8597051a39a42348e73045a3b6c778801d06b2165c14b81391cd20a7475d80171b6a07146a88f811d9e102c1a08549005a12a437d80b10dc6175c1108223092639fc06a8d9f19ea07740a782ca803b3be41ec8223016a00742a4848b136e225453d84930936065205ac3590b2e0a5c00b8ecf0df6151c05886e30bae0e9c1528f5b0a760ac42d7844505be19fa058ce7f1d0d02b646487850f061b1c43487a708a6056c30183290a6e07544e980790d622d6c294818b02e22bb414a8815076a284425a40a98df61092051c427063d028643487a701de1b1c06b409f9d9e3b0c2438474812b0e2c3a1408981120f1c30840938aa2057a00dc40b06aa0e0c0e081bd06f6076400d402180421c9c5a04021804214945a0404782e21cac1bc402180420e341488785071d00865a58047085a2d341588b3f00421ed41aa8b4101262b4c31e84350766127414a8ad310d21ed419a81250d8e1e0c3c2816704b62104424837906ea0934083898d12fe2b1c129835114e2043408589fd06ee066c10d819d008615a2049c7b516962d0459f804706aa00dc2168b4d05620cd409287830f0a059c12d824d002e13dc0fe8241026a1772043cb4d08ae04ea039cb4d088a0cca023cb3f0f6a2d0419a81250d8e1e0c3c2825b1082212412680730f061e1412681670d8e2d2c5a6853b002e011c3638624808f23243058047080901ce5698ac7119200cc21e8253021617bc32c87dd111201cc209408386ba0a0a01bcb4d06be))) (q (q (ReplayFast.packedGroup 6 0x84474386e30bae088406c847f0029000e0158003018500ae0008b4f056e1154297806506b22d0443486c7056216bc120808f0ade15ec2bf825f00560dd200ac29d1d760d246da8ddf1d9e1324668833f083e10a42178219002a017201dc00100a200440098b4f08aa02045a0886900022d3c36382b10b5e0d6414c83870af615fc1be83750db6001a010c01304ea0042009cb4b000200440098165004206fc130815c80432d3c1ac80010026004422a8155056210842d780890b8e173c29781e70076077c010403b8d520502010c4cf16b1007e2d78359011211540aa805b0282022c046808505c60a9c02682ac803b000422a836902aa28e41ac82b10842014409e816514f6057415f83970c9a187a009c0131695005e0dd8d9f1b51004e0098b4f0022005c5a0800100a2176436388690f4e0f3c3ba833506b2171c2e784550b5e14bc27f84f3119229ec037801d0b12019415b8647027e00f44cd806d034226dc050803b00b6032c14a82f10ada01ea00eca6314f621a407a87a7012a037c444827d07be1a2c25e87d70eed005e3d3800100a22d04024833480272d3c00085d9135601e45a0401196962d045a780170002004428980510082004a00bcb4f169a2d04039801700ae00445a588690f4e000428980510082059400e835901e61b1c07783350142024c4248a6314ba06f40e0849d0aaa13c406f82f10aa60ddc02d89fd052a28c40234011969639fc0008051002e015c01080111df22d0443487a70692377c7348d510bd2002c5a78d9f02ee10fc34d85b306b21b1c5a68073003a0a7475d82c91e8e3d6c0e28faf1d9e14943ba833502f233443b98da90dce114432f828d003e11a476d82631de20f641c6802d119229ec31c8d6505c201bc25583a7044a02542eb8ce5111216f4248831f004a109a017c51101d100465a78359085a018c008802f0bfa117c11740219cfe005c14e8ecf1d76377c7348d510bd2002c1a48db508821a6c5a087a702f210ec22486e708a20a342348b4f06b221a45a68113004e01cc1648f471eb607147d7865f0d423b6c77882110042005c14e8ecf1d76377c7348d510bd2002c1a48db508821a6c5a087a702f210ec22486e708a20a3423480731e8e2d3c1ac8869169a044c013865f0d423b6c7788211038a01442928cd105923d6c7d7840b19ca29ec6b2808700861d0c73985850852175c217867280433be41ec8639074e35942eb820d0dc61b5c010854e802716cc1ac80010a6a1b1c0b2805110d2024c05080e100ce069400940578002059400b80570a262d3c1ac8051083a01045a086c70b9e1494049803f006a019c0cb864d00a60a4c0a0835309fe0c5202bcb4d00e60b247ad8f47169e00042ec8ef9002e0a747678ebb1bbe39a46a885e9001601440e28b4100d6367c0bb843f0d3605e43b986e708a20a3423482631b521494668816506b216cc5a58535020621a41a48057111e22247d78e7f0cbe007c76d8ef107b218e41d385d7071a00b46b282e1092233941128025014616f202bcb4d00e62d3c00085d916821e9c19a86c70eea29ec464806f0129007e0e28d51045a1a840108057003e109c6728204812b298c1cb80df015d01ae7348b4f0bb23be414e8ebb05923d1c6a885e900163ebc6ef8ecf1b6a0d2422081790d3610ec22486e708a20a342348263008639cc1168edb1de20f6431c83a70bae161420f8d65041a367c36a40438376367c6d4401780a2005c0398b4d168200040b286c715c61e9c229838d005a024c19a813109e22974445854a803b0e7c0034017969623245a7806b012a14e400085b313562d043638073169a014400b825700721a8c0a589ab112605941828a7b09da1abc021837703ee064c0de8259003900e64d58b4f04ae1b1c00b80010b66224c571816500a229ec20189f7047a1d3c19386a30a22052c01b814500c6198a01bc1e503c616cc01c822b0a1607fc1018036812b23245a08b4d022626ac03986a280d700040398b4d00a21e9c035407380e600040288b410f4e012419a40938f4e21a424a409180f226aa039cb4100e626ac03cc4530f4e0cd4016832a80e700045a782f3169501ae44989ab09e6232453d85150d6a1b7c33e881f02c1017e1aa842d0d5213bc0fc4051967e14945a040219b3e0f2200cc12f05ba046408b400180021c9c5a0401386b216cc2a8809301c204cc02d804f0c2500065a086c703d2004c5a58021169e00041ac8019169a16cc158805f06d214ec09e83a5084201ac044815f09b214ec0af8a7b11920e5c53485d5112a22243c28131028e123c02685e10572084c134864d0915006600c8167071d0066000829d1d9e3aec6a885e902f210ec0e28d651696004c5a0801919a2083436b811f001610fc6ef86e7042e01ac293828d08d20e3443487a71cfe29ec7a38f810d8e23241f380f50aa200b424f8079152a057c672807300a21ccc2ae8edb1de208440488001053a3b3c75d8d510bd205e421d81c51aca334410686d7023e002c21f86e7042e149c14684691e8e39fc5a58ce500a21ccc2ae8edb1de208440108b4f06b2004c2d98f81085a04cc10583b30562148c11085d70b7a367c18f40919df201bc1ec852904fa2d6c291839715da287c44484091031021e67b8cf504521ca407d819e80e733dc67a82290a7a1ca41c4406b80d6) (ReplayFast.packedGroup 5 0xac4318808905be151c246804b0bf5005e22185b90552131c2d540138f6a23240c38033036209e2006cb41000604b40098003169a2d043da86c7093e03d45a580170032000c5a0800d1242247c3da81870669003600080511696000c5a68b410f6a1b1c24f800b0026005c5698083079a022429a80f502ca04541b389cb004a0dbc057848d0e6a17bc44a888906ee01c40cc88c9152613b415c8699001a01340a3872e8033101415e8921123e2bc401988c90d322a4c13c4017800214d40018ad30f6a2d340288b410d8e127c008808300160f3407a81650036005420282bd13162bc402f82b903da0984134804f092a137c06886110bde0f041e282d903350056028840b00c610b4005802300062b4c3da83cd0112000429a8165001e00bc07b874b015600dc0af805f05ba11c428482610a02164400c850705560152009c00315a61ed45a6800100a22d04363849f0022020c00583cd169614340b285db0a6a02240af814103f20a5c219842b0b36167406740118d8e242c0088893022a2a3428688c9072e0ca405740118d8e07ec007821500b217c45a5400b8006002c0968b408017000c5a08013002a2d0436380010006014402c83590016115446485af012604943da88690546149400881650a5e00b43c18b4b049a0ac403281d515a600a41de80eb070a091a00ac0031682004c00180010f6a002c0088ad30c7a2d2c22a852f05620b9403282b708ae06b420640138f6a21a4151802d0f0601f2008c0030f6a2d044348ad3054617fc490891f030d002e00187b5169a2d044348af705460114490891f030d000e00187a716822114077400582ca0ac40aa86a9011210840f3848d028201a40cc4003969e00040b28011000601445a086c70016149404984f106ee004c00285cf05162d2a002c00102ca144c363809306b200d4178804100ce00fc120841d09e20ddc0cb88690f4e16bc3268053091a195400282a909ce01fc2bd856d0c75004e3d3833508a62b8c52e834f030d002e000852f014a1b1c0b28051012604e4048400380022d3c00884550026000c13a800b002600045a7801108aa23240018b4104ea2d2c01c836880170f4c1ac81e303ca0a642c88b4b00020144017835908aa0ac429c826b0842141c257801c80072d2c3d3801300022d3c00884550b5e0ac40108a7b168221a41ac800300760a747678e691bbe35442f480010022004c0108ce5016610ec22486e71d762d3c00b822d1db63bc41ac8d9f05320bc47398b4110d229ec7a387a7038a044c16484ab014e009c38e8e7f1bbe17a40058db50692110434d80b30876112437384511d760a34767829d08d2)) (q (ReplayFast.packedGroup 4 0x14aa003ca75152629c2001c0030d7600045a0886901b616d43c285e680072d044348b4b0d8e0004348812b03d2024c4e88b4d0a7600342058213001209cc00383fb07de0ffc03b8002801f0034000800f0bb200c2007c001168221a44e886c70012001c33a400d80022d043678915123200340c3838e801b00045a086c7001a21a403a400d8d8e27443c18a650f0a05ac4cb400b85de27f2004cb410d8e0472002c78514be1592001c0e7090a0502000c00100061ed4005800d0012001422a84b90356202415e4005800a002c1b48b4a8013000c0008005001600340288009001e04f4297845504da2d2a007c40516960d745698165027a16e429782b102be022421083ab09b217bc1bb874f049a0514121808b0c2208fc0c7849d048210cc0cc84cf0a22059425785e502b9002608d8b4a800b000c002812d168100165a5800100a2000c3da800b001a00545a086c7093e00445698083002e03d4007800914f600cc05789fd072e0ddc444801300160004006852f02ca057c15884210b72014422a8539005e025c00e801f04c2077c16c8004802710144908012801f00340018001001e0af450d84051242247c1ef401596822d2c1aa800102ca000c569800b001a16e43da805f0d8e128400a87850f061d9200bc1650bb6005c221813d0b72) (q (ReplayFast.packedGroup 2 0x2d0403186c700020d8c0188361000e29ec21e838f084603d42ea80050f0a061c30d89a7096e127c0578b5b00fe2bac0088397001622543ec80c9073900460a3844705fe04ba004c8c900022d04001800f071a001c01687a70d2221a425e836313a21b1c0778565096621243ea87d30ed614a42e981091146) (ReplayFast.packedGroup 1 0x168a000c0008b4280072cfc5a08525168900065a388c9001e000c002800114f61754534878500c22d02002cb4b001a102c00780030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800600000804000000000000000000000a000000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800600000804000000000000000000000a000000410200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800600000804000000000000000000000a000000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 85, 87, 174, 183, 205, 206, 219, 226, 229, 235, 250] 0x40008240800600000804000000000000000000000a000000410200040000000 hsat ?_ (by rfl)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
