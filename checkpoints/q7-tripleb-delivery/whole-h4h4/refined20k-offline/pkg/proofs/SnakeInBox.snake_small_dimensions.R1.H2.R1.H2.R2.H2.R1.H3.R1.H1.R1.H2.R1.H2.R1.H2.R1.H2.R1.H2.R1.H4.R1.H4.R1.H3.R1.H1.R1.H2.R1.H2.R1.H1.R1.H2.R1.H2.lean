import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1887092ac)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f841) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x10615d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x10f195) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7)) (.fork (leaf 0x17a2c45688d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b5)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x12622c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846f8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f470881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xde19c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e434859) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b21e42c857) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba3546685d)) (.fork (leaf 0x15623c45883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c61847)) (.fork (leaf 0xe61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0d416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3446684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021f43d85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18bf102ae)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de344678c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x18620c21803)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d853) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c31847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21842c857) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e851) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x104139) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5b036)) (.fork (leaf 0x17a2b45282d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be3746d89b)) (.fork (leaf 0x102a03) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bd)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c434851) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744a88d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b21642a849) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2444688b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc33857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56891) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x610a212422843084)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d452895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15787e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc35863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c6785f)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45b839)) (.fork (leaf 0xc21642b849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ae35469853)) (.fork (leaf 0xf61d439853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1622b44682d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744681d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b9)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10f18d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e42c839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1962ac45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x79072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18ff1862e)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220438841) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023846f8dd)) (.fork (leaf 0x19a2744680d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0xee19c31847) (leaf 0x123816))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623445883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742a84d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x6604c)) (.fork (leaf 0x1da2f45682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6989b)) (.fork (leaf 0x104a07) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59833) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x63e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c428831) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c678cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(finish h)⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf617c2e85b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1c61cc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ba1742681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc31853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61b43582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2d44a835) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x188f0a2ac)) (leaf 0x1722dc598a7)) (.fork (leaf 0x1ae1642b817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12689c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10815d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a472869)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45788f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d439835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x87)) (.fork (leaf 0x17a2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d459833) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b7)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2981b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e470881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e434839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde19c27847)) (.fork (leaf 0x1622b448831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d22e454889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xba1542681d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746684d)) (.fork (leaf 0x104169) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43d83d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18c7112ae)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c841) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12222408809)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x10d1df)) (.fork (leaf 0x15a2744680d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xde19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457831) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842c851) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x5d03a)) (.fork (leaf 0x17a2b44682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21e434867) (leaf 0x12581a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be3746d85b)) (.fork (leaf 0x10317b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bf)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21642b855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19a31461845)) (.fork (leaf 0xbe15c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d639471863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10e1d1)) (.fork (leaf 0x1021c434831) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13a2544681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xe619c31823) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742681d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1578fe)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be344678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c234467851)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1922a444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ea1d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x5602c)) (.fork (leaf 0x1da2f4568a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc598a3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2644a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1341680d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2581b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436831) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21642a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1c61ac33863) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578ad) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a22c448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b3)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x20220430841) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b616c2984b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x1021c437851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6334658c3)) (.fork (leaf 0xce18c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623c45883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021f43d86d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d632c5586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba1540e815)) (.fork (leaf 0x1de2fc5788f) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742d81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x85)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578a9) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045f8b1)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x16625c49883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f879) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77a1adcb6f06962f4c1b6434b86e22dba1a4c7eb16e90d165b388590e860d121a3c59316e90d165b38649157a1dc2195c30b060a076a18bc31706550d0e10487e50e161c1219fc421083a078a19ecb11159a2d1219bc4b1066b16ec2c74333947629045c0432d938e0cb2198ca1b14262e02197c3c3078a076a0cec19d131e0cb64e581fa86570c3c0ed43298b7602c411a43198d3a1a6407e8315824e04a40f1431397922002186c5bd0b1d0c0e4af896303bd0c062c782ff877e0ef40ed423f847e2ee411d419d96e2262c0ce898e85fb0ebc1d581da85f70ecc1d881da85f3257450542f786ee0df40f142f5a01a4072147c28f1cc10bce1478e5e85e30a3c72e42ef851e396a175c28f1cb106060c08d7285b706046b842d3830235ba168c1811ad90b360c08d6a845708ac6b242cb8456358a164c22b1ac10b1e1158d5e858b08ac6ae422d845a351a15ac22d1a890ace1168d42856308b46a042af845a34fa156c00b1a6d0aae1418ce685530a0c67242a78506338a152c28319c10a8e0bf8cc484e309c465a42a184e232ca13fc27f194d0a1e13f8ca484b7325c143825b19110a7e1438c84853b2d74163429b816e126c08c42978772076a14acb6f0a760ba41b442938f6a1c443bb40818102076a148c2030d1e25ac343428f9caa000472b428183f6253c4a98b8084d7025c047426994c2298c0ef426596da0d3c02a8356845f0e8c20e82d9082908b669d82091a7908ae6ac8d5b02ef05dc5b942199a922ecc6a541819ace08346b4410d9a52349c5d78d028017002c68b8d2480170a3c086828319d2099c66d8281199609c465d8181045608b411782650432002c80d90191895002e0058c5884330864633426584d231c2117c26518fd08b61178c8e845708ac64f418184d632b2086c28304ce05fc138827f19fa33fc6758ced19ce335c66c8ccd198e32d4653810d04b608b46438c89190631dc0c08c74821b325c0868c90851f0a0c133817f1a263454681828b19f2339c66c8cc5197a2e8465f428b9a0633ac5d68cec850f0a1c63981fd18e90a1e1168c76850733741058cde84cf05fc1408cc882ff0a0c143826704b608b464c8c9b1926321c6448c8318ee05fc63a428784fe32a2141c271196d0a06140827f04d632aa140c271197109fe6508003194509c66578203196109ae1158267193908ae117822b191908be132822f18f90996134826518dd09a6134826b2032405c624426b8016315a134c21918c9099e115825b191508ae117822b18f508be132822f18d909961328267202e4054623426780163152132c21918c5096e115822d18f108ae117822b18d508be117825b202a404c622425b8016314a117c21918c108b61158c69045a08bc808900f188108be0058c4e845b086462e422b845608b48099011188508b60058c508457317c10ccb6118b5002e5ae8c4c801300245fd800a842f00245fc800a842b00245fb800a842300245fa800a841f00245f6800a800f00245e6800a800b00145c88006841b00145c78006841700145c68006800700145c58006800300045c48002841300045c38002840700045c2800283fb00045c1800283f72d8c5af8b7c83c72d845ae8b7a83bf2d7c5b18b7883b72d745b08b7683ab2d3400541d19692002a0e6cb470015072e59b800a83932cd400541c79666002a0e2cae1001506d6528800a8367293c00541b1949a002a0d2c8c1000d068e45f8006833b22f4003419990fa002a0cbc731000d0656396800683271bfc00141918d66001a0c7c6b1000d0636357800683171a0c00141898cf2000a0c3c673000d06163388006830719ac00341818c56000a0bfc629000505f60038625000905ee0038623000905e60038621000905be003861f000905ae003861d00090596001861b0001057e00186190001056e00186170001055600186150001054e00186130001054600186110001053e004860f00150536004860d0015052e004860b0015052600486090015051e0048605001505160048603001505060048601001504fe00485ff001504ee2fb8008827317bc00441378ba6002208bc55b0011043e2ac800882171544004410989520022083c3010009041617f800482070bf400240ef85f60012075c2f90009039e17b800481cb0bd400240e385e60012066c2f10009032e177800481930ad400040c7855e0002062c2ad0001030e155800081830aa400040bf853e002205ec193000902ee0c88004814f063c00240a5831a0012049c18b000902360c480048117061c0024089830a0012042c1830009020e0c080048103054c000407f829e000203ec14d000101ee0a4800080f3051c0004077819a001203ac0cb000901ce064800480e3031c002406f818a0012034c0c30009019e060800480c702fc00240618176001202dc0850009015e041800480ab01fc002405380f6001201fc079000900f603b8004807701d4002403980e6001201ac035000100ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x134c5b94007800e220a33ac77916cd0fb61f68b708ce7000444845f5842e17d2338c84316d519be41f8b6a8cdb26445b8466b931a2dc2334c001056d199e4c78b708ccb083c529466392022db2330c8ff16d9055e104815687d70fac5b843ef87de2dc21f8c3f116e10fd61fa8b70895f083c25743f387e62dc232fc203011d0d3e1a78b6c8cbb07f401b434d869a2db232dc4d516e5196626e8b7289b7136c5b944d989b22dca0e0c1c116cd19560dd8b66810f000c04341b7836e2d9a0dfc1bf16cd194e104870486d70dac5b7465186ae2db21aac35516d90d461a88b6c8c9f1dd45b3464d8ede2d9a325c77716cd191647b8b6c8c731dc45b3463791f22db231ac217168918ce47e8b6c86e70dcc5b7436986d22dba318cb0116e900260048b4e8c5f2bec5ba462d908a2daa315cb0316e918a657f8b748c4f2bf45ba45918b222dd2312c2030d0d17f64208b6a89c320f45b542b3801217f2028c4e109ce2dfa027c051009e2db43278b6684ff0acc13f8d311a52349c097427f9a2e09fa223cf1f088e3c82311cb6b107e3064421462196d6216423b41b983722d9a30fc31d0646076a133cb730b8a2dcc0ba82668c3b037c06e81da8c3728146168a0a8c3336a43de8daa8c2f275c4ee8b808c2b015c0f145cf8b9e325213fc27f1a3d16ce2d98fe08c2716cc7ef45a78b4e33022c1c58319a118465b6804b00b60d42307c0b7051208d2306cfbb1f7a15245b9460b8a8a14dc5bf460996e211a42358b6d0c0f229c4c946059d9a0dfc76746039bf6208c6fe46019e3e273479045ff9446119c50388d503bd17ee5b6834f01ce0d422fcc8e7063e281a2fbc7c903ca07ec00281e28be738ec1b78e388be338247058dfb1bfa37bc5e58de686a70d4c5b645ef81ea2eac079453f8a7e2dca2f5c2e909b917a65b685e786ae2e541a945d796de0c1c24a85528bab27244e28b80866b0cd45ba45d38d321a742e8c0fd172a03e226bc0b70b8a08d221cc64111f10fee39f874703bd0dbe43b8b6a856b0fec5ba42ad82c61212154c439139a2dc2151c36f16dd0a2e3ab875903bd0a0e26b8b7284cf151c2a7422d83fa18da115c7530e96077a0b1c1630e322d9a10cc96b12ce077a0c0cab514b6155a0bfc41f08362dfa080cecd071e3b3a070ca09186e2812005c219056a060411582711aae08b415482a3001605fc13382831a6e34e4145810119d6349c65e80e08203331466c82ad19d6349c0808ccc855b339c66a8ce519f6343c68b8d2085470a8c67a82ad021a342a154c2ad021a0aa46878d23001634e215ac5a11b0108666ca8d93056a360c10c8d84856b09c46a982cb05b60a9e2d08d7e84e30ad4153827f1a4609c41548d10854f34d413f8d171a3d09fe1388d0d1a160a2c12d8cf084e3096c1518cf684b70a9c2e885d304e209fc2e7825a8ba7169c66145d18b06334a2e7cc9100da324a2e6ce47000e39222e5ce85000a3a1a2dfce9311ce3a522dbcf51093e3d3a2dac5b51f662b247d845b596da16d47d88acb1f6516d65b38fb10a623eca2d9cfdd0a7a3f6a2d7cffd042e3ffa155d0050012401a154c2a319f60aac2c1826719ad0a8e15485af0b4e0a8a2d7c58319a9169e65e80a3197d16866ba8b6b0eb635da2cace7916e60bb473b4583999a02e4667457d85c60c7415b45798c861de22b9cf9109ca3e4a2b8ca75184e29da2b3c98916e1079e0f38b7e8acb17142ad855f894e157605781e28ab705b4254455983ca06da14bc3b5052d155e5518c1b155115562ca8b748aa72dbc17b81e300ba0d6a2a8c40d01c6104a2a7c2e909a5153652b8a5903bd152e3b98b668a872dbc24d854180ca0da229ecb170b4e2dd2295c1e903d6076a13bc85d04ee2d9a290c0cd03c51476290852516fd145e429885110ae2d9c02680f68a1f2dfc1428243047514365d182228a0f09140b082248a0b03e407f8859009a2d9a281c31503c6012407f44fb8b52092411044df82e608d2268c1eb011d133e26084bf03b513365b7836f17360dca264c94d12ae07ea263cb71114e28644b48b13095513165b8898f184e2642261cb73011202f426c44ad85ee0d42255c98b16e112a6122823c894f08d411d8089094b091c0f144a390b22174239849d814203d224cc9db13c207ea247c2f70695122e3e28b80890f2ad44688aa2890b087c5ce822289070ba45b7406d80da2dba240c2e1085a103a1cfc5bd073d11fe3e887cf17010d7e4bf835e88ef2dac39e87f3107d11b646781de88cf25f44678a0688bf216441f444793aa27440fd443191a229845514027804a111c0138053086204821b6c36d16dd11766d78dc4889737ec1258dfc888f126c5b7444193262dc221dc73d086b1c3438242119f8a08447e344239e3e108c790443180562e9c02a802506b62dca215c1fb1142264a214c3a50b25102e5d2811c880f3bc478344059eb6083c7ae43ff9fce0ffa201cbe50b2d0e761ce8ff087ff0e747f743fd91a623e21fdc599178a163a1f4c743154d0f862d283df83da16521edc5a50b290f563628a0a879f1edc3dd8b8087572d9c3c1878f0ee50e7e0f6859a873b3fac10a8fec87331fd43f981de872b1fc43f781de87171d0c553438196ce1dc4609876e86eb2c945958b8086e3229c5898a7086cf2dac3a18844833b06745b8436189b22f5426d435f92fa) (ReplayFast.packedGroup 6 0x2db4294804d069d1dc611c8bb504751dbe0ef874d04591db6428876b8e6e21223b3c1c917011d4e3fa873d0ea60e623b2cb750b7a0ad23b1c75109c11d862708c150ce11c560f981f10e291d7631f822c8e9b1d343a481de8eb7067c0ed47418922035422d473d8e821cf40ef47538c8208b225eca6516ea12f45b944a98472120412281e287730ee406c84a88e8b091c05782388e3b2dc43478b230e71187630e871c8e7f1cf421a473996e2229c37f41a394ee068c5384735913219ca25bc4b709621cce58a86268e632d9c0e9804b03751cbe2d2853d0c4d1cb63a18ab715551276139849c8e570b9c33443e187c22dd2394c1f703ea076a393c273012a03d2392c4bb0972076a391c1b7177606e20e7c1cf03a6078a38ec49108b512a605a809509511c6e5b3827302ba06e238ccb7516262954313447988f228c45b84715864a0c9c0ed470b97fe013c23a8a1901ea02845b8470794ba297c0ef470591ca281223ac705143e11d45b84705944a2db2381ca1f14322db4294804d06a11c067958f2d08463c4c77a8efe8dff2dc450c84aa8dfb2dac39b88510c590cf65b5874d0d9a138210bca21042e219419e46fb81fa2e7c07b46f996e61714357c17309a51aae7ba8f8485e33dac7a382f08d4f3c8c79a42eb85d63c52350cefb1e291a7e77d8f0e8d3b3b4c77442a5854a3af234dcea71d7917367538ec28b7f17342df46979c02385a348ce011c391a2e2d08dea8d1337546f545f79baa37c2279c4f31b890abe1578da08be736246d045ed855e366a2e7cd891b35172e2ca86a71e49165617586a11e210bae175869f1df90bae164869d1dd50b2616485f31da90b2615285cb1d7d0a962ca82a505920bac73545958b2a3aa2152c5b5054a1a6c71745b58b6a1a5c70c45b58b5e1a4470145af8b421a2c6f645a18b421a246eb45a189e6173c6e3450f978a168c2cf850e89e70b342d08db0859b0abc1668d9c84d7080c00982fb04d50abe16282af1b1500de007800d03fa0194195803688771f0c0ee85f68533082452f87f3087506a614c81a8859717b4279425b84b60b2a14fc25b1a360a7c2da8d2e858b096c16285af1a3916ce35585b28423084435746f58d561aba379cf8f1f411bc67c68fa08ddf3e3c7cf46ed9f1a3e7a375cf711f011ba67b88f7e8dcb3cfc29046e39e3a3cc236ecf1b1e611b6678e8f2e8daf3c6c79746d59de23c22369cec91dbd1b467658ee08d8f0bbc759428f9c460a3a35fce25051d1aee6fc8e0c8d7337dc70646b79bf2383a35acdcd1bc11ace6e78de28017002c6de42db801636ea165cd1b0589096e165825b19e50b2e6778d0885573fd415542a79fea3fe2138c2711b490a861388da2801709c40058da684ff0a846c642718d660a9c16d82cb04fe09c46aa46b385423642358c2a11b1d0aae7fb82aa873b3fa41ce45b39fb216ca357cfd70b65184e7ea86128d5b3f4c30942119f5e0842355cfad0421169e7d585a68b6f3ea42d345839f4a160a290cf4d0a410bce7a582f2880b3d2420285b71ea910162028f608d4f3c34350cef90d3f3b9c34eced10be73aec2e5c5951d490bbe73982ee85a739c416942d19cda0b422dfce690591165617585bf0b96399c2ca8e7a8b97172c74445bf8b7e3a5a147ce37051d0b1e71a82c6856338c415845cd9c5a0a92175c69b05d6173471585f31c7917362e68e4a8d37385434bcdff0d2337a4345cdd30d13370c2e7cdad0b433664166c2af1b0d0b16696829e855f16d42d082cd058a353469582ae8b4316846bc45b59a3216be6778d04850f320c14342f599020a1a155c2f5055616bc80142ab8556402a17ac2f50b6a16bc80045b585564022108c2111f8616d47dc421184223f322d3c5a71f8216d47db45a784223f2a2c1c5831f7e16d47da458384223f22290c5210b6e3d62290c4051ec90bce17985b71ead0bce2028f6285e30bc42db8f5285e310147af42ef85de0bc42ca8e8285e3172c74842ef8b7e3a7a169c2d305de165474042ef8b963a3a169c5bf1d390b4616882d30b2a39fa169c5cb1d190b462df8e9a85930b2416885951cf90b462e58e8a859316fc74c428f851e0b242f98e448593173472942c785e60b1c2f98e42858f173472842b185e20ac42f98e408563173472742a585de0a942f98e3e854b173472642a185420b4c13f8d5105910a862d08d7c853f0a7c16882c70562353a14fc5a11af50a1e15285830b4e0a84143829f0b9d12de25b8b7286af297c38787e50ca50ade7a28f43056e3d0c23a8f44856f287c5b8426580022db41ab82650a420ada0d6c1ad16da06bc05384ac891727244e2848b06590c065ba85b90601134610180b109a1182623286088d0f11945b88b130c1111f62398b7108fa25744c7468584061a2c343408f84060254047468396e616e42f54681954e15245b7457d800215f22bccb670f7215e233fc20301a202c4047455996ce2adc38c87768a1b09140b0850d0a0d13765b3804b0ab1120e5b98adb0906137221ac209086912a610184d082d305a4254429385262d9a33ec30916dd0f065ba83c106190cde19b8b748cf7104c5ea84148b2f1b2c3ef8290837b105c5d3841083772d9c0dd8bb10379164e5ba859717d2164a205c40b024119e64208b6a819f082c06746778b2e2dd22c7c58f16e916662cc8b7489a7))) (q (ReplayFast.packedGroup 6 0x2dbc1518bd106d920664b48818924b13ac5bf492392d22874503492196da0d4c5e7835080af015402b80f2923f246c37d491d8166197a48dc0d101a6076a48cc47116fd245e23a89158bf618440f149138bc63dea488c467140e23541cc40f18142131a076c0f101da0872487cbcf07e124360b987a492171a4c0fd490989da2dca483c6cd0d96077a08dc1191756046a482c47514320fc2478cb6b0d9a23c2481c16314dd24063f588ff965e2c1247ec2ed037923ee346889d03bd22a62098bd108210b0e16188a916d923e65b883f5173e0fba478c15502a223c45b548f788ea281a411c49f104523d61748b7291e7017420540038fee000c0f1485790ae2daa478c8510e7a19ba477c7e116322c12476ca73181e29e2475c003085a078a474c04d037112b65b68309095916062c0857516e605cc3fd8b6e82e305c426948e18092205a46fc0a5050523765b8889d162611022f3c0eb0206179a463cb1516091b3e36286cf0252231a39aca5d0e69236e5b588890c5a1fac11ec23d174a08e246cc15d04e60872466c6c51197288c50348c996da11cc3b94735919e1cd2463c04908e603ea45cc8b909a523065028705118123162398b6c91872dac3f088510c4523064718398917f09ec10e423586de21c411a485d90ba216407980488fcb077c38387e4917b233c33946558caa2daa11ac0b7046922ee36286cf025203f245bc05d06d122d65b782a317360dca459c53b16e5215e438833c8cab21c437e416790a2215c32a415782ce067c0ab48b18d9a0d7a456cb6d009a14b41a741878cc6061c456477596da229c55a86630eea22b60d281fa915703d403480f6914736a46d581dd03ca078a450c49b113f02dc206489b8372023432a4893843a024c110489196da0b04328488f825604b45bf488d820e078a445cb670e2e2adc31c42c58fde0b12444c36f10e208f21f5cb7107d62f8c1f647cd96e20e943c5c5a507d910fe23a849f087e283a106c20d03f51bd638387348dcb2dc43e6866a8c1b2dac36286228b6718342d942b7856e1b92178c78b056e0bc22c1c60d0b05101615b84048d631e2435845bf8ef616fa168c77b05a10b4e3bd82d28d8f1dec36342a18f120a8213fc78904fd0abe1438789055d09c63c48270854b0a1c3c4877b05491a2e3c482870d1516be3c482870b5d1656143877b0f121652164c2870f121dec1648ee88bdb0a1c3c485ec8b6b1e2414385b489e71e2414384f2859b1e2414382cc858b1e2414382c4821b1e24143810c8b431e2414385a11be11ad600586b48d67002c35942eb8f121dec14382ea8dd7183437a42118c1a08422d3c60d0b4d16de30685b68dd31e2c37546c18f161ba2179c2b705e5148615b8f410a411af63c58f6c8bc71e2c7b745c18d7a1b040ef44978b8214e424b828d0bc60aca443c129008e03f2442c17302ad220e0ed829711030b9c206486b88963822321caad15662e022bccb670af2190c3dc886a90ff0ba420642ed85da2dca43ec0fb172603e243dc0d5023d21de07581e290e72d9c33a886b981e152a434c469008603d23e7ca1d0f9d08fe1b7887103da08fa432cdfb04c637f2430c427085e2dfa423cb6d06fa01241aa484596ea1fac597862e87bf2dd42de83de908717140ba823690831c1c40181de907f3e747c18f86907b218c31c48399f221fdc7c948379f223e4c53f8a83066520be1438789059a186422e482b94aa18aa414c82506a1209e13980f4904b0de41bd8b7e90472dbc12382450aa6208617b82df06e5207e05080a30955207646a88199432281a40bc0f7173a03ea40ac09b048e089224ec04d08e61272409ceb916de3b6c76e88118c0a3b047508eaa901f3b5c76c86051d421a6a406c39d0d5a0ffc402480b89de2dca404cab51551200e58982db913a29c2005c78905b620246cb88071006002a404c2a10015201e0eb8d828f173d9c25e8f688f1335240b18d4a8c1b18345b7477b8ef61e2c5b642b7856e1e245b648059ff60aaa401c27f04e1147e29d851e900318646c247fb96e60ba43fcc53b09a51fde5438a8503f51fc6170841d03791fbe694812f1a4d1fb6232845a8fcb226453847db80ca1f6a3f1ca5516091f6e020865c8fa32cbc2e384168f9f1a6425547cd980a11023e3cb67158e1c5c1c0471185ca19a215fc2bf057a29c455a8b6c8cc3198433142f5870a078a149cb670f6a1c441498c010ce90a7e04b867e84b71ed40fd410d84b6043414f428785ea013c14347c59dae1f0e7558ec08f8336a43e68daa8f7f3e445438f928f6703e402980f483af36a40eb8daa8f5b3c7c2198f208f531714174840d17d610623d2cb7305062f4c26d479d9eee3e1a3cdcda90f9236aa3cccdd11bb10c86530832089333c7c24c8f208f2b2af4551419188820644255479394aa229c55a81948f230b9c2694321912e19ca18dc3210636076a3c7c0ab019d1e366d487c31b551e2e73188a91cc91e267a184791e8919866008660824b0c5409247878ca6077a3c1cf171e551dfe4cd86668123024432f477b9cc60b0c73247798c72061432542a98552078a3bbcdd91bdd0656538819514f118ee31d822c8eeb2db455a88a7030f18dc0c3866288572dc40ce832d0d2a10aa3b5c5a50b21183e42c876a81b717140ba860e81b3036406d81da858722ac1618b708ee7) (q (ReplayFast.packedGroup 6 0x1ba415242c98dd20b22564cb71163212aa106c20d03c52ac65648ab116d92ca61d182d90cd12c9e2398b7096432dcc17486830116134a58ec2ff068d2c5e02386fa91ff25d447f4067882e019c20648139d8e204a588ca5913792c2e0f983bf0166023a402ceff1e321b8c4d286ed0dd60e7440283ff0d5a16dc7cd8f891226278c79587011613180478547999c1217c430187989603242440581e295ff11d42348473140e25a45b847d39b521f4c6d54afd88963812001c80b0005065e3bc81970c952bee2d185f492231f5432a41019d9a3b3c08082f48f6324443f989068a7f1ec43d7806d0a7e0da2579cc010c952ba6426885b17012b9623a8a190ee506760ce8b708f6f1edc3dd833295c700140fd40039212000a4e3cb730ff214ec485c08b0cb10676485819c84ef09dc41fc09b107d22965b889c711491fe63fc8b7295c301cc11d4adf94be10d256ec24904862dfa56dc0ab00c5237e5b9816d11bd1a96352868495b309140b6823c95ab2dbc1b98b9b05452b4e425886f0c592b3e5578ad11555132676684c91d9d2b2e5b7854700d60da2562c12713212b0e23d891895831c843294abf91a6206255dc54909ee2a9a558c531156e2d9a54fc0b709221032374ce2904f6389a138c6e904e22a746cf427184e236da54ecda91b562f046cb43a99dca3b8c1d4896d16e12a663838786952f14f458983f0870b0e145b74a8983d212d44424a87814209cc10e870b9786086a01ec03d00720702319cb6d0c661c2c3314a8594aa1cba47bc46511ed2a0608380ef07e5241650c8475120a03ac1f6463b91aa18ea53ecb7505f61daa537c1a10fb5299e239804d0bdd09ae48d826a94cb29cc6128a7694b729541cc8b048c4b1a343124a538026003c5b987250b7605cc1414a5183c6129404f806980d2260c03080ce949f2aa460b8aa0949b36142f98b671b6636d40eb8d970b9d292e5b88a1f0ccd292644b82190ce506fe5b3816103ba06fa523c22b0f4d29164c687b59e4e3ca43008f0b0d3d1c4e5b387b50e26192a521c2231196029c17b4a3f85da0da251ec0a1043928e61d4896916e1229645286e48d8325a435d43f596e20fcc5d183f4872b238c47283948d772c4c36046b78d761adc6fd8dfd1be6379c5e54a37943225a4508476791ca2a8a0e6c1cd0ecd0a5e0088017052e0b8c246840c8d832dd43138c210c55178e06b866e856f0adc2f145218a42178a168c5210d810ac615882d085430a846db46e984e236e22f1c5e30dd110162f18f7c85df10147918f3885a70b4c3bd82ef1d6928d61698eb08d7b0b4c7574405880a1af2179cf3d05e515265b9854916dd27761ad8b7293ab15344ee4959802a2752477c15f12b11e3e010878e81f704a448d80fa8deb057c37a415992d223ba0abc15902ad20ae4158b748fb7034c3ed49e596e62dbc174854909a50f2e06280c10796105a190c8d1064109ae006826a924b0c744f245e78bce2db2182c4b906091cd64be87348ae73e447c9857312491d863b08b6a89ab2dcc066810509a90a76161829c8be71ac42f94a31874610624d7c0ab023d1f663ec89ae9457239447181de94532cbc3144a25896612d40ed4a138fc2189a506cb1316e927ee4538b23132927d636289ed90e21fac30745358a6a2dba4f5c4b116e5279e4538b6c93cb12cc38849e39e760bca2e4c5c90c55277e29785f493bb077c11587210fae26f24ecc04301f5275e134862e93ab1c9438849d194aa2c4c31549c196ce18f444549bd8e1e194a4dac065024126c65908634935f1a3c1d849ad892a116a17cca1d05f126ae2a68556934b0adc36049a196d621c4472874f13110e36427833287130e241c68b7e932f0b34279845d03ae365a4c9c529104a24824adcf731e023c647958f3b12b5048e50e8a0a80c7047c5cd812280c3018403182209323026c2e8498f9e4e263635e8f370809262e5b58021003217f4337836f183e129c055495f90b2257a13bc07104ed256e17985e31ef61bcc35e840512b63cda4c4c97709c1261e53f8f92930b0c244a185f888131024785498380e201dc110406980d201cc110425b8f72096a4c0c065069525de3f487e703bd09de5b5807700ce088413b894e832f065c0fd483f8042007c00c84a50f1d04d669481351a4d1bce7b98f771f161bcc375839d100a0ffc356883f0b6d25c658e863492cb2dac13b895f8bfa307c337495b9e4e1a841d28ef4871b3b341c68ece92b315344abc89d0ce50e267678ecd07122dba1c6c38d16dd1a9e35382f092ab2dac39b88710c59254e4b683a516e12546471828a929f2dac2fe866f06de307c11d494d919a11b646a846c8b232dd42c88be70ced252e50e8a1092932d9c0e08b97037d251e5b584e1181618b24a2c717156e29c2465c21d00de088a41ecdef1c0919265b3864910790b1668182c48d931b24465494394322db23e7cb190f9d25063e78b70927f2c5453c493d84d2238c339478f862a1e3a252c245094924ee026827301e524e61d689378b4a166a49ac4d301ca136a499c71314e11c7e3da871f0f5d24c65688ad70ba924be5ba85bb03da164a496c97312ee077a354c8e312e6281a1d8c9770d521892182c3b1057a0c14388492b96d6077c1cc86cb09c10146095812d00a20c52494cb6f06120a52233ca1912d2207423381de924f) (ReplayFast.packedGroup 6 0x308c0d78da915622a9c25e8a5714b23e0c61383b7167a2dba615cb750e9e2242614ca031341309e7088fd10b723a8c5b6827f04e22edc3598fa31e6623944838b6f1d72151c3028d971b3e36cc5da8ddf181a1adc35f86c70da6268470f8de7058e07b435e84291d8a3bd476d840703b23c0c3718bbb0f8a0ac470d8b4f16ae117459d82c50b9d307e145854d154d22062dc81db05fe22023edc1ed0a922d9c5b68b6b16e62dbc3a78c2315622a9c52c8a2b0406239c3ed8c1e984b36cc5da435d86ba0d3a611caa5187a2a8260fc725110a1c02475c68d098908ae2a6822b154d22465588a55154d1efe1bb88908d772dd452a86ba8e030cac60946e39ee63c2c78b86e3134a3bfc3808f1313c63dcc2e589131f223e4c3df86f309de23ac4c74bff877e2ffa60cc0ad0866103a442c15d110910a62d28428982f10ec6d54b4b877e2d2a609c2ff12b2076a351ced717750d761ae834c8d0b1a8c3424c1187222b72606c27f04e22edc6ef85f11bb630342e7845c981f07c40f981da981b345c0864c0b893e1134507477b96da0c2c3bd4c09809e013431b491996da209448c4c058b4a3bd2601c49f06c6282c23a8b96923324645cb4c0188e22e5a5ffc0b308192ec610f8bb104412ff622e8dda971b11743444613867e104a2c1cf1f1e421eb410643ff8b06184c1ff49e19d5a3b02106c9e1041908e65c6823897f73b047898bf99dae2eec77f480f901e2eea452cb1311492d264538b4897ef2dbc16e837706951576789898e8827105c20982dd0ab92fd670d82b097df11746ed8dee911b105c033888c80972db4025837d06a520367c48f9b0b6e20325cbcb9716d92fb603382f697d70ac43e28bba972f19445cb83548b6b16d42df4237816e2b74142823697c7229c589819097c33e443fb8f9297bf0dbc4388235178602dc11b46e98dd2076a01bc043006d046e05b811a95f70dbc2704657920e281a13cc27908f62bea31dc6570c7528460f784e08d3b28644698a10854b0a94164869d17b718147504bd98b3e19da5eac69b0d392f465b68469069d284e5ba8b1914252f3e4698aaa84ab37ec12a8dfc979b2dac3f5895492472dac3a187e10cdd0a1e14385951e16180435344279456248a099c0ad0266109c0674bcb876e11a43a04bc98e42194a5e3cb670e762adc3894bc590de2ea2186c3b706192f065b58b3b968e2cea5decb6b0e8619ba5d9c1ef0cdd1f1675c8b6f16da3a8c30287c48e971d2c3908b108d270cb434984c496ef169c4064b6995ba08925a8c7ad03c62a2678f842d1e41203e75c8b6f1d5a3b0440748eb9e3e3c843d688eb0931229645384aa833b22940ce4997913a12aa4adc15d1511097e6fd825f1bf925061db82b48ed72dd41d6876a900b009c5d94789913a25023bdcb6d008a19741b283528dd30bfc2be46ad8d5a0ffa162cb510589172e5bb880487532da45a8899685e32ddc4ad428787522d445b486e905e21dec14387890b963cd2379cb770de520be5b48b51105d1a761d4869c8dab0ea436a44078752101a157cb51055d0a965a88b6905491a2e5a88b690d1516be5a88b690b5d16561d48b6916a21ba42ca45ed96a217b22dacb5116d216d2279cb5116d213ca166cb51059904365a8810c88bb2da422e45a196d22d442d046b596d21ad2005cb69001637346f142eb87522da45a886e905d50e765bb839c87ff2ddc1ff4bbb87523bb25dbcb691b952ed65b48dc883b30ea477740bf904a0ddc05f81d90abd2ece02c865c975f0d942054bad83de188a5d5ca1d0d8a281a098c285026226ba5d4c6c510911dce5b684690ee50b265b483a916a23ae4164480d96ee08444064ba7814e088a3fbcb0104161fda5d2c53d17260faa5d1cb771ee61a8479689e3122629143794ba182e608d25cfc16314e630f44814b9b956e1d0c5514b99867e2dc2474cab516da2ac455b88e916cd2e4e58980a116e12e46580865a971f2dd44b487188d231a441584b8d82ee1e9a5c5cab115452e265ba8b1514252e1e5eb834c970b2ad452a8aa29707041c05e81e296fb20645b6480994aa20225bdc0bb014a07025bcc8a71685123e5538aa1185e123c5b64b7796e63f8c2e38fe48d672da46e586b28be337d42f8426382ee171c3d2425f84c6097c0f14b699b7e07bc6e0486b9bce37cc435447988f22db25b2c04b06fa24825b1c04b09592d864898f888eb70cc422041a183421d6a5aec50d16b92d7e34b85be96bb12940f1809f04492d6e20a8ba9082d2d6619f83a507ed2d5e6e8844b1bb220f25aacb511a2e1fbc1664b5383be24b43394b45968a2d4667580d719d92d3e6ed8def15f925ce35e8ec4917b25cc45e48d191a2235c0ef4b4d8b7a0e942d2834717e60f825a5c0b508192d2655a8a78968f1f743ef81de84b30bdc12c88248acf2dc42b38c370cd52d1668b810c96872dc450c8440968327a44c24b3f8146028433548fb96e21b9447d84c482e32dcc39282e902e12c5e3ab865293b7058c538420d885a276c106489f82522c5a3aec5c5113d1b0e361875c967b0ba42e288a096772dac429862296732dac3f08622966f02dc5994b358562381470d43a38746076a599c40d17c6103a039c07303c52cb640b80fd08ea207a3e7c7cf16e10ac637482b08b7f1ba42df42c78dd20b1a35fc6e90d7d0a3e374828e854b)))) (q (q (ReplayFast.packedGroup 6 0x16ec2ed813b088a23944718b9706fa30441948b6d060e2e5c1b286c50e9e15244488399128e0d7457d888902e60114628432996da04ec5b78b67060e11145cb837d0bb614dc608837706f22dbc29b81ed0b762b6411e85d7099602ac287892e824b2dac09280ec83572db41838363087a2e5a092c5490e9e309c61140ed96d62cec5b58eb916da2dbc3028ea31b0a09fc138800b0052345c08685f316e6151c6cb85cf176a377c35b8b671756239c3628c03148e21ac36386d31bce1d3c17c88e311ca3ccc3008fa316ae0b1c35e8ec51db607647088bf51d563b043518be30db20adc1c68b6d16de16ec0f68ad901da132c25d8329047a1c0412387ca81db3ae45b68b6f0c0a3a8c6c2827f04e2002c08685f30a8e365c2e78bb51bbe1adc43586c70da6379c5ab82c70d7a3b1476d81d917ea3aac76086a317c61b647b989a50b7607b456c844b1ba214dc09d8b670d2e04943718b5f0d1211746d48dab153e09cc0f081ab01d904965b3888516da2dbc09280370e011f2e03282f706b50e363a786c505f22eac47188e5162629541cc8a5b0d02188c5928ab3155a0e3215bcb6d16de181475c8ea31b0a04342f985471b2e173c5da8b571c222fd47558ec10d46112c6e885370d8a180409d836f050a251c2fe8399109e217c7e88837056e2d9c22e8da91b562a7c48c87cb042a0cca15bc68916be1b8c7808f191e56278c15b8f731226203234bcfd11e020bc478c8697068d291e5d586c5134124f660b8da891971c8452346f39f22000c7c940ed96da013448c859f01da232c5dd4405965e1f8a092cb6d04060ca4058854d02da25bc2f4837706c60d940924171880a1bca009c013001e05c2135c013002a09aa36ac8cf02ca292235fc15502be24f2169c6bf05a50a3e14782d28d8f1afc363439d851e1b1a153c39d054d07660ec86d497c707647824bb783b23c0a150c2a1176d09c61388bb6858f38841634bb59b6a2ed22e3c5c716e506ee0dd8b6a94231d0c508450584f61412106c20d16d522160f48884914b22945b8442988522dd25b2cbe316e12d365b28b6c96532d345ba49a191c626824acc4210b8a0e8424680af05d21062477c15511dd1f5e00889588d831b045ba478f803e1e3a37ac1550de91d2e3eb874a806f034c01b46c391aa1b0a585c0d116152aee15d8b2892df2ac455d491192222daa1b0c36116e5055e25a8156864325bc1904b8380ee2e0a34bcc05174516fe34b85be98a726343508f2695f72bec08c4c358e9e30d243dc88f10f523ce09488f298a302c40ed4c4f8b4a2a1a626c1f3012a0872625c0950cfd31260b18c30988f0b5c3344c4584f619ba268c09909a128ce5198970988705840db4c41813e033a61ec36f128d30de3fa8a2a986b21c43ea84e0969f381434846038c062d3a608cc11094930ce0b1821c98632ad44538a70985f223c37d4c2d88ba17da615ca1f08e6131234bc68b08961a5a614ca1911a6283a212c425095d2eee17b8354913f227c19f46718ce2308a526ca4d1769234676c8bba8ce32ad43ab875911a219c2609c5170c592cee3628bab11ca238c59d480d8dde3e0c4064bff8d9628aa301c6031c092fde17081e297db0ba45f64beb89362ffa5eac8e511c6275254fcb6d009a11ec297835c928318940ef46038c06379a3bdc77b0b7d1f6e2cb8643183d1f162028f888ef72e3434b4745820a078a371cea316da2dbc75c860517a900a637180290a92234c61146e38e9e2daa359c44b1c091a3606b84e08ce3153455445659432234c50344a996ea16e44a042c59c3e0b1a158cf9116023e4a014c02916d615241588b7511c623941cc871885631d3c611420d8faa214c33840bf88660832014cb730052151c5b7402d8e56076a014cb6f16e600a41db85b905d22a7a014c54916ce2dcc3ed8b6b0e9e308c47385b91d462db46c2827f04e22edc3598fa31e66238c4728b6f1d721814025849b1c221dec6f3844b03da1ae414786c70da60b142a48b6716e61f6c5b5874f18462dbc05f88e709361dec17485b9169607b4014804b11ca238c7998fa30d8a28742548eb916da2dbc3028ea31c22379c6c2827f04e21acc22586b9051e1b1c3698bb7167637446ee8df31c12387c16386bd1d8a3b6c0ec86d503da126c5b3804b0b7200b45fb856506de251c1cc8fd108523bd478186e317761f141588e1b16ae2ed45268d17021912a6609820902e628ac3a2868d167a0e9426280b709510b161628273009a17a4526834f06ee2ed423985651bbe21ac77a836f1c3e101c16386bd1d8a3b6c0ec8f031852379c5a3839916ae3f4470d8beb0dc530a627080d715b22b142a946e39f061b8a3bdc8e511c62684365854d0ef500a64738b6f05d216e45b684bd09961dec0f68b4b0e8a1c94014835315b20bda3bdcb6f11ca238c473874f16da2d9c2a4887112ee26840dd862d01ae241c13d8721009a17a456287af162e0bdc0b181dd036d02fe2a48b730fb62dac3a78c23017d06ee4388c28817f239c2dc8b6d16ce2dbc1748545009602fc5b782e911ca238c473874f0b722d9c438897709c2035c483877b0412126c5ff8c12817f07b4139804d0bd2226c1a781bb06c60bdc23d80af017e10bc2074c2992ee251a5e8cb6d009a2f42613c8e318511f6e5b58549185615245b387db0eaa36145b98b6b1122) (q (ReplayFast.packedGroup 6 0x1f62194c42b065a0ca2130c66116d90976130825d03c5291650c88d3141d279e5b985b9164126e60358289115912be09684ae935f026c282447f88fe152a4c3c9871f2126b60f9808e81fb026c07e4069813601a24adcb730b721fea4a3c1ed0b7a0d1a49cc27b10b203d241ec851168e19ba292cdd9107a2fd213cc52504f124be2de8b1c923328642368c0a80272dcc2dc80129203049c56d48ff8fd61c1c17848fb8196039c56a48ad8936046a442c37d124d21e6246845a906f049c4d7481390a62036362866e858f381416347db809a11a407b47d79306078a3e5cd0316a91e1e76d81d88c6f279c31b477397aa308a384c87104f618b2380c31117951a06438874f0d0100265208b3110f2002236bc48103c519ee7558bfa855702cc33d42a7854e0aaa363c8d315491a064298ba88cff1eb4353467783da24e2336c191030e1102312cf2705e5172e06a89ac898328d4762432f83da1304267832f1895142e0fb867e8997133c3744045808a2dca247c74d0f0d0116022853b16dd0c062d18300833f067c4ad440981a219b21edcb6d06221dca1b2c0d715890d8e5b587e110a618321aec5bd16950bc658988fe856f207c5b441838ed62fc40c14259821a173a0f2cedb176d060e1d683da808b2dac02285490e9e234c611404b809a11a407a404596ce2db40268b6b009611a4022840916dd01165b78b6d009611a45b58b67009a15245b9804506ba2ac43a78aa7097a12a2025cb6b16ce2db4026854916e600a45b78a9f0a8a2f4c29b804b16262954204874f120225bc3408a1f08e2308c5598aad11ce239447185e914b60d8c1b28377164a060c312850b01ae2ce4505884b0665060e2dd827315ba07b456c848f013602ac28782208097361413f827100160bc45a285f316e6151c6cb85cf176a377c35b8b6b0a921d3c75c8c2311ce2db430285370a8a2d9c54f8f331d4600a43008fa3008a060c6f3886b0b7607b436386d31c220b1435e8ec51db607640f282b70096034c265817305fe0cd20f2c545153e14dc12c81ed04e63ae45b686051d4637445ab8bf51d563b043518be303ca0f5477a41e59ee61b644d2844b1fa23bfc78c8ba30dc62d7c344845d1b5236ac3cd81e517c23e0c2e546258b76223c18a84e902da0944141858b04790f562d280a10441060e2a48b6b16e6151c3a78c2311c623941788b6d00522d9c43889771342035c365890713de1274115854d0e421e9c3d78b1703061c245358a6d065a1102180c59f111d0bc65b58b6716da01342a4802905e20f545b7846906010bc65b78b6d16ce0bc42348b6b009a2dcc022835d15621d3c34084bd095110262a4830186ba1d3c44842f196d63a8c5b68b73005201146c2827f04e2002c5b38bab0d8a345c5b78eb911ce043454f85450a8e14dc30285f31b2e07b42e78bb51bbe1adc70889a1073a21ac36985bb056e132c204830112320bc40f0845c881316b45ec43d5962615245d58a1d0d8a239447183d514b60e645208a3b164a26e4312874f0456190c4278bc4860328743628a0b133a2eac47288e70b722dbc24d85370a8a07b421482b50cee102429e88fb04120c0403289a106b60de428742f1943a281c5b78b6d0c0a3ae47998fd11d4618047d187011ba210f40f682c70d7a3b1476d81d90dae38444d08bf51bce3aac19a844b0d123b047b98b5f0d4626943718be305e11c063a78a1d141628ec5208a0711ca1aa42a488530d322d1c5d68ba90b760cd4437867717ca13144e4899b0fb5142e1b18bae808b142c02246b38d42291234bc10705ba103a336c0b30241116602e8086887b37446ec85f70d650e5e78c8f2a83c336a40f08daa808b01145b5854911a61d3c611438d9ba216bc5af844a86a728645a18329980e19b215bc1ed04b208f2025cc2311ca238c5a388e70b762db4026827303da2b1412c8ad905ee08f45cb835302ee287c5588b11183e241c34782911416266c615404596d61d3c025804516e62d9c5b7813b0a92308c4738537153e09640f685bb16da034c068823d02e61c0212ccb6d04ae300456e404583da2dcc2a48b671846239c0228b6d009a04ec15b85db08d22f444568817112225bc25e8259111d0ade0228b6700962dcc5b58b6d0a922dbc54f85371846238c47281ed0b76239c139804d02762b6456282f7172e0d4c2388ab115ba307c11e82030d9605cc601835b00ca1c02025c5491846012c06b89a0809715245b38b731846239c022827316da01345b588e511c62dbc4bb854710e22b144d086cb120e15343908ac112de1ebc0b1804b06a509662d6859f0b25012e0db81dd05ed01165b580450096116459d404b96d61d3c02284590095095e56e8397182106be0b9823c8357096412b8824809715245b38b731846239c75180451c22361413f8271001637446ee86b7073a2db45b580d7005218047d18f3305f20e3447288e316de3ae468b85470c0a04346cb86d30be6173c0f689a1176a379c4358b570b76112c1628bf50d7a3aac4098ec103b21a8c5f186d9056e012c558896f04563dcc25e8203134a1a5c3718b5f0d1211746d480d3035e2214380404b8b762dbc5b3804b024a2dbc2dd8ad916da0bdc2f44125804202ac25340ed8d8a23944718bc0808b03b40928b7316d615245b38b6f0e9e308c0d58b6d060e2fa43eb853703da) (ReplayFast.packedGroup 6 0x10423a8b6f000616142b483ed012e187c53781da811f25a45728b41126501065b785850ad2161c047896912fa2dc42c088f9021e187c020408f96de023c2fc8a6f000616142c081f703b502460548090811f2dbc0848a6f0006023c0ed8580811f035c2c285870166023a084cb6b0bca035c5b785850b0e239c1848a0f16da0e1c2088b6f0646000c084441188ba1b2c36687e10412241c37a89b30821117630f826b0cbe2dc40518b190e71104658a870716090e1e5b78323000604245b788e7181616142ba840d05d22dca084c0b302110d5e059826a8523161c08781088083000c2c38363021e06845b587e10aea17642ef841f0b02246c0ed81fd0082201419f82910d96188c49f827b0a4630ba148cb6b0fc21d3414882350dfa18b413d86fb1136148c447429182ee06f2087c0b304d504262c081da80072fcc0018017002200543748b6e8007000c5b885850ad215d42ec85df17e603040618109000602845b8410985222dc42108b6f07e22dcc29d865915aa0424087825285230aec06180c116de126c5b989c70a7622dc0f142538f1e093c1298b7e837b1f840ef87070e1e123a0d5c04f0bdd01ce13980470bdd000e2b485870bb2177c5f989690e220b0c06080c306ae0af415c8b13000601cc25580a303562dbc266853b16e506e636280d7104d06ae5d881ab16dd01ce2948a1d143e2864381833b04e601cc04d81b9095a2dba0dcc45d02c21424261822280e709cc4498bb11276015c039416790de21d42ea41538baa1d6a001c3570e220b0c15e82b90186030400085850aea161c5f98153143e286450d81b9009a2dac3f0852900061b3406b89070d961c1c3878749137a0e1c0bb880b046a1042001c9690f9e2dac3f08b1302ce188c28487510ec609ec425806f10ea17bc32c80a3000629fc14841b9809a2c4c29480010371054e5b5871106ae2c4c15e80c301820b0c2f28969000216142ba8bf30882159c4b4871106ae2c4c15e82c30322110425580c114be1c3c5398b1316d61f844b48a5f160a269c38781530d1e00042c2857517e606f42198003070d159e4838a0b16de127c4ce8b73138e14ec5be4411862a304a148c6170acd059e4b487cf16d61f84311893f02ce2454037874d05221a3c05c8567086626a4208493f96d61f8431188c304f6226a0dccb6b0fc229545cf851b14e623b449f81b90e1e2a4413d89070cdd01be5b584e1188a0dbc43880af0bde01bc11d4b7d97da133245aca7f16e614ec32c4387850605dc24743578e22030c06082c312d216142ba8bf316da0d5c0de83d701d622d41a9843316de126c1c348b58e22161406083570aea2fcc2c38569018606f4139898301d62dbc24d838796de2dcc4e3853b052a078c01f88b486af2dac00085e516da28644b487b10e22030c06082c30b0a15a42ba85870bb2177c5f98b6f16e61fe44e3853b11f622d432c8b7d16e6030c5b68b6f0a7623ec0008907021e05dc50c89690f621d2436589070d9a2a641ab838705592df6505849b06d201744ce862303c609ec056841907ae0d4c4c14adb84e61294034816109091c462c28bf30e212776045888c8e23005c00a8b6f16e6187c388430f91ce0c3c5be48b393162dbc05b894f048a2b6c4ee805d03c622cc4e44b5985822d625d1cba316e90e3e4b4838f16e9299e13d885110a6299c5b3457d97ae0daa1fecb6d156a0ff225fc4bf0af92fee25e8a4f18362f42487cb71121e0fba3cccdd910d637d43cc4be984f607bc33740cf884202b409380ce97cb171420c460385d2019a2d0cb450d62367c6128ddb0b42180c21e4bdd896a12cc06c4bd985ce1d725eacb7512d2189a149cb670e6e0a4a5e9c4650b952f4655b8aa283ef07dc6254af39a2e1fbc2f648a396de0dac5ee834a8ceb2d9c1e787370cea2ba4579467596ce1cdc1e786748e3b2dc44b5871c8453026432f4227914618645b341198452089c08c4bc58fd618ba5d3c1ef0fc22ec230ec3a10c3925c6050827314cd16be6818d170fde0e3222ec161174e070a0c7ca1b12e106360c6818f000d10f65a286b11b3e30942e7845d087a37442d7844b0d212eee5678332975f006400d801d0bad2eb65b9853b138e19641b98369007e04140344ba98c8e21ca31bcb6d158e18da5d1c5bb068d2da624d829496af2dd458987070c4d0e3e4b68969128d0bd61c782f496ab1b8c34f4437886e0fda066c36d019a0da2406c85910192d2e17683688cbb034c32e4b3b958e2db2598c3990c4d2c86139804a93930ddc4e44b1d83de19ba330c48d076e198213cc5d904f12c3e24f849501c106ae1bb837d035529f66078a7c95f71694050847305f60fda56dc37b04ad0e1e252838715b92a9653781da945b216c516425d90a21c5c32541ab84ba06aa4e4c2dd06e5250e4ae8b1b13922de2499c8e70612250c507470b84f61c2a3dcc7b90c9d061e5b688a7162618dc0c386410e0e24ca33acae90ce911fe4e4847e953f0b7c0f14a77904a14743284197832e29da034c4a500d2078a1b8cac70e1a297c1b84a2996ea1fac5144143894a050c56e4a49956e29545384a2d945a29224e2c4eb09ca2dfa23fc9c5065a191c23f470b8e1622fa524cb0f0c6910e65b688d5087127464e88b74948f2dfc56e826d04411f66052821a849b0934412466181b211a422d442b8d96))) (q (q (ReplayFast.packedGroup 6 0x30c2858247158e01645b68b67158e2dac39b87e110a2085c37e88c3162a045447885e30c9621d4365877d1532233c44c8a7b03920f3c1028a150c6606d45074059917e091432583810c8201641cc866f0c5a1b2c3be8a9880b316045b6826b00062d9c2c285690002233c44c8735004e076c17681e3120a302c130838516de01944514027803a16041358001119e246c0ed8059004e10fc07d40c380062d9c00a85690aea161c10f80e5016d01de00a800316ce15a42ba8587014201dc10f80b701c901de0878ae708e615a40018b670b0a030c03b83f705862922061c58701d20d5c00185850ad22dac2f285d90bbe2fcc2c0831704860914124825701ce046400882bd0cd22bec07184a50d9e030a08cc31708e6246c0ed89d9008604b418a851d05820d62087c0e9002a2dbc2c3856916d609ac08a8485021e091a08ac7e1118d039e23983ed057a039a087c581014211cc2b4826b0b0a161c5b585d90bbe17945f9850b021e0fb415e80e7048a087c58a87e11609043e1848b1302b22c14242824504ae043c3f9830908e6142427a803703b60af400082650732241c40e410f89362b541b6805d00ca078c16b81da81d32dac362800316ce2164087826b0bca000c07485750b0e17642ef8b6b0d8a2d9c3108859106a1fd42ff8b6d0cfa2dbc24d88b2821f1d0c2fe40e980062d9c5b587431019039e28583f107da076c07581e3004e03ea072cb6b10a21f845e686fd06de08ea049c0271175005607280150126028406782468127160448d85870aea15a40018b670142024c08c810f0b0a03a402c841d02ca0fbc08a80cb01ce228a074c1190b0e02840018b670b0a15a42ba81d5016e059407441d5823e02da02cc3150b02078c0ed80590815024e5b587370106024c46d827b10a208820b2c41d07de032c20c411989362dba074c129062a129c0498911179a09ec1ea40e5802a03940b280e916d6000c5b380e516de1cdc3f987f504d615d42c385e50bb2177c3628859143a17fc4c28a0b16da127c45940e996d61f84050815516de1fac3f987f504d616142b485750b0e2fcc08c800f01a60c8c03281d512321b5420582ed16960d0c28480e90cb9075606980a116da11cc0d58043006e276410084fd024e08f404184ac82cb2dac00a80e5073207f408c412b95b2154a08cc5850b0e312c0ed858081cb00540018b67061e03940018b67061e16142b4858716d617642ef8b6f023209ec42880a1112604ac13d858700062d9c5b588510ad2028444985e502aa057c0b2830f04d616142ba8a1908ce11b436a80d7141e2c4c58289b311fa0f441c3412b8256246c2c0412b96da0c242398ac50ba2140c096812b058210dc53b411980062d9c5b587370bc618b41b785810b0e0d5c0ed8065053503960ea862304f600542c285870b02246c07280971239039600a800316ce2dac48d81db0e6e07f40018b6703aa1d841b7826b0ad215d42c38b6b0bca2fcc41e80a107aa06ac4498b6d1032186c4738b6f093e019408e8315175a046407287a4870f1ecc19f434396de142c30f8bac861f2dac42c860c83ab000c5b38b6b0d8a1b2c483873d0ca605dc104801500062d9c2ba858716d62c2c0ed81d504f60804444862c83ab02840d5837116d906ae23980430bdd030e5b380c3061e19a41738b7281872c4c1c34015800209ac0018b670ad215d42c385e50bb2177c5f9834315da005415d80c101860e4c5b782c3057a2db45b38ac714ea03045b588b50e6e2c1c58682bd16da2d9c56382bb00022dac4068b9307360af45b68ac7058609ec42688310c36127c0ea833315d20f2c50a81b5035619121cdc66f0c721b343658907009e2a645608177047a129410088ba87272c545b587610d8a035c365873d172618b413d889309f629443d988bb08de0154523853515a900565f98015002e2dbc00886e88687000c5b383870b0a12fc5b7426b80062d9c2c285690aea161c5b585d90bbe2fcc4b48af512ea25f44bf8af915d62dc439e880d021e09ac1a18851014222fc1ea8163072621445b880a1117e058c087823502ee01e424781fd03b60e1c25f8b6e87271d84346833d1162123c104817716e61fc425287b3117611bc0138add0726076a1a1c26b15f225f44bf8b6b00062d9c39e896916e22bd42b485750b0e18b43378235116205dc1a1865302c628f21c9c5330f210e1e16182bd167629c2135c58716d6000c5b38af912fa25fc39e8af50aea09ec316866f046a22c40bb843484af0914123825707260e6c0f141a196de2b64020c1e305ee0b7c56a4003800616040208b0b03410106001826b00822db401b8b6e84d72c2c0ed41f796da14a400c801b16c502c647d88f90206038c56a40418082000c2c285690b0e07dc02080030ad2161c05088d916de023c13580b083ef131c05188d916de07dc047429184e628f2084c17505120902054c53309c61962037c09d10f901065b7804116e2000c2c3810f011e003c148404180822fcc5b9853b0d0603bc4f382e9163202a44ba836305862dac3f085850aea161c2ec85df0936014408480ad08322734038842116d62d0c2208b6d08ea01343a7887d01ae01ba084c49b000616040f1808f00ba1022054c0030aea2dcc1748beb0b02023e30f8aa4808317945b7804101522dc404740a98bca01045b7808f0b02) (ReplayFast.packedGroup 6 0x217c51948b580ba0daa447cb87111d0bf617e83f68a3b14745b348b3897a13e45c548a98442089429e8c4886ab0ddc1aa488f95620e1c1a7482d96e202842d283f68f8f15241b946919566217c5138b0d0c691a2e5688aad154d19265048c39140d068e345844b0d2103261608b9680b7068c5ba4027804e3c82019c0c90066076a02acac70e2e192201ec03d06b6016c02a422d91ca08b2271cb6710a21f1a028c05109c613a444742559b5636a46fd8dfd04aa20b421d48a385d22dca22fcb6b0e86117a448c8d317091cf638b873c86ab0b041aa464d982a1932441c5c51105211606a80d714091a0e5b9853b09621a0a41ec3a5067e106214dc36f053520d643889888bff17fc5b348318042008c5b7830905ee0b7c29d8ad4905f0b0c1ed46378c8218da410c1ed09090d7e4be897f06be0fec3b3472d8a9a1cb20d1ca551041065e5b38717156e068c1fd8196904f25746144821962a1a3240cc177162d204e5ba896916ad20365b68529009a17ea405cb6f09360ba456541a38e2e2adc0d148058cd61b9405180f48fe320840f1439b96e20e841cd47ed931a1f3e2118f268f2b0e843f6477d8bca0c7c3be4791815e31023c7c2e90936106239ecb670e7a18e23bec3ad17a512a65ba84b10bca12a2037c31500de078a3b5c35f16e91d8e5b982e90df10ea641783a916cd1d6e00f8019147225a45cc88a88ea7246c56247518a9214ec527470989622dca150c2a11b5209c413f8d851b062efc6d541a796d61d440d3415382a62dc223fc47f16cd17e64a885f88cc30c1c330432986522dc22d0c70916d51046258841089e713cc2d0474996e605b411e80bd0f49039627980e48e7324bc5ba42f18fd60bc2202c97508090e6e1cd8b7080b3214402c472393922dba38dcb6916dd1c4618f89328df720345b546f5928e2dd2374c81316d5060e0c18b7486cb1b141b246818faa1a0236acc3516d51afe29488908b1f2de45b8440396ea100c2c7468d96ea18c461d862687570eac5b543b396062dd204bc3b3012d02460688090819f02740674677959a28b2334c94316e1197e24f8b4a8cbb07ac6254653864629ba322c97d0d7d0aa61548f1e8c67027c4874621803a006411346178046007c113460d8b8a103a2ffc04d0e3517e63ac828b0eae08644ab45f5867e2f922f1c04f01e9160619f8b5a86a70d4c5b8457d95a62daa2bac575063e2dba2bac57516da0c1c5b745758aea2daa040ca5503a900d60648035010115d622a844f0aea1d943a788e7170915d64738180807f0dcc01f83688acf29545c445358e462d9a291c96f06a1147642c830e87ef0fdc5b845098b762dca27ecbc516e913ee5b58743107913d641e8b6a85e71ed417944c396de2fb41748372897f1524553448f96622dd2237cb75181e1daa02ac055038111767cb8fcf16ed10de5b9865917721362132ca5504c9104600185bb0ced0aa679087ad05511026295822087ef0af41f643ef8e422f243af87ae87a317742fa43cf857a24921e5c5291241088e0f68add04450eae2fe8c1d09c10e6e04f842107e10e4e0f787e10a0d0e1e55b8ab516ce0e160268b6c8703035c362849c86b32dbc2a3806b0afa2b2a1abca5517350d0e5b388590e6e15e2187cb670e6e1c4a16bcb7512ea28a461f8844852b1c1c5ba4097812e142a13bc09f176109ae3a1879484cb14f42d2863084af005c00882ff0b7a10320eacab50aad06d661286191499046648584d281631d0c5b34027939e274c5c0401596e616ec48640038b022dac08c87eb0fc21fcc3fa8b6f00062d9c39b826b0b0a15a42ba85870bca2fcc625861f002a035c48d827700020e640da8165004e2534236864103aa1d4c13d8679158e0eaa013cb6f0b0e15d42b48b6b02321f843f5800316ce1cdc2f2801501ae09dc5f9858504d6246c625861f00020e640da816500ba2db41be892716de14ec5b9401596de005429d8b72802b2dbc2c38b6b02321614625861f0fe61fd457b826b0ad22fcc14a86cd0d8a241c00081db00ca00545b7800103b6019430f80b104ca095a00ac2d70b0e2dac08c87e10b0a312c3f987f515ee09ac2b4826516e2028400a82ad048e009a16bcb6d0a3600da14acb6f0b0e2dac08c87e10b0a1fac625861f0fe61fd40018b670e6e15a42ba85e517e609dc14a8b6f093623ca14ac1650162119c12b4265923228fc36a425796da2dbc30f88fb040a311c27e803703b509260b2801f00d108165b68b6f11f60ddc2f4420196de14ec172836883ab2dbc02e881d11aa126c5b888f70142015c1f680c1114506d662382b905762db440e8b7082b3180477b411996de126c5b5800316ce1cdc2c285690aea161c08c80e90c5a09ec0ac80ad130610641748b7282b32c2c5b785850aea2fcc2c0861f036a05640c38b6f0936078c02e829516e506d624d80b708320ba45b9418796e60ba44e34165894a078c2428083047905665b7861f09360b74075810313021ba208ccb6b16162dbc24d85850aea161c5f9836f10e202dc08d823b00ba0194123824503c6160416e86e9021f03ac20c4027848a009c25240e996d61f8437e40e7809204a407b40e58b422fd2061cb7116da28645898ac716f22d940c340779e52263202cc27b0142087200ac0a100ee2db4074801504d6000c5b385850ad2161c5b585e50e6e)) (q (ReplayFast.packedGroup 6 0x1a245af8ead1d820764407890d0db22d9c1398f3314562a842a489071f460e041b287cf16e23bd477f8f191e56278c2908b031f9e05c44c68f270d421b8c53a89b706412c5e4488b6c96070c2c5b98b0b136b0cac3928762845302d41d3822881bf037c4da4a9d86de17f2421cb710432131206dc0b701b62f0c4214a4f91ce0c1c52745f38be630945da8a9d0b9d2bf65af822717192bee6168b3508952be66128807021924765b7830712392bde25982e50ff12bd65b9853b086d202e5b7861f10151e9e03587a68c6f18dc5b64aeb8a7a163a572c5b905d22faa43fc5b910fd137e0fa84de91db0e942dc8c0f11d919065b38ac70c8110a65ba85b908512b4e17d873c959b0ba424d854084bb09745b34acb858a28ca555c10d100230922a0cb6f0c3e15040ed424f850a093c055823a8e7b16ec0f688ec8c83190439e4663914e28643314aa58bca159a53fc7eb09c129de6f3844b1bde0b1a53ac969185129363a784e0821b04346128bb5153a096251aca7b1b3e2ed44bc8d8504b1155635a8554931317dc41686b710d62a92157ca7b055d258e76e8bb6921b3b745f141d99dba0762171ca3505c5241651a8ec68d7b1af417148958d7a3b1a150c2a11bb920d61508dde80170a84005427184e23772416c2711bbd17de138800a87530ea42fb468987521a223f8c3a91bb517ce5a285f28d632d14358410d821a17ca319c89503bd13ce3198b70834713cc0d147cf8fe22dba29cc53916e91e8641a8b6a8eb71cdc437884d1091153e2a78b728d4b0c1c416430d861a2dd232ac01f131108361068b6a8acf0e843e743e992ea1d6a11bcb131209053e234890c828f29541f440ed81da2daa0a0c14d029e051c0a0823688f3159c5ba43af88f22daa1a3c9630d49037606e83ae851f0d1c5ba41b58f42340c7088b450d6209c468b8a6f0fde06d453a8a4d051e1f541628a77075219546c247a18d8a3844429839d1d461e8468b810d0d6209c452687d50c45293653a8a7e8f43214c68b810d0d6229344bc87370c4617f43ef87dd0f421e8c39b846d0d861cb2380c5e50e011cf65b388510e79155635b855494ff0a3c53f82c4954b0b1414745558aaa0a3a54dc73b15232af44698aa294ff377c43546b99bce112c35c4a7b821a1ac253ccb7108e60b041f54a779bbe376c2f8439d9c220e7453c800b14ea29dc35b8ddd1ba2345c0868911149929e61388b450d6124ee6f3844b127529de6f3800b08961ae253ac00b1bbe1ada111c59f044529be68b87ef055d288e18a80fe884f1fcc21343d187a22d9a491ca2b155517462e28b7289a3288c362864888f3214449143af875e134207cc5d108f203e252fc065081524961de892491b302842d281f183e22362528c8e70656293e1358b6c85230a441398a1b82c2078c18a8a1a93b30cc41998a0e92a302f424247b58d421ed23e7c46512a10f064b483c087b70b0c45383da8c73013c02686388f93246c18a809d13b1153e2dc854e8f233bdc5b886a10f9d18866d48dab0c421f245f0466d848e10843c84195832a19b22cccb75076e17942cc438396de0e0c1b9495392a6277e51c8b7491db1694468c347000612c42cd469b91a23ae434d482d88d2172a250c47b04fa277a159c4a10a8a0aca1fbc82d16e1057e59383f682b7057c0a8815b16d61d3c48388348c9b2dac3a1895e88c728ec47643d18c9a193a13ac5ab04ea118c1e8495f96d61b144af4a4784e6141a4f5c17712b727ac4ad4a2596e628943fd4a3f93ce1fc23b8c0d709c1195e5318a611536195a08fc491023d105e19f81e30ee2105a467c3a5119d28f62588aa294673ae45b782e30da62f6c35e44df8b76137a0d6c1ad036d28b60b08820905b11cc4164a298252286e02380fe914b12a45b9482f96e22294589882f095528565b6804d0a5211a418885fa93a71074075802916e1273e00e8b5892f3365c30c89808aab1e64162453992ba25e45b885a5068f15545f983468a6714cc29c8b7e8fcf1f9c58b4989803200845284633867e18cc0f146138b7a0e94309485f9312078a2bbc4bd0b8e15dc1d9484f909e217c5c049c981e20892280c8e7156214042ab49c7807e078a439c88d0cb118f65b3863d10e5009e0138f1e8da325d451c8b3c85c71b4475c8ec484af126c05b82e304ad173e5a285ce8097012c5b649bd8bb617845bf420d8d8a08324d4cafd17e9252e4ae894a9313032c07584169303367c6124957897a2a8c2588b72861b179418649518aea1d02402cb710882287c40249478b8a2dca3b8c2e116e508e63b8823881e3028c078494388e6249a43dc28510f524fe5b8895d0881004e5b98547002522be4698a2b16de2db4104830503b52256457889516a524ee6f98e08926f15345e8493391a60752447cab5111d1e4e5898792925f2dbc1a5836b0a922352493cb13174916061d08580921f2dc41d285a5121d247624687229233374422585b48def1a6437b490d88e62dc423a89691415242e3f58630920b14f45c983ec8eb702bc3ad412392d2048a1c5cab7071523f65a6861287d32adc1f448fb96262d2247ccab5179d23b650b8a0a91ab239c1848c22919f16e449b48c782c6240c61f8a748d770e841db83bb0d762dc2447c3871562223c5b648bf973e23b453c8ab10a691efe5b6850d0a5207dc3df81e2916f) (ReplayFast.packedGroup 6 0x259c3c44aad9832154a4a0cb7309622dbc57282570a7617063b1883a83cf17044a041e19b5236ac0f081e68c572dd45838b250c5508e6541823892472ab4491497b82da2f7a491cad11245218e5ba897b14ba0eca38cca170e311d1e5b388630e8d270631085be884f1b143fa8426855f0abc53747478e8e27025f6cb7514aa25a4398407f864601fc30f4a259e16108c3c1407f80fe28925f5ca5512652f4e39084348c5f2dd45e9862e97cf108c3124be396ea29543174ba59f062e92084c0b70b8a04225ebcad914692f4e61f86288c0f2dc45898606974b1f147b98ba497a30ba401f4bcf8fe237ba2d8cae10f850e9e2e283230c3e05cc51242ab874e0aaa0acc98f02b21fb2221ca59088516762ce85b1051d08365b588710419015602a8b6691af1d6446b8aa2979312f452a842916e51fb635087ec978b108c1cb4b4193b6087259bcd850fe2374459b47578fe61d5c3374aaf8d6237441388d830be61e646ec8b67155e0b1c3e08135075101060208b6e95fb3c4c5a08bf8955f37446168bb888bf07bc22f40e381c60daa4fac9f51bcd0e361c686e292c328e44b08b3c8d271d3c5578ad10d8d092e6e887ad15122bf412541fb8d2607ea5dfc2190d092ee6163844a976f1c1c57d495f8e6e257a22ecf9b08b92cde5668b3710020ea25dacab70e762a9a5d6cf830de129be3588a6e93272db40268992975320d44354ba59f363ddc7c3845d8dde117233fc0771eee3e1c7ce8211054e1ab42d38f970d5619fc158494596e2027421083f2832f251444e8196973f29545e8434d8a020d325cccd170fde0ea25c8c2c30e2e2c545244b8b92ce23ba5c4c9bf16a5201e40385f28b6f3e8c2db4b8784a2093215dc2bb03c50b6e52b82da970b3dcc3ce4b7d897a2f42581c63716050aa606a82a8900f201c4c04b7995720a9a1d8cbff076228aa240cf1309022fe2157c10d100e0aba489cf7716f10bbe79382ee8d571aac7cc46ef92261bba5bcc9131f152dde78c8f2c8dbb3c5c36e46b79e2e3cb22fbc5f70d6d1ad635a86b68dd73f3c37542119f9e0842356cfcf0d592da67e886ea95ef3f441084ab99fa21ab20d8ca050362281a439c87316e51f2600887c894fb171c5c84a5194fa2dd24d8c61f14a11e2e40d8b708c831e2c5b8455f82a2190229cc9750a71149e2af8b7484532bdc5b941eb83d608a21d4c7f1075109d62938274902320445b747f18be61fc242ac855157226c2157c2af18492d8e20386d887c70f8c5d14b4b91a62c0a58bc0d712012b8e58b80fe88c307b456c40c996da118406443bb87762dc235cc9b916dd002e00586b890e7078c17088728fa73a8c3e144af9a062bca244c489095d036e14480da89f7238c27d424d849a0bda3e0c7c10fa62b8a5a2c8e3168d261e24f848d01c1121e52b84868cc72ad43314719930e180c5c043bb876e0eec38c424b9bfa092c6fd448182d605bc2404b418032006c0804b2996ea1f8402d46638cc62db2571cae3044d21b642a8ab3031d212e5948dee9037286449f4007909621b440d8006880712f452a84029677086434e4b37985a2b32598c69b1dfd2be66cf8af8965b1f845ba4ae19bce2b82594c7f1100e2ff253bcbfd14ed0476097811c964f1a8c4864b1781ae19ba581cab50a9a2a8a268c8d309a12046260881086433aac1904ae197fa2b82527cbfd18590d165b38717068928be18f8a4e8643241419046f7945e1bda1accb6f05d2126c1ac455f83da2ca21e5cb730b721c9432c41698b8e05a42af412580320492029c3cb16d900e601c80530815074e2a4853b03a52bee4b48b048ef7379c225877a92c721ac3cc89111ba120460f2881112c514962258524931b18645fe86191c2226344888de715c337bc566c44b166926366e88afa8f231e444c640638156018a08dc49102351c4e5b38ac70e26096c5d481fa801b0034007801110762dca07ec12701f92aae3008f0b1e251e2e050878a95070dbc438823a946b0cfc1d08418912b008400f801904f62144034483b96de14ec56644438eae2a8a0e9c74f1541021e47384750886281a02fc1d300be021a3ecceab11291bde42986f68f4f01b43d347b58fde340c68b8e1116ce18646c185af0b7e24446f34415881e2f9c20a46e186de21c4031cae100c503e605186e101f10a4e5b388510525173675685cc8f231ed43c8473396e6196c5f884d887470e9c1d145ad8b5a167c468435586aa2db205ec0bd0fb11cc63998b7483372d9c0cd85290e61180e7c88a831f2513262dc8602890313245b6860516dd04060808b6e82e32dcc51a8b71162629540b8883b01ae1fac3fa87f303de171451588b10d8a241c5518bd1113a0e1c5b380b715b209cc4028b2d16de0c5424d848094df17cc4bc8d84946b2dbc0b88b7311b70ba42e2849b166d20ce30c8259171909de1238276901f02dc3c744d59b2e28d2190c9631d723b02154c49511e505c63fa87f316e620ec366826916de28ac5508549120e000441980d703de0ba424d85c511e605c42ba83b915aa150c0ed817309aa129446d41718fea1fcc41d86cd04d228ac5e8883b162e1f843fa87f316e61fac0f785c515b2035c41d86cd04d22dbc362849b11e60aa47088dd11a2e29ec138893b058a3ae42258de71a0629bc5558dd91bde2cd426086b50d720b4c51987ef1b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x55e18b88c881db2dac5e788c280a72dac5b681b516de181435c805316e2094c75c86d31ee601340ab8b751a2e13543a78ef71d46365c7088b731f062cf412680ed02ae2dd45b98b6d16de2dc41828b6b00a6025c3a7829b0fba1f7c5158c230eae24dc2a481fd0ec6076a076cd8504b20de442986c5041a07b407684fb0bfa2a745d48c2310de21d43c282c515a2009c6d5897315c207943e18bf900c6192438c8b30849b055c5ba8b730b760f845b8406396e616ec5b5874f16da11cc18385e101aa0aa42ed835500c6078c0b68749111222cc128824d12410de65b6897116e10a6e5b588510e9e1bf44788bbd0d9624dc2a68bff176a1e5c39f425382ae2db45b78b7116d61ae40298f831d4606d47088d1709aa365c41a8b6712c60b1435e891113461f6477b832110a21d3c55b87171d7209743bc87c30f7a18d40248be11ee62dc477b8b6d0c0a2fe45e28b6b05a21bb43c382a715722da45b084590dc61ed436284f482af2dc40ab836312e22db2127cb6b0fc21d3c07488c3028e2e7c3cb8adf17fd055e5b587e116de2dcc59e805b16ce2db45b88b9108e61902047c06501a60a6a029c05316de2cf45b9405396de2dcc5b88b6d079e0c24239868116ea16ec25886990bbe17640298b7116de1a0434c8b6b0e6e21444888717049d014e5b3804d0a522324029837906f6025c329808f0e52055c14783c9095a0f4c129424f96ea17642ef8b73096216ec5b683cf061213fc28d8ab7006e18e4394892109021d24412824f05ed1a665b98b75096216ec15a468196e22dac3f08b730e7a016a2e9c9e114ee2f6c5fc45b796e61714170840f13a610da07cc31501f116c605189968b3b1c5c52445238d5a30142db44df94ba200a240c59d16e911665b88ef717f21a62073c8ab01ce1d3c5b9874905ee078c24088e70a461162240cb7305be074c2ab865901de223a22cc0e711560102141cb7302da237c14180bb036d05be240816f08b1122e174849b155910ae78587830d6e1eb45448f13044e16c21f1cb01068f2dcc3d28af5065305b454f431381461b6c2f142db8e2e2dc45638a19114e191c194425596ce360c41941e7861626d20d1c4df03b5062647188e5168e234c7518eb916e2180477a8d9703ce2ffc5158d0308560d1c6f38255127a1bcc0d183210ba503de52c838a81732adc591871705b6241c42888e514562d1c2cb81890eda02e41898a8280132fdc5fe8ad2800f2b440048b7112ba21b4591868101ee227409788051262122c00343c987920f8a4f2cb710c023bd4799867b131e1a8457e86e29347379c5bb8acc8ba71f0c60840f796e2174c07b8475132d22065b8895d11c623bc44e89a3100908ce2a48b7305d216e41ae872513ca1d8c11988808e3b2ad438e89aa8b073ccc3698811080e1e0c2c14c1197f22cc67998b63072e160a57ecb7112ba163c4ce8826809304a40244583934a2cc222ccf0b1dea2dc43c186b715fa160a024c04906fa1162377c8310aa5126677a83210902101c37744819dea0c843e18ef516e21e0c35b84810931191e3238b6698172d9c0aa825d10a22d1c3c288488bdb29bc6cb85ed0f71271e08289c6979f1b2c36682689003345c26a8d9715e61ee65e7880117dd17ae5b9853b0bd5191e32387b8932b286434789948abb3c2c211855c96ef13546cb8b671b06186412c8bee86e32db45b8896906e211b40614aab872e2aac5bb486785ca023a27dc86709f5301e1278824977f02dc5b7849b177d2f9e48686f104222f9c1534c059ee61e725f3c6ad0b4e3dcc3554bbf910a1c8c253488596de01744424b5592ee2efc0ef4af981da2eaa41acaf910692c7e39288ce925b28744ae8a0a8f13293c566477f96ea109c5c746998d422f145f3467b93c6301217cc79d13c61f144d28b1e849716f405b894e80ef3ae47858ea30896379c59a867b1e16263c03b824b16a9079e49686c516e21e2434c8a1d16460be43bf81e6980b14845bc4b318dda278c5b0878716d22b4e55c82a694ef173459845b18b622fe23f8c7f116120762435c19f15a51ac64f08eb88a6f1d8c17f42cd96de14dc1bd8372855f156c26142558d620abc416886b1bce0b345e78a7704aa0b1a601cb6f0d421b8c1338d970b7d2c7e7cb87478de216dc601463588461fc227dcb1f0c6913d65b58b670e8e13ec3a18a5709e913ee5b58b670e8e13ec5cd484b855e212a601c3ff0b660a9a600c54d17092ff67cb85a697a7293c5dc4b8592ee2f4a377c9a513c61bba5bcc7c50de21e1c1538ab9170a16da377cb610dde2fdc5b48b788f93007c00787c8900f1ac44038a6e95f3135453d8af884233e741084af79f3a2bda2dbcf9d0b6d169e7ce85a697ef3e6c57b4b699f3616da486cf791f0d2416756890487ff3e8c1ff47879f462da2375cfa30dd516ce7d185b28dbb1e1c36e41d983b21b72203c4070db91b663c386d88fe3076436c45f18fe217c234dc69b12192fd634d8f008d471a8c7804b7d84f619ba152c2a516dd0e9e1d38b728eaf12c45be455f8eae2daa0aac1550abd289e5838b251609002656b800892bf257c5b54635944e2acc31a4bf397ee28d25f8c0db1b2d1f9e52c87210fcd2f7e2d281ed17461cf45be499796e22c8c4cb457982ee1e9a187cb6710b215e4187819c83f707ec5b84bd397a6077a3c4cb711646) (q (ReplayFast.packedGroup 6 0x1f84316812f16e5018e146850e80b728940b7405382b21572004cb63072e26944f186ed16c21e1c5b48ab9054d001e5b9805b16ea16ec0298b6f16d61ae40048b3d12ba18046cb8d17106a13543f7874f16da18147c180631dea06d47518e111ee621b475c86d300e2013405c88e7060e235457c818515a22b5c681857d05362bcc4ec8d850c06112c2f882c512e607945988bf90f86039459a8dab0f1a1ee413987850f02379c27087711622001c48340b996da2dac029800916e6016c5ba85bb00e201340da8b6f0c0a1d3c75c86d31ee62cf44ae8f8300c63a8c0c480b903de1f543ee87df183a061451584690d4a176c2f088b306a217ec0a9801f02da2e1c11e40b9831212f45b68b6b00a600245b9805b16ea16ec3a78b6f167a3e0c03180b916da2dbc30280631dea2dac00486b90e9e3ae47518e110fde345c3748d031b2e20d414d8d850be20b144b981e5036a1b4c0298b73167a180436c8f7300b62dd42dd8f830036007c30b816d056203943e18bf9072e2cc416886a5092a1bb42bf8787054e2ae45b48b610c4a1a8437180b70f5208d42df84e10c5a0cf46f389f30e961ff442140b981720074010804112de179c407418996d6014c0048b7300b62dd42dd807116da06d45b786050e9e3ae43698f73167a25747c180631d4606240f787d50fba1f7c60e87491456308c2a481850552054c010804083132dac35c805300122dcc02d8b750b7601c45b681b516de18143a78eb90da62c8c7b98b3d12ba1fbc68b8f8300c60a6c6c28197156214bc0c48b6d16de18140318ef516d6002435c874f1d723a8c70887ef1a2e1ba46818d97106a0a6c6c285f1058a25cc0f281b50da63dcc5b9805b16ea16ec0298b3d0c023e0c00d801f0c2e05b415880e50f4a1f0c5fc8b3108d21a9406a85e100a2145c31186cb0d9a280c4d541898172007401080410a9225bc0228c2314b2295c16188e503be062434789f10955065e5b586b900120a6c6c2874f0dd2340c5b6805316e6016c5ba85bb00e201340da8b6f0c0a3ae43698f73167a25743f78d171f06018c77a819716da18147518e110fde2dac35c8d97106a36142f882c512e6079402681b50da62dcc5ba85bb00a62cf43008f830036007c30b816d056203943d287c3014a13a405d8bf9036e2cc413e826f08d21a942f08828832f02e401085fb040a11a42a48045184603bc0c487a514b21c3c40c41859dea2dac35c874f1d72384468b84d51b2e1f545d482c512e6079430086d90fba1f7c5158c2315ae2b446f3886d164625743f78af91a0617b44d487c317f20e5c59889e50c42180c2df89d91b0a21bc49b86cd0755054e18a8b6b08d203542eb8901153a08344f985b1120d02e65b686051dea2dac35c874f1d723a8c70887ef1a2e1ba46818d97106a0a6c6c285f1058a25cc0f281b50da6180436c8b231ee602e40a9818501ae1b546f385ed13521f0c5fc8397166227044f2418596da2dac3a7890106de1384316827b06c9054e5b6849b0aa502e618a8b6b08d203542eb8c1306de2402038cb6b16ce0a6c0f787dd0fbe02e4127405b80a6018c5b7800916e62dac59e895d0e9e1f842be8b1916da0a6c02d886d14aa1f8c3458a27165617540a983310586199c02280a30a160ba40f385430e4a00b65b9876300590126177879d0e8e3e5c3558f911f261a9c2768f330d4a17840d1400996de2dcc59e8b6b00a625745b68b6f00922dd41268af916e616ec25880090ca601343a7853b061220c405b849b05d217ac407876313ce1c6c442855315aa2e0c03883150a16132c19c887d041a17bc08886d517d208ea024cb6b0e9e1f842be805312ba2dcc25b8b190b8a2db45b78a550fc6016c4368a27165609343fd89c302ee165c588892314562762004c0631dea3a8c5b58b6d036a384435c8d1709aa365c41a8b6712c60b1435e80530c022dbc48889a306422d8c302895d032e2dd4126825117f20e5c79989e30a422be46818b730962379c42886191b061fbc3a78f831ee6222c55b825d16c2061460187bd0de2263c024879d17c200220cbc05316e62dbc5b58b6701d20dbc4618b170d9625740768a131632171442889110a762db4184859d032e0b0c34a89cb03da068423e884684a31f0c75c424d8bca1a920d1c0d51f223e4c27783150fb609f4137857282df1f0c785816e80c72dac126806316ea025c3a78b6f16da2dcc0d187dd0fbe28ac611854903ce2db45b5824d03461f7c3ee8a2b00c62dcc0f7874f184615243ea8b750b76025c5b780b709360ba44428543107a1c943a4424f96d61d3c6118b67156e24dc12e86cd0f0a0eaa0d1c05316de2dac5b9806316ea16ec5b681a314ce0f7440741a396d61d3c5b68b75060a025c316812f96d621c41b780b7011e068a031c05312d22dac23c8b6b0fc209340298b1916e617145b78b3d0e9e15f44b4836316da11cc182824f16ce013452a886d0fc60bc43458a2716560dd42ea83310666018c13d8a67013a0f9c4478aa311ce07b45cb837f05ee19943a4812f0976247a031cb6b049a1d3c5b7824f16ce2db452a805316e62cf4178868b0fc215f44368969144e0ccc58c87e316560cc402680970c5a2ce43658063011e22ba031c36f16da283c352858700c509365b9824d0e7a2dd2126cb6b0fc22dcc029873d17d9083606b86c510f9) (ReplayFast.packedGroup 6 0x2f4a030cb6704e62ac41c38534808f11cc5b581290d9e21745de40298be62fbc01485ce807b1f6c4558614805729345b540298d72365a009cb6f16e600ac2a4853b0026234c404401395de2dcc015806b11ce2db45b9802b0a762cbc2a3849b0a92004c578803d08e62dc4014833906b601b45b5815b008d00f60388013165e2db45778b73005614ec5b3804d093609cc0308ae715e2171c01e80a116e200a4161881f13de2682035c1d316d5011e4388046807b07b44738b6d0a76015c03582c316ce14c44b789db0eaa252410e8225007a15bc053885e80d700a43e6405796da2d9c1a882f702c2226c0d68224808f238c4658a2a806706dc0c8843a8057126c2e38b73165e0ba4038801300fe00ac5b38aef15e201e402b8b7305d2162420680b316e612ec02388e704e61c94019832b06362dac5b688cd01e203d4049808680af134c585807d16ce011c473827301e201ac08a84570d9203cc02b803b06d50456023827300d604a407f407d96da0cac03e812c80f301fc0098b6700c22dcc59782e915ce2bbc2e3807909761624206811516da02cc195407983c6239c038827316e60ba432c84d310e613b42c683bf0ade04745b68309065601f403c88e90aad04b628085fe80d7021c45d8b6a80572d9c1398b7302320584035856d0b1612143928035014e00ac0e0411d94ca03c4619411580c2078c5b98b2f05d22b9c57885c70b121f4420b80a5885a163a03fc49b16e60ba401f806116e60ba42a18ad516161c941e589e70e8901ae0f98095023215b4449401396e60ba45778b6b1616126c052807f002601ac4d8836880ff171c577806116d630840528115000621c43b086cb16162dcc08e812d00fe0c8c58f8370825b171c0308b6b184202944aa873710e22bbc08a811d16da27ac5b982e90ec21b2c42b849b15ce2af429f875f15821f9208ecb7305d2126c585830901f5045624d8b0b16e60ba454d8b6d01f6239c5cd40fb96e6150c39185530e4a0462052cb6b15de2dcc61085490a8e1d4447188e50e6e255443883ef1255019e052895080c32dcc59782e90b8e01c403080fb04f62f32030cb6704e6019c2c6806080cf0ba424d806681f701c45b98b2f05d2171c07d858d00c103ee24d806680c315bc4c1806109361052076c17b02fa07ea038cb6b00aa01c45b78257000e234c3a78b7311b62b9409783ab0d9a1c7205cc5bb074a0cfc407407180e225745b5800700aa286442a88d30e9e1a4c0ea818118462ad44538b23090e29645b98b6f0a922b5c48381150b762c3c34e86d50756302c06a8a3b01720dbc43781670f3e04745c0876f06a627ec304821501460c4c43e826f17d204b4201874908aa26f418a82df0705039e5b588d301da09aa038cb7116d6015400388d30e9e07540c08c23090e2dcc52c8b6f0a92241c46d80710755015602a894080a3014459e40558b7a039c5b8800712ba229c1a989cd00aa2dcc2588b6f0ca6203c29d853681cf2dbc5b980b70b7a025c24d895b074e14ec174816d107a00fa05ccc39114e2c8c0734055800e2dac5b382930e6e05bc05b85bd16d62d9c39b80b910a218b43ef87dd0fc207bc00383a5051e138c02a815516de013c0ef849b16e6256c00082e9101e05b40b9883d079a0f6407d416f96e2257416d413793c204da08ec00716d61b145e086c30c7e01b408e86f682a7204475c4137964e2f6c34d4115943225744538b230c92186c23680e78b2e266c4ca40e59b2e095205cc94116e62dbc29d84b100e1023e36586cd120e153444c88bc80e32dcc2dd836f000e279c24d80b7011e22b4174876305fe01743d4883d16e22574591858e800f2dac038800716ea28e423c407196e616ec5b586b91b2e039468b883509aa1fbc00389531e663e0c5b68b6f0c0a1d3c0da8ea31c2205bc75c86d3030a2be46818af3022a3c2c572825711b602e424d812f1dea23cc1d586cb026e36142f882c512e6079420381a31bce10ac40089a90f862fe478981bd16d62db43a78b6f01ca05bc08a8b7304ae2b9409783ab0d96068c366854d026e02e424d88f3016e236c0038953030a2be40a9804d0b7616242c68071031209ec5b58b6f09362dcc1748b23000e254c5b6874901ce0c640cb81e2837b19ec4c7846116a1068e24d8b7305d22b943b985490466079c2a141979832292a0c4c6970b6d04560038115074a3bd208ac115030a2c8c0b78b6d02a601345b98b6b01ca2dbc3a78007074a0efc1de80b9025e0eac36586cd026e36140c487d50b4222044ea418996da2dbc3028b6b036a1ae475c86d30c023a8c708800712a62be468187ef1b2e345c41a85f1058a25cc0f286d91f062c8c6f3880113521f0c5fc8aab13ca16fc3108f73166104de5b586cd0d961d3c14d8b45126d04560c28b6b01ca001c4a9886d16462db45b7816f02a62dcc2dd874f0fc216142c4856f0b1a295408a8405144e15f4250868b16562764198833306ea23944718a0b041e1b2c0de817704c608f409b8b7309ae153c142860a830b001c1d28b7082df054c5b9800716de14ec25886530a6d056614682b282a72d9c5b5815916de001c5b984b10a76054a0acc29b0fba1f7c515824e82a70efc1de85c081cb0edc00340b98b76246c0fa8b6b01ae246c5d083aa80a3126c1de8b730d06256c028817305fe246c52f407196d6))) (q (ReplayFast.packedGroup 6 0x965008265004a01540508527015209940d78a0313e6012c5b386371026169412e40a9825a1cbc38386cd16d5015613281af04f9009601280c1018a031c13281af046a171c0258b67092202dc14b84190b322dcc24b80550bba052c1b8833f015205fa02ac2350b8e009406382970b3209940d78a011406012c5b38567018500960d78a0313e6012c5b382c304c2095c5b682350b8e28045b5829704de01544288b7512aa03a4149821706de0744437811b034a02dc248844508a2043c25381f903fe14ac01285ee834b159c5b883531592072c0d28695050109be161826e852f06bc1328a0116d61b3413e872f0e0e149a13eca011406012c5b380c3114909d6123883f019e10cc2c7410f8196043a137c1af13e6012c5b3826516da2b1c21c825d16e2149c0d78b6d01e208d400985c716e211941d0839b07e210740b2852b0019097612e881284cb1b2c5b5425d8bca1c241db839e835f06bc5b942578d8a2daa0d7c2350e022dd400984690b8e280406b8b6b0d961b34362825504ae2dc406e8265057a0b0425287070e621cbc12e87c90a5606ba132c25716e21c045ba8b6b0d9a1b2c50087071286189a0d7c1af03b5097612a81650a56003212bc70116d61b343658a0116ad095609488e084a31a84179424f96262eda03cc3b70bca2db41ef87650a7a12f45638078849b2dbc5b9868312b603e42dc82e913b908de39e80c2846b08d42548b72846b28045b586cb0d9a093411b8251049e0edc00785e5140208d45b884650c3909462f28a01078608d45b884650e81093e5008b6b0d961b341268269160a14f41db8c0f16e616e4468423794022dac36586cd049a0c9c227832508aa144c38a8b73046e08d44678b70846f2804237823716e109364eb8b748097012c5b5422f84e605841c9872f150d05362528273145a01a20a5c14d029621ea07ccb6f0a762f42025c2550772095c0258b73033e20ea075c5c512f502fe0f787eb15b1012e13980d516ea0944025822f12d203ac3f580bf014602841ed84ab0dfe11d43818a1d16da2854026803d16e6171456c40eb876a005c00883b9016e124406a8b750c4e18a45b984bd0b8e004c44182e70e562f9456c89a7058603ac1eb866b01f21102117c04b076a0ee413980b7092203545ba8b7108ca0284514824d16e20044000897512fe2804117874d094a093c4a38a83075509361268393067e20fc15d83f2849b02dc2488b750ba218a45b9801305ce2f5a05fc969000209cc12887f30fea0e4c1cc89070e9a02fc13980b7092203542328a29067e20fc0f18abb05b215dc51840bf84ba25a4139849101aa09344b483b5142a0b6450c846d0c76181c51b80bf133a2d6a126c1e3107e0f6c219824c84bb0aa45b7404b876a09cc05b849101aa2dd41288bc304ba07bc1da801700220ee41398b7512d22f5431484bd16e6171c44182e70e5610644d382c307ae1b9459f8b43009509765b8846504ea02840678a290ba209744ba8bd916e509760f780b709222dd4313862916e612f400982e717e628c40b68119083e106c0a0853284af09545ba853d01aa2c545c98b1316e209cc23283a1150e0e6c1028a1a84ab16f403881ed076e0ee413985e504a212445e580b716da2dbc154865304aa0a5c26781db0aa21d940ae84a513910956329832f0efa2dc42f28251056a172c2348b6d08ca11d44ae8b6516261824129cb6d11a61e4c3ba4251863e2dba127c2250a0e057419f858103b603041fa4229845214aa126c58f070a201211dc019003e0084034423796e612a411acb6b0d8a1b2c50189f30bca035c5b9873d046a2d9c0618311179508d6589882f07b6028c0c8844116421dd43c98b6c841f12f451e40bd96ea295405e41979626004c0cb4061956e0182106cb7105f60fda102ca9701d608da0fdcb6d06aa0b041bb834c83eb11cc5f58b6c83bf03ac32041d596fe2b0c1c88488837f2c1c5ba41bd92ea2dd20dacb750c5e1a345868374835b033418a41a387e21ecc4c18876832f1fac3f141958a7a2d220c2c34316ce1474325832d0e1a0c0c47581de80fb293c03e409396da234c049416f8b762b620aac147175e152402040fd809e1b6c07e411596de0bd445a81e2817b2dd400984fc81672dd4009890a811b2dd43f5801312d218ba044c8710fd6004c3a7808900e20612044ca550fd621c40b380a10d721d3c00987eb04ca02344388893017a022405984fd12fa25fc4518b73022a14ec26c85150a26055442b88b1170a126c390816e81130224041821a811b21c43f5801304ca059c050808d00e2224c0f6408d8fd621c43a78013030a02843f5801304ca29543f5887102ce02343a7801309fa06543f589fd02a906560be8aa2830b215c0ad862d04d21ffc318417d95620d5c1c38c4316cd02ce2c5857b0f49029e0538484816309cc0588b7c811b0234059401394aa004c3608b71165e2dcc5b788da80af2ac455a8ab7070e015a0bdcb6d1d4618141ce86d282df06fc29f416784f609cc1b38b6682ab2dac438802a825f1f1437886eb0a460a9a03cc46b08ca01e45b8412d96e211941f5411d87420eea08ac4f909ee0d82079cb7b0382021432d40b3814e086a049cb71143201e203fcb7305c22a0432c407d858e112a03ccb6d114e0652035cdd114f609c426a87991b2e2d9c6c1861904b2) (q (ReplayFast.packedGroup 6 0x3a8c2258b350f862fe46e8877b00ee1b8c3008c528093004c1ca8afa8083000c0238b7114aa2c4c6188b6d08d2287c4b48b6b008205c43fa87f31456281a020cb73008e2dc452a8b1318622db42348a1f12d201040248a0b010e127c001804716e225a45b581971626142452a8b0503da30c45b6816f0c461d3c015868b06de0664092814b097e011455982c3088229cc0d981cc80933a8c0018b6d073a3844038804716e225a45b581971ba2361413f827112760b1435e8b6704e6142422581ed1bce11a47998b951dea3dcc06b86c506ca345c3e58b731f06340c3f7816f0d122cdc0808b5f0fb20c842e68a770fe22aac4d289e316c2017c68b80710006011c5b8896916d6065c7088ef51ee637442b785690b3e112c68187ef1bce1a245af8b6d08f611c47518b6f1d721b8c59e81590d4218040f0804917e2165202fcb6f1d721b8c05586a101d218044c7879d0e8e3e5c355862105620a1c094805f1b2d03a65b9804716e225a4001850900e207b459e849b016e16240c481648083000c0238b7112d22dac0cb8b130a12295458281ed18622db42348a1f156e0d5c3a1814709be15c45b788e711ca12fc37d81c503922dcc020856f0ada15a40af80d70d9603a4483415f96d61d0c5de8a0b09c2216c426849f06de0ccc157404196d6000c3a1815f008e2dc44b48b1314aa2adc5b984bf06ae239447384df032e14240f68c3116da11a45ca8a1f0082062c3658365153206840bb88bb040e08f20c5cbbd1416138444a849f06de156c0a5404196d6000c3a1815f008e2dc45898a55156e2dcc25f835711ce01c40f68c3116da208440a8245110a01020afc2730345011e52a80471626057c0c58b6700e2000c05085a502c61c345b5835711ca238c5ff870b07322ef20afcc31118a000c0c58b67156e011c58980710b4a29546188a4916da0b0c5b583570e862dbc47384bf03da211c5b981a302be1954020418b96d601c40238a55162625a4627816318622db4026847303da09cc0af85a5014207c44b8818b003a2d620c5cb6d08e6195405080690a0605fc06a82bf1756239c4238b6e82bf01c405085a5112607b2023c003035a01c42d280a1008e07c41398b6b074a064408d815f009a0e040c5817e835b2fac5b641a5814208ba023cb6b00e2000c2d283a50142064408d83f116ce0d5c46988e511c607b45b68399008e068c44987d68347000c5b3835711ca238c1cc814714aa02c40b389070f2e1cfa0c8c00303e9062e5b58071000602842d281ed148e224c5b3827b01620d5c23b8c3682ff246c511416591e6078c034883706de059a0a5c041025b006400e855282471aac3a3411b83be0fc2089c8930345000e0018b72821f285c42740fd893e184a060c1ed029a05940288b66815707b41be8377029901e61e2865c8073360c0868dd11b2e09645278b67169e10f407289f51a05000e00184b103da00e44678b7080a32dac44a898a807303f401c896916d62dbc03c8b6700a22db44a085bb00e207b441f89cd0182035c05586e1048e026c36686cb04d2234c454823702ce0f1c5768399112e206a07ec03916d62dbc0288b6d0b7612c406086cd0d96035c1348a75093e23cc1f188fa818325a42b240518b762dbc001827902b201445b580c10d9a1b2c07e88ff16d6030436686cb0d8a035c5b785bb03da01e45b384b1000603a207ecb6b01822dbc29d84b1120e0004174849b16161d8c2a040e98fe6056455b87070e1a0a64127857102ee098c27684e509d608f412184a515860952060c03916d62dbc03c8b670e6e031c2dd81ed061203040748125048e262c11e827b02e62b143a9811102260802074c1ed16d62dbc03c8b670e6e031c0b783090a76221402040c796d61fac062c87109c1030e24f830903da05bc37740c196d61cdc42c89ed0246262c24f8831025501e601c827316d625a45b785bb096201e41848711064626145b6849f13d221ac06b88a711e6195c1fe88fb098e03f41f14079833e2dbc32982ff00722dbc329886b000616ec0ac819f16d625a40f6853b0962166c32e8b130b5a2cf42d181db10ce065c492816f058601e423a893f03222b5419c825280f3065c03c8a190aca03c44698ab5181206e203ccb6d101a07dc294804d03c6301c1a8403983da2dac5b7831f0a7616ec2588003009600945b384110e862dc44b483b701822cf406a84950b96197401c868702da05cc4e68079107e01940f1834703b603bc62340c196de0aa201cc53b007224d42524079835a102a01ccb6b111229fc11e402580f22dac01280c103161b345ba870707321fcc3f580550d8a07bc5008a0313e602dc06184650742028401c80c516ea1c1c589889d1712218a062c0c50a7a2a5c102839b08020592062c3a108ca12445ba88630b8e26fc5b98673017e0b0c4a28bf281872dd45b888dd1626269c43140c1816e12445b586c50d9a00940c58a01140627cc06b807916ea0e6438380c108d209540618b6f11b62dca061cb7111ba2c4c44e83b30ce6171c1768b73183202fc36b40c194022dac3668025031601e40258b6716ea0e642488a0316da030c39a83a105da1d745b940798aea1244012818b1402280c06b804b16ce17941db8701154a116c1b8807881530e645ba405580e22cb2012c257004a015401cc0d708ca04a440b84910071) (ReplayFast.packedGroup 6 0xc598427980061262137c0030b0509a65cf8b7484cb000c33d426380062bda130c00317bd0976001878684af2fac5ba4253884e2dd2127c60716e909262af8b74848b25845ba424386ae2dd211bc00314a108d6001852682e305c45ba4223800610a210bc003051d03c60788b748427231c5ba4207924e2dd20ffc94316e907e6001830c83ef1b445ba41f191222dd20f0c8fb16e9077e1f48b74829f053c5ba41d18d222dd20e7c0030951072e1af8b74838b0e4c5ba408181022dd20e0cba716e906e60018ba2835f19dc5ba41ad80061bd20d4c0030e71060e0018182834f2e4c5ba41a38f622dd20cccaff16e9065e55f8b7483272b7c5ba4191946e2dd20c5c0030b2106264588b7482eb23045ba41698c8a2dd20b2c46716e9057e39a8b7482b321045ba415580060cd20a6c0030b2505265928b74828f29845ba414592fa2dd209fca5d16e904964bf8b7482471fd45ba411792d22dd2085ca5516e903a65868b748197298c5ba40ab8fe62dd2049c003066d018e469893303022f2437a8b710a7a229c40d406195b20c5405b84a503c626bc4a7404995b202dc096812b059a12942538249013604cc031404791ca238c247404196e23bd43f88aab0d660be201ac3b71679000e001827303462daa001c0930082000c52a804716e225a45898061006a1c340b18ef51ee601c405588e7009228ac0f6881516d61fd43658743028e1bec3b08509177a340c1b787691b061e8c5b98f830ab6055479980e88157000c52a804716e225a45898061006a2adc2ab4093800629540238b7112d22c4c030803511a609ac5b5406196da2ad4049403580062d9c139804102c6295401a854900c2239c0018a550082058c5b38273006a045c52a804102c62d9c0388273006a15245b7804716e225a402282c3162602ac58280cb002607b440a804d0eaa1afc0db810b16e615140b78915143e11c423d82b6822f23a45b5874f097d01865548aa10eaa23a201acb73006a239c0388b6704e601040b1804716e225a45898a5501562c1400981ed102a171c44281a0806b011c5b8896900062c4c52a80ab160a032c0388b6704e601040b1801303da20542e3804d1ee6045c3aa8aa31562018453481b71b2e3e4c5b78b731f06181409180030eaa01040b18a5515462dcc5b78a6d156201c413981ed102a171c0238b71162625a4011837705be00d4026807104e601040b1804716e22c4c4b484bb0ada0874626881f0656245a01ac43701de223c2f48a1f08d210fc01a8441141e26641ae4123824611a418386110341048e77a8eb91d46112c6e88d8504fe09c449d8de7044e26043bb82c712e607945b7817b16e23ccc2e78b8d169e1f0c3f88bf9134a2aac37689e316c22da42d982a707fe3e5c3ce8e1100bd045e0018a5516ce09cc020816311d2155a065c00317d502ae0018beb0082064c0f7800316ce0134038827302c6011c5b88b1314aa20545b587f5145602ac0308aa315521d5414585f90a92070444e82ed16e6073c45f817512121cca055c12316de000c5b581710082064c3fa8a2b15fe2d9c026807104e6058c0238a550e9e155c6118ab111d229a4536888f16e615240db85bb01560bb406582e516a60a740fe82cf05aa0b2c0d481a702e612ec26d8117017613c409f81450292088a055c00316d61d3c02081930fea28ac5b985bb184615245b3827302c629542ab88e915622dbc0b88aff03de01340238b71015615d4213803501a21c9a01acb73065600d435740ab96e616ec5b3804d00e209cc0208163036e2054055412396de000c5b581710082064c3fa8a2b15fe01c45b3827302c607bc40a804d008e2dc452a85bd130e1d3c2ab8c2315622dcc2a481b711ea0d740f380ab86a22454521856d050502560b888c08083011c5b889690082065c5b540418082000c0238b7114aa2c4c6188b6d12d23bd47b9807103da2dac0918b6b0082000c0238b7114aa2c4c6188b6d12d209cc02680ab11ce15d45d5874f18462dbc5b985490bde02540f3412396ce360c55b8a4906ae1d0c26f857105862dbc47388e5097e296c7c188470732171c37d8b731a06068c091828902d205d401082df14f9048e0748f3301aa2b140d040e996da2dbc3028eb91d4638446e8827f04e224ec162897303ca112c6f385f30eee2cd43e18bf91556278c5b0817b0fe20b446cb86190b9e017c68b879d0fde0a1c09140ab96d603a4558804716e229542b8814d024a01045898c3114e20b0c5cb8b6d00e22dbc055856f0ad2172a0a6c07103da000c52a801b003e008c0a685610ada1d3c25f808716dd0496020804716e229545898c3101d22ac453882c3172e07b45b68b6f16e616ec09240e9808e2dc45898a5518622db40268041069e0b0c52483510bf601c40f68b6f06fa02ac252856102b203540744159824a09cc0b081b7010a08f2092c2f7013601341398b6b0e9e17bc0928427187903a65b7804716e22c4c0018a5518622db40268041069e0b0c5398a7114920d442fd807116d607b44b4837d015612942b0856f0ada15a40748b6b16e22c4c47288e3151a0e640ac8a1d0d8a12ac36f866e82b301341398b6b115603d417b881f042627bc0db84e1010a2222074c87906fa01341398bab11560bdc580817d010a1e92043cb7316021e94194865880bf2db45b786051d72)))) (q (q (ReplayFast.packedGroup 6 0x84011801d008e2dcc0138b6f0e86090c55b8a2f1522239447189f913fe12fc5b6848f029e1f3c224820480ab011c13d80b104e609240918b671456090a023c02700962d9c3a180c700aa2dc4050804680ab009c02a8b6d08d2012c5b3874316de2dcc29d811713a22e3c2e381ef0552247406a806080ab009c0258b6716e62dbc469810b00aa045c50c819103c206bc4e8805b147606cc46d824e80b707240858b670e8623e456b88d3159e2ba40e6886f0cf1015601380f1008f2dc42328b6f16e614ec18f848d0b8a25641d080f9008e01fc0c381e2808f2f74288879480572a8c60d8aa8804f2dcc0138b6f0efe2dc446d80270efe2dc40e8802b16ce2adc085845f10b21d0c0de84630c56011c055812302ea28ac3db8a070dce152a023cb67051e0284085874301621d6c15781b5043a1eec2ac402780de02ac0918027037a05d45208a2b037a06c40158b670e8626ec085862b1056248c57480e9066621bc33c40279e1601bc0558123145601dc75c804700562d9c14780550c32360c13f89791ba209c43cc8d970b9e01f426085f705a628cc0138f3316de2dcc7c18f7300b62dbc5b9819711b62dc202dcb6d1d46181418487c3164e076402d89a513c62d845d6809516de236c5b9409596e23bd44c38bf901f23c4c33f869f0dc638443bd406f96de026404e8b8f00562d9c0de82af01422dbc0138b730a761d6c0588743012a0524085868d01d201bc4698bbb0c3501be5b681ab08e62dbc013830900562d9c14780a1037a081c4dd8885137e29e4161870502d201ba04ecb8f16e102665c78b7111b62dca04ac1bd0c5d01de0158b670e86031a023c02b16ce015430c828f1a2e112c3f78038804f00ac5b3804716e202843a1810b04d22adc1c581f511ca238c0548027039610d438687810f2e192c32787710129009e0158b6700aa1d0c13488e511c602a43ad828f16de07c45b686051f062dcc085838b15ae3ae40bd8ea3008e2dc43458ef71ba2360c13f827112f21e6430c8d971e6602f42478de7037e03a4225877717020b1c4b981e51a2e1fbc46d8039004e118c3e18b631a062fe448c8bc50dc6278c3f68076812b013c49c40778a420a72023c02b16ce1d0c08b810b04d2283402340739a2e1fbc21e406f8152042c050848f055e07fc25282bd081101565b789b8805700ac4dc8b6e805701bc04c802b00aa001c0378b6f021608bc5b6804d08e607ec3a7868b16e601cc47288e30152123c317872f038e02545538ad7014211cc139804d12e2236c18a8463109e2b8a039c02b0e9e0154037810b0d162db40d88a071846155c56b809d16de01545b6802b00de11cc0858557111e28145b98007045e01340fd874f00e60bdc0f1807705d22dba04ec62f0c4e071c321886f10921dc4087849c813306f45b788db16e502560038a8702ba02845b6847304e6013444782bd02fd01de24f8b6f00ba24ba037c02b00aa01bc7088b6f16da181477a8ea31d72001c2258d971ba20a841a4893b1bce2dc412988070eee0b1c4b981e50156048c5158f83022e02540bd8f33166a1f0c5fc87f11556278c290812f13a2090c4dd8d850f9601da037cb8f16e10156015874f03e100ae02a809911a6065c5b8802b00aa2dbc0ef85c516e500ae466861b0362281c23a8a2104e6127c469874f021623e45678b7315ae067c085809d0042007c00c874f16de17bc03788db009e034448d862b0c3e00041008b8100da21bc11680a90055026602a8021003e00645b78b6d0612026408b89df16e213cc2d485ab03be19b42e1813d1325026602a809916da015404d804d04e62e3c055812304a628ac0cc85ee81332dc4003809f16de2db41848021003e0134139847311920af403982af04ee07a40bf4073848e027c0e083d3107d015602a8b71032e2db404c81bd16de26145b98073171e07bc055812302ea28ac24f8199101a04ac2e389d080e706f4009834917c5015604c81bd16de070c02a809916e606f446988f716522dbc329861b093e0abc0cf8a8702c201ca0e1cb6d000e14a4239804d095a042c0d24055813206f45b780550156048c0ba8a2b093e192423a81ef16e6067c13986530a1a01cc5b6867d059d01ce05084d100e6078c16f80b7074617d204cc099032e2dcc5b78b7111b502665b780990a762dca04cc27316da14a40268b6f013205845b981c281332dbc04c82e916e502665b78b6d061202620e1c2e90b8a05b40c3865b0a2a02ec0e1409985ee1332048c1f30122034404c85a502360a42108c90d04223dcc35585a6830b2dc431e8184845f02841178b748227044c1f642638046273a106c011002e0832108c28304c6084203bc00700ed017e003805e859f001c3df406782321ccc2b180668597122c5b7424b9766092a15fc3fb1801079e0f38b7285771cdc5c242b7920e2d52096c01b025903b60b580ec840b069c1028b74856b00843e442b38b761722157c5a5150a2dd20fac1f516e90a9e55988b6853b04bc0018b788537212c2f64299868a001a14bc4e3000d04de09b8b6e8527174c5b7428f875e2dd203ecdd100f90a263cc855515950976376825d16d20a0e15386ad00062ae204ac09516e906960d28b74807300e45ba417d82fa2dd205fc0bf16e902260448b74850310c45ba40c7818e2dd2009c01316e90026001800884fb) (q (ReplayFast.packedGroup 6 0x5bc02888db021a0b4c519810109a2111c3bb8ea3166a20443e18b6317f22f1413287ed0dc62d7c06d80e4808b11cc5b688d3179209aa01ac1ed11a62f24551402f893e23ca011cb71004600bc1d285a5126607b425e8034807b1d3c062403b96e2236417d809103b500d60dc8b72805b051c065802c805f095c011402d920e009a011c02d16e2008c5b5402d800e2dc42d28273014207b44498b71074a2db40038b7111b208342d28273014211cc026811b02fd008e5b68381004d003e5b880a10b4a0eb4232811a800b00bc5b7802311a62db41bb800f005a2dc401382dd000a00d424d8b6e806b0dcc1a5803511a62db401382dd12ba011415c80ef1616019452981da806b0b742de80b7114210544a989d2802b384459a4005805e008c469800f005a00ec3a18b6f05ba009c2de88d316da0ddc0f68a9316e600142cf85a309362b5405b834b059a1514180803516fe2b74142823f0af20902002c027097a2dbc1338b7311ca15341018a591526234c4718b71097a06b41de81ed03161d0c5b782dd0b7a2db41bb800509362b541a582cd027601b403281db002a05cc5d0810701de139c3d585e904b604e415b814103a900ee5b782dd16da0ddc55b8743097e2b5201ac471084900be01188d316da003c017872309362dba017cb6f0a762dca011c00f005a2dc45b7802703da00bc011802f001e00b45b88b6f004e00d44b6895d130e093201ac02703da15940258b670e862af44ab81f880472db41bb80230bca2dcc16f853b012611241b9402396de2db4010802301c2127c5b9853b0f9d00be01785490e9e308a017c02d16e2003c017874f16de009c0f682dd006a00f424f843f04061a740708b6d089211341bb803b0bd217ec15c80ef0086294c0ed403d96de07b401a849f087e1a740708b6d089211341bb82a300da00ec32880ef16da01242fd804f009a08b449b8b66807722cc0aa8b72806b2dbc066837306ee04145b6856500f201945b98725086d00be5b78023004e25ac4b6896712ba0a2c2de82dd130e104c61181030f8d003e0138b6f005a2dc447381ed0076003c2a4874f1845003e0138b6f005a2dc40078b6f16e60b7c2dd88e7004625b44ae898716b622341ae8035005e0f2a007cb0b001e2dcc3928055065600f2007c00f061600f65b68565089e115c18d80b5135900ee4c285130a320f02016c03b004e008c5b7802d0142169401e826316d901565b985bb02e624d2024c8b316e60b7c21b403d804e08d43a788d3004e169401e84bd071e01241d68564809307b40dc8b72807b2ad45514015897a005201dc02700462dbc01680a10b4a0e9408d402d88ca00b201ac10301c500b623a847316da234c32480fd1411000e0018b72805701cc13c400396de009c25282e909361d3c00188d316da239c03881ed0b76092c4d0827b0091000e01380711ba2345c53d827103da129408484d50f321d3c05b823f16de2c2c01585bb0896000c03881ed094a2c2c4b283d516e200d43248475143228745b6802d0a9214ec61140039bce2b64253823d0eee078c05c8b511c22092c0608285051a05dc1638b35013620fc0998433085e2dc477a8555051209ec2d183890ae6218411281631d72054c7b9874f0b7607b47c1803b000612c45458a950bd613942b8400384de09f47858bf907f21f4c00180628077308c3d383a70e3500b624d8b0b05d216ec0f38ad501f6150c04d883f0e4a17bc1fc833b005900d624d82e9167a254c2b28b6d1282308c2a4823303ce150a015cb6f0e9e009c01a8071094a07b401e836f0bfa09ec1ea803b02de268401380710e9e0ba4015403d804e03542dd84a503da24040f1816d016e090201dcb7112ba09ec06a81e300d20c5404d883f0a7a27342c786090a0a2db2015c16d0b7607b401584bd0962060401d81ed0eae15ac56d8b668077074c5b680670d4900ae3fc81190a92308a013c05b008e009c5b7810b00de2db4003846900aa01dc013804700b601bc003805516da2dbc183810b16e601d4013804700b601bc5b6804d00aa11a45b7830702162dcc0de82d7007a06f45b7802700b6011c037800700aa2db40268469060e042c5b980a1034a015c04a8847169a0df415e8ab10a5a14bc01588e511c6123c054853d00fe2a1c0ae80d901fe00ec0a1849306b502565b7804700b6009c0378b6d060e11a4003805500ae042c0de81a5014212940f1807f0382025444783d3107d025605581231456155a01ecb7113a22e3c2e389bb03de02ac091848d05d228ac0e9894b06e62b6406a803c80eb12342e2807511ca238c4ff848f0152283408e8b71034a130c47e874f12dd01d65b985c516de0ba40378b6d009a042c12181d300ea05b40b0865b01e602ec3aa817d154501de5b3874304862adc06a876711c627fc247853d141a069c03b82210552129203bcb7103d2117c434807680eb2dbc24682e9060e00fc2e2846903c6130c04d80af08a6183403a80fe80ff028402684690e5e086c5d8815d00ee00440bf407785fa14aa02bc00702162e3c50681ef0156048c515805715b62d741f28163111e05643ac8aa280af001c0508019108e015c16183e5168101be085893280b7011c085893316de042c5b9802700b62d9c03781d3123a2db2037c10b11ce239447188d313fe123c5b68a0d06ee03245b8405b8216) (ReplayFast.packedGroup 6 0x19c42a48b7305d20dac08a805d00090066007801500122db44698ab5088608642b28b3b093e03545b788f3009100560048b6d11a62ad436686cb1355002600380711ba2000c007800916de3ae430280210056365c3a782a116e63e0c7b98033002a1b1436686cb0052340c68b8b4b16ce361453787ef07523a8c0bd83810f322ee477a897303ca007c00c8ea30fde345c5b786051d72003c00d8617056201cc3e18bf915560b4412e8b611c220e3412840198936052a00ac009134200cc5b9802116de000c007803f0032001c007801501c22dcc5b7803d097212ec2b18660807b001c01089e716dd00660048007007a07bc3a7802116de01c400c800700422dbc5fd89e680332d9c02680191166279a01fc2f716de0ba44c38372802b001c24f802116e6000c019803f0f9e2dbc00a8bfb13cd0056003849f00422dcc0018033007e1f3c3a78009002a2dbc0208b7303fa1c944f3404182b62d9c24f8b73007e1f3c0b0804d12ca003c4d58ab100ce06dc05d873305da2e2c3d0403f893e00fc5b74033800e00545b7802103cd00ae5b9835880432dbc2a480210e9e2352010c0410a922dbc3028eb90012001c0388003001e01442a480090e9e308c47188e50376002401588710e9e152461188e311ca25dc3b8804d04e6008400780f5093a287c4d0874f18462394471827300061b2c0148bff13fa08ac3f387211562058c5358a6d0066018a028cb671b061d0c55b838b01ee09fc61186c717fe28ac751817b16e625ac3f486850a8e1bcc3e08d9712f221c43078c0d1422340c2e7807d00a22f2477a405192e601c43e08d971ee63e0c799800f03ca007c4d2825d16c2278c5558bf900e61f0a015cb6f0a8e2dca010cb6f0042151c5b94021805601440078a1f009a2e742a480090e9e015c6118ab1156e00840ad8008804328ac3f3872102c629ac5368063036e207c26e81dd13fa0082015c00700e2028405180411e66152475c8b6f0012000c0078b671b061d0c55b80f718461b1c5ff8a2b1d4605ec5b98f8312d61fa4342854707621bcc3e08d171ee6365c0358f0b10e2183c38f8d03005501465ce854916de0024001804d00a21d3c61188d300ae2ac455b835105ee05840db81dd00c61c845ff89a080af1d3c61188e3001223940ad822a80a32dbc2a38b728083152402d8008802b001c585400996de26e402880411ee63ae43a78d971e66181402480030562001c0388dd1054224ec7c18b73089607b46f386c50d9a1b2c6818d1715e62d2c3f7816f0172384414d80151d4605ec5a88ef5058a0022028c74f000e014446a85491616079a028cb73093604b201fc2e9007d0106154800716e616ec0f6800300920c1c36686cb140615340e981a08043000c00281e2803f2d8c58486dc80332d9c1398161014e06da003c00f004e05c45c74003800e007c010801900da000a00fcb6d003e2d9c3a1800f00a228644698056800f00640378f3300ea01246f3801f16ce001c6e88865156e3dcc6c1827f0e8604d410580d70d8a0d9436686cb1a061f2c68b827b126e17cc5cc8aaf0d1200540938e1111a62ffc4c48a3316be3ae4751870d120a04dc4f086e30c721de45fa8f83102e20e4239804080eb007c5b3802900420064001406f80320124036c01f16ce1d0c36686cb140624da00fc01f16da011200fc00f156a2dcc00f80511432234c22180811266295c2a68907103a28243248953093e13245b7401f9266007c29e8b7300da01bc2dc84bd029a07b200fc06d00de2dcc2dc86bb015a124400788a7003e00645b782e90f1e21fc51a89cd0f1501be007810b141a02ca036c74f16e62ad4007807504e6003c4538ab500e203540568127023e0a34248813116e617143a7812100da01bc04d8b6f0772091c0f6853d0b46037c09988150472240c39289c5090501d60858a0d0502235c247824516dd01be0f6823a80131f0c5fc8811001101a658b804880cf020c04281b680c71d3c43887ae80b7309c5b5874f184500f601e8b6a80af2db4581800e80ab2db44698663001d014600786cb12d6159200ecb6f11ce126c00e404f96de04a4184801d092a127c3a1804f16e20284367885d004e281458e85390b762dca027c95d1756013a00ec01d003600642a98b72809f211412a4049800a000a022c273003200841b28002806b3bdc5b8842316c5008e6f38524800f001c03880e716e9003e0078023004e2daa011c02316e2003c0fa80a116d6042c5b38ab70aae035c39d8aa702e21b145ff81930e1a1e5c3c081670bc60f42007cb6b00462d9c0078871005228445b8802316ce2dac0228049001e01442d280a10e8625941d2804e80532adc36686cb1356238c15f400f96d6003c75c802316ce18646c180491bce00a413f85f3105a01c46e8879908960b1c77b8e11166a204426085f705a628cc7998ab71f061d0c5b887cb0ef61ac41498635178a09943f680350dc501465b885a516e60344069872500a20e945b8405183da06e2007cb6b16de003c0288a030552000a028cb7100462dac1d68b6716e61d0c130404f8bc60a5c089404996d62dcc5b881ed0092003c0c180d50d8a11345b788f3000501260118b6b053237446c1827f04e21ad45b885a516ce07b455b851d06863e0c5b987431dee3ccc3628b6f1d7238444af8de71276345c22585bb058a))) (q (q (ReplayFast.packedGroup 6 0x28402986cf16e6244c41884a51f061e7400f8056801f2dc477a805f050e3e0c009400989360c2429d88310b8a0ba449480f9177e04ac166811100c20a34142883f085e2b0a000c0010d9a009a000cb7300222d9c004801b000600bc019802b006e2dbc0108b6f005600dc00d8033001200bc5b9846d0006236c000800f143201144d9803f004a283a000c01b001211b40198b6f003a2dcc46d8eb9005600dc01780051b2e002c0038dd1054224ec2258de700222d9c6c1827f12f21ddc16382d30c321fbc68b803905c607bc7b980031dee204401a800109362dba000c02316de236c29d82ed113200045b38ac7063e0aa406e8ad50a8212d40b988b909b20acc082853d094a005c24287f700a1008e799894d134a340c2da82930032278c4df8e11136e011415288450a7a1e44479801717c20162010cb7100ba003c2e28309106201142c78069133e0b2a009cb6100c5004613980030096002400d801316da11b402a8049004200440078a1900762534507804101ae127c0118037110e011417685c7136602dc13a8b33081e02940f1402180062dc45b9819f16de194c5b98b6f0a7607bc05b849b0b8a0ba402383a3083212cc18e84210029004e00986c5004d004e5b98273003a07bc00185c500d22dbc4188309093614ec18a812b177e1c6c0888990800b001406d8b72800b0074009805b000600a4010803d000a00b436682ba807b000c5b3802701ae1b140328b71009a0074009805b007a08245b9827316de202c033889f09360aaa023c1db07460a7a018cb27006100160028046804f00140134039800a00e2016c005005901a600280be80cf00140444065800a0232009c0050025018e0028be680bb00141b88b7480b700143174059800a2e9202bc00508b9015600280f080a30014109404f800a07da026c00505ad012600281c4808b00141d94043800a2e3a020c005034500fe0028190807b00140c4403b800a059201bc00502bd00ce0028294805f00143b5402b800a02a2014c0050289008e002813e80430014092401d800a0d2200dc005024500460028116801f00145064009800a02aa003cb2d000b00147088d9700360044751802300e237441508d1709aa1e6416287d916da0e7435e8b6f1d7218143e18b270062001c0088b6d16d601140088b6d16de00a41848b73096214ec24d80f9147d001e01180111d463ae43e18b6d16de181400380711e662d9c6c186190b5e1b8c351801913c614840108d1716ce360c0088619000e01c42d786e300463a8c75c87c316da2dbc30286a300520c2468187ef1ba23ccc004801116da2dbc014830916e60c1400e40099dea1e445b58f830f8a002424d8b7312b61a0c418853b05d203e4045800f04be0a1c6f3823100d100860f6802e803b2dbc38d806511d9006e0158b6b0d8a2d9c014801116da006c01084730092007402740318fe200d2010cb670e6e216400386c516e2287400d895d125a008415386a9061e00f40c2402b80222db40148b6f0ca600cc0188b6f16d62dcc015403380e22dc410680328057006c003895d0d8a24b45d589a1005500ce239803a806300445b6804516d5008e00d80711ba2345c0118b671b0a07b4086803116e225742258e11166a00cc038802900462d9c5b58d851c22345c0868dd103ae1e243e586c500222db40cd80488067365c12c87890f361e341398b991a062874076819d127a14f411d40319a2e008c6c280051b2e09645b3807100222db42d2810d03da00a46e882771c221e2411382c111b2025c0ab4023804626e45b740239a2e13546cb898d095e01c46e88e111a2e13543268022805f2dc405083a5005200445b6801b16e2243c2d28401042d00a60018b6a80232dac5b981ed00222dc400184b10445005e0b58028802300440018b6f061200bc00b8b730a76208a014cb67158e1cdc0bc86470e26058c02c401796e6006c5b780030a7600cc5b38ac7007e00a42ec85df002e01c40508737005e127c2d280110612010403280370062010c1b684a303da0884156826d0c96209410a87b68083004400b800316de0c14476403f800e005c0198b6701422b1c39b801b005e2dbc4ae8011000613442b288d312ae2dcc36686cb060a11cc0208b6f060a14ec03885a506120bb432f84cd00ca0d046078237007e147a020c08f11de082415f8237056a00aa01fc07b043d00f658d87b68067006c0038017002225741c08564805f001c00d895d1489005e00b8b6f0022000c0388033007a035c36686cb13ee09cc1b281ed005e1d3c55a854d12ae2dcc29d88310b762b6c0438194807b001c00d895d0ac900ce003801b12ba2912015c0110006030a014c85b031d005e5b38ac70e6e001c00d8669143225742b2882711a61b343658a4114761cb42a68ad115d22f1c0c7847f0f6e19d400b8b808043000c5478baa803f033c1584011802208d4001401196da006c5b88b6f12ba000c585849b016e2dcc258853b05d2004437c883a802f1314437818d0e1a18cc389401183da004400b83bd03521ea4575401b96d6000c4a0401995562f145b840158cb20464007c9c706e5001e5b58007000500263788210800f073c5b9400596de26e2001c74f000e2dbc001800916da2ad44698b730d8e083c2a489e6800700540048b6d11a6003c5b78b0f00aa000c17a801902a2) (ReplayFast.packedGroup 3 0x28436780d708e62dbc000831503c61414316836f162d001e5b9816d04522b62002c00100862dc2000c001000607bc00e8011000a2dbc5b68b670e6e00245b94005800e007422580051b2e3744150893b1bce00445b38d8304fe25e43bb82c70c321fbc68b803900023a8c3ec800b05a60b8c75c87c316da2dbc3028031164e09647b98003004a1b147998d031c22269416486a30032278c0078003004a3ccc0038011000a2d9c30c87ef003a112c68b803900023a8c75c87c31b2e3744150893b1bce360c13f89790eee0b1c3ec8b6d16de18145938e110d8a340c16486a30032278c1758f7300160b4c1718031134a)) (q (ReplayFast.packedGroup 2 0x1c0028001009e236c02d85c5093626fc17480370016035c483820903d60e9c41d84b30029002e05b800116de013c02d800511b626ec24d85c50012001c001861b00960aa45b3876101d62fca004c005024e19b2003cb7300062db45b7800d000a20c400480670b8a001a004cb6d000a009c1c08b670e6e) (ReplayFast.packedGroup 0 0xb6b16e600245b780030a76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000860080040000000800040000000000000100080000004a00000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000860080040000000800040000000000000100080000004a00000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000860080040000000800040000000000000100080000004a00000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 55, 58, 87, 100, 158, 175, 206, 219, 229, 230, 235, 250] 0x4000860080040000000800040000000000000100080000004a00000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
