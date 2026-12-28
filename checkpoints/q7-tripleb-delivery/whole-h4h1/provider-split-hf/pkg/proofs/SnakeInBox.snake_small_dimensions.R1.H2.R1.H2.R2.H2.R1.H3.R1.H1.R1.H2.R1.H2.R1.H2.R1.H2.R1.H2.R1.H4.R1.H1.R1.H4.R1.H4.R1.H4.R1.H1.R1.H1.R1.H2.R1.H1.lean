import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1bc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5d03a)) (.fork (leaf 0x1422644b889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141bf)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844e899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xf617c2d81b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61ec3686b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xda1a432863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11318f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1de39c678c7)) (.fork (leaf 0x1622a452889) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b21642b849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b869) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c437869) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x110a1f)) (.fork (leaf 0x16a2744a893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722d4598a5)) (.fork (leaf 0xb215c2a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842f851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x19626c45883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2844f81f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3346588d)) (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1d239c728e3)) (.fork (leaf 0x1da2b45288d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642a819) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635469893)) (.fork (leaf 0x1d21e434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c63847)) (.fork (leaf 0xe619431823) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1a433863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c470881)) (.fork (leaf 0x1ae2644b893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x1ea1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb6565234)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11e23445883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d875) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4d897) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a224447889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1622b45288d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21642a849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434859) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744a81d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x10e18d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xba1542681d) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3946686d)) (.fork (leaf 0x2022043e861) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c69857)) (.fork (leaf 0xe21b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc778bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239462865)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb4561234)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc53897)) (.fork (leaf 0xc21642b849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e821) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x134838))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1a432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2981b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x102169) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x10d1a7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12b826))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb8569236)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39867) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x6a054)) (.fork (leaf 0x1722844c889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422744c821) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x104a07) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219431845) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc29833) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1a233c668cb)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21e42c857) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433829) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x19222424809)) (.fork (leaf 0x1422744a88d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xce19431843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f879) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c63857)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb355f2bc)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a819) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce19c23827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e859) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742d84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x15a29416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca1b434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16625449883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe1742d81b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e27c4780f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1da1b43284d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f89d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1bc34867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x85)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0xf21d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11b806)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc39857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19631c61883)) (.fork (leaf 0x10aa13) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19623445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e821) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac3182b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x17e2844f88f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642a849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619431823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x2022043c871) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb5563234)) (leaf 0x3603c0600b115c2a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b21842c857) (leaf 0x11e88c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842c821) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0x10416f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4781f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf617c2d853) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235469855)) (.fork (leaf 0xf61b435863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a453889) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x114a27)) (.fork (leaf 0x13224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb956b236)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d432835) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe15c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf616c2981b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10317b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e3346588b)) (.fork (leaf 0xea1a432863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x115623444))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d22a452889) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xf21642b819) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c658c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea2d459835)) (.fork (leaf 0xf21642b855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1d239434865)) (.fork (leaf 0x16629451883) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742d855) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda19416825)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca19431845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0xf617c2e85b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e635469853)) (.fork (leaf 0x1d21a432849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e23c4580f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f89d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x16e27c4c897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da39452865)) (.fork (leaf 0xf21d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb6d66234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce19c31847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2102202402803004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd219c32863)) (.fork (leaf 0x14227448821) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d86d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xda19431825) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21642a819) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434839) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2844e88d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f18d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61dc3a873) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21b43282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb4d62234)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642b819) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842c851) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10116f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c17827)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0x1ca1d436865) (leaf 0x129822))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a62cc49883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf61742d81b) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1101a7) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1a433827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb8d6a236)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39857) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee19c31847) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x72064)) (.fork (leaf 0x1b22844c889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1822844e891) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10a17b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xd219431825) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16224447889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b819) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a859) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2844e895) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xce19431823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c436851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742a84d) (leaf 0x123816))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3646b857)) (.fork (leaf 0x1da1b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2744c895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11a804)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b21642b855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842e851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109151) (leaf 0x2023e440879)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1a432845) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc54839)) (.fork (leaf 0xf61742d853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69893)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2744681d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61dc39863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14624c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e821) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1a433827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea39452865)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb7d68236)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c698b3)) (.fork (leaf 0x19623c45883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e821) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021f43d83d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a32c6284d)) (.fork (leaf 0xea19431845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17a2b45282d) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xc658523e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61d439863) (leaf 0x13583a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x10e1ed)) (.fork (leaf 0x20220430841) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43284d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f470881)) (.fork (leaf 0x1aa2744a815) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394628a5)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb5d64234)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12222408809)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744888d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x10a16f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021fc3785f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722d454839)) (.fork (leaf 0xbe16c2981b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11018f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d22a453889) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xbe16c2781f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce1a433847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1942a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xb9d6c236)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ac7d04325970a1132191c80f101a061a190cb81088d052e0a58186863f273c12e431d9222244c58a431b9606240c5e2890082e705cc58243199182290a18bc1ab0c5d05b60b687ad160d0c5658384e509da01e428e818886272bfc0c1858903d50c460bb827c861f06443cf8796861b1054208818883df07bc57f430b920a2f04484430993ae27640c34307922a243c0c543018c26173a17dc97905f50bfe1dc83bb030105ce0b9895905f725f40c542f98c26029413942f58c2a02a413942f396d22052173c6150b9d0b86493892b030d0b6e2e782d9876e0ed40c042d7920e2c0a0b9cb0512aa05cc4ac42d5874a0e840c042d187560ea40c042cf9f823f4210ac2151bf90b3610a8dfa859708546fc42bb842a37da15cc2151be906d60da8d12856f06d468842af836a343a154c1b51a190a7e0da8d0a837306e4682429d8372340a14cc1b91a010a5e0dc8cfe852b06e467e41bd837a339a148c1bd19c90a3e0de8ce2851b06f4670428b837a337a138c00b19ad09be0fa8c8084db07d463f426b83ea31f2134c1f518f5099e0df8c5e83c30784627426583c231320f1c1e31881080e0f18c3e837730c410181bb1845098e1018c1e84c32bd4353409595e6025212fc2f311462c1a12ecacd049722bc50b4243926611ec222423b88b2111a11bc3b1030108ce3be877f1629046e08d8afa845f383c708821b91622c0a10acdf1000237ca0f5c1eb15fd00a657d811700520472104ca75160507de4ed89dd030d00e61a180390695079657e87df173a1f720eeca751441070e62b8c5901271bbc0498b04837b336c0c88cdc837333e467d8185830a2bfa0dbcce916aa33aa0dacd07032a34220d9c7191601042e6638cc5169a326a082ccaf020a32c2005c00b198232bc6588127001607a40fa8cc1021631c46408c93001607d40df8cc10216330c6538ca91936323c63f820918dd049e6428b4b190d042e6588caf18ce2cfc634400b842a042c0fa8c8303d231d40f28c6503c2315409381b5036e06e40de81b300163f3c7e68be48017002c5f941b3836630020dec1c3181506e60de8c18836f06e461441b5836a30e2093c1dd188d042e0fa81e9037e07840f18c97193232146438c8118e231cc6338c6918c2313c620810b037606dc6108c23183a30440938c0e821730c46158c2d021607da10ac1f503d206fc6558cad193608146498c8118e6082662f8c57166e3162102cc9b190a2d1c6434203840630340c68c0e840706dc60841f78eaa2bea0facc77032631e20f4c1bf03ca318a0dfc1e903ea06fc0dd81b7186630d46168c21184630746088123181d07d60f18c4283d3078462841e583ca078c0ee8c4483cb078462941e39876000c61e41e19892063c62541dd836a06fc61b41b5837206d461341b9837a06e460b41bd838606f460441c3838607747e68fcb17c507760058bf0838706cc5ff41bf836a06ec61241b5837206d460a41b9837a06e460341bd837a06fc7e58fc917c106fe0058bee837b06cc5fe41bb836a06dc60941b5837206d460241b9837206ec7e48fc717bd06ee0058bec837306cc5fd41b7836a300c0db81b91f8a3f0c5ed41b980162fa20dbc1b317ed06d60da81b71f8e3f145ee41b780162faa0dacbf903672bdc5fa400b95e62f9a004c0091736002a0d6c0091732002a0d5c009172e002a0ccc009172a002a0cbc0091712002a003c00916da002a002c005164a001a0cac0051646001a0c9c0051642001a001c005163e001a000c001163a000a0c8c0011636000a0c7c0011632000a0c6c001162e000a0c5caf915ea2c420c4caf715e62c3a0c3caf515f22c320c0caf315ee2c2a0bacae3001505ce45a800682e3223c001416f9116000a0b0c8830015057e3e1800682b31f0400341538f7e001a0a8c7bd000d053e3828006829b1c04003414b8db2000a0a4c6d1000d051e365800682731b2400341378d8a001a096c6910005049e345800282471a240014111800e1a1c002410f800e1a140024109800e1a0c0024103800e1a040024101800e19fc00240fb800e19f400240f9800619ec00040f7800619e400040f5800619dc00040f3800619d400040f1800619cc00040ed800619c400040e9801219bc00540e78cbe0022072c65500110386325800881bf18b400440dd8b46002206dc49d0011036624d800881af124c00440d589220022063c31d0009030618d8004817f0c6400240bd862a001205dc313000902e61888004816f0c3c00240b5861a0012059c30b000902c616c8000815f0b5c000409b85aa0002046c2cf0011021e0cc80048107065c002407b832a001203cc193000901de0c8800480eb063c0024073831a0012037c18b000901b60a9800080d7053c000406981820012033c0bf0009019605e800480c702ec00240618172001202fc0b70009017605a800480b702cc00240578162001202ac0af0009014e03d8000809f01e4000404d80ee0002024c075000101160378004808301b4002403980d20012016c067000900ae03280048053017c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x72657e81c916a2072a2afc5d7170a174a061c1930185156e3f08afc87af0f5c58245598002224a2abc1991501154e4fe8b068aa3001445e454f92022c0a2a6c1ad0ca515164268b008a872124580454183261c2a29ec957160914e60c28af90f6d14de00082dc86170c2c581452f92162c0a295c903160513962728b068a4706440aa43d587aa2c121ecc3d916090f6e1ed8b0487bf0f7c58243dd87ba2c12290c18f00f900be0c6802e89c7138c58344e989d22c1a273c4e7160d13ae2758b068a2f06540cd4513833216a20f6c1ed15fd073e0e78afc8a23072457e4071800601c20e2c1c515f914360e58afc839b073457e450983221e5a169c00705a5141e4ff8b068a0b280458345038fb22bf2280ca03160d13fe0d68ae489fb002457544f9909e2c0227bc9f9160d046608c8afa822f045c57d44f18ece2bea276c18f0db913863b58afa89bf1d8457d44dd8ed22bea26dc76315f513364288b00851f1d9457d426b90962c020f1c8471601049e004866281970a3c0658ccf021633146638cd10eee32c465a8c9f03c632140d98c86819713341358cb1195e049c1358caf099a032c0f18ca1191209a424681c304ca080c24d826318362cac60e41279936327c09381e2819732140658c8686f73acc1bd8eb487072c0442f8382838f071c57e44d981a603440c044d790ba1bb43a040958126025226acafb0586014408b44d387320c341f0411d823a2bea268ca47178e28fa24dc49b185d09ae1358cb8892312447ca44cf89223e4a266c26b1975070e0e18c5a891b123463544c994e2291a261c03d008a0d12260c0ab058609ca25bcf6f14ee3dc225ac167010e095a241c18f074a120a256cd991066366a255ceb312fe3ad2253c029031102ee1a180bb0689127e0028188893b375c0da8dd4885f369c6d48d991b3636345b58d8487c7398448b8e628593264458a4271888a2d14227426d86962ca41a3405980b21ad457d426794ae11d2102cb05061a07d6582839908b20f7a0f9c1f315fd07a61e98a3e837f2c1c17785ff09c906f658382ef0bd213920dcc61b04e506de140827a836b2c040da82c915fd06d643e8afa83571bfc3b0416d885e25fc582416b831a1a4a082c16b02da2bf207fc1ab16820f8c317400b836e12740da81b903c233dc0de826d04ce002c0df81e903ea335c6628cd9190a081407f8c87198e1c7c62c40ff98be31cc0828c87190a331c6628c6718d203fc3a48afa820b32046378c7f192a329c0828cbc84cf099c64782710216328a136c271021609b46538cbf0016336224ecd151a3d06de6998d31093a34840db8d22893b0784679829d056e0a4668a8d1c83c30a4424e826b197e07841368ca8893b33541358cb9195e32c46698cc7169e3312135c1e1194a328c10281e38376322a0f0c1bb04ce32420ddc26b093a127c0f081e3093606ea24fc1c318b912762468c6c89372c0c24d8afb18561ad4616449b9856016461644999bc6001c6f244979c3a001470f4495892a2bec77784891dd9125677683411ddd124e24a8493160e3d945358f66892b2bf47b285791ecd124e7b285751ecd12467c885f11f1d123e7d881ad1f6509be7dc80091f7509b61338c9504de12340f48c7084cf09b424781c304cd123e637848d98ce02b4634448b998a331c3c587850315121672d8e711caa392a241c08900f91206582839b05c60f7a23fc18b08fb064c0c4447780020b9416e4475948e2f245204473946628821bac46308b20dd43a044719e8614ac7a2446d94ae2912233c461088d119638786970d25116e49886e30db9115e58389ff177a2802229c9531609110e1c98389031110fe01e8393068910f603780a3031110e67598eb506c2265c582414395f61ddc0a14237875a08da21bc18f0862020403e443180aa016c129442b80d2018c12940b7880202dc2034403938e27240c343ff8fb62bf21fecafb0eca05341fdc77103150fe610e821f030101e61a58039160e13b427280c100f206221fac863056a2bf21f9c0b503110fc659c825687df2bf40d083ed95fa058c0fc81cc87d30a0c0b1825887cf17dc143825487cb087c03e43d39192232c0c3405980b22bfa1e8c51d0a3e06221e7c4bf097a06021e6cb0512b22ef44ad414d95f61d940a687608797255458243c98bd212a42ed43c393f62c1a1e0c28304f501be139827900de0ede14281888757297452b8a5f160e0bbc1a143a99e8628b47a243a7932626640c543a184a62cd412b4397960e147c0b284ea86730e7419c432b8c2a0caa1cac78d0f1e2c521c1cb01101a21221c0cf970c3a3e621bfcb0110ee201c426437d90be21221bdc98b130a062a1bcc5ff07ad07c65ac81f086ef274c4e8818686eb1ba458243739a9e35921b8cd990512366a1b4c7b506d10dbe5d0876a823f047c57d436d92ba2c121b5c53116250da6567830906cf286c5e08a1e86cb1e843cb43639ef206647bd43619d66105c75a435f9e863d145198a35031504860908afa86bb0e742e9435b9d0a3a6a1accefb032e3bf21a8cf9b06a10d5e4de85d30bd62c1a1aac3af08890d4e25485d0864f0c9c7d24351864e3e8a1a7ca27144a2c521a0c9b916050cfe2ec8b650b9d0cf6565887b15d50ce62f485d2866f1e9c0c543358bde0cbe11085d4865b3d0c2908f44865708842ed43279f3e) (ReplayFast.packedGroup 6 0x2c5235dcf3b1e9d05b60b681888d73188c2ce83270b420a441a882b68d6f146458946b59af23632359c6e509d9057e1e1815f0a011aa657d876f0dea13c2353c4c10d4a061450b46a58c36060c260469b9246248458a437588c21dbc1ba46938c2a173a178c0cd019e060212fc25f05e22c12348c565007e0d0a347c27716b209e2346c0cd019e1922345cafd0a222d4c0e742ed960a0bb420883de8d132bf405d86430a211a1e30a833e8d0b185419a4683955a17c411085d48d031a640b5467f87ea151233ec28302ee197a33dc1a3030119e60c083f90ce919de0ad817f0a450f061d880cd078119d60ad819d0a4519ce1a28b71069119c614280a304ed19be374876f0e8119b64e089c3030d19ae5148a2b031519a60d0837d15f9199e0da85448ccb2bf40fe8663807a0722330cb3907b9197e13d8b4104f907c657f81f103dd197652b8a4a8cb70af41628b128cb30b8c29b40338066033c0cf802e8caf0c0c29b465582ca0732329c22b04520602328c0370c7d193e0da81e28c9b07e40fe830c8c9705f42914649897612e40c0464795fa15cc0b48645838a2d740e3464383f207f40c4464181220f5a31fc2ef0ae60d0a1e0c0a9010a0f0231bcafd007a07f428646318e3613b2317c9cb139a061a316c8a90ab118ae7608ec306c23a9c7448e9287e73d1c1f946299e3e3ce2313cf1f1e650aee7878ee30575189675c8ecc8c3f0a5c75445a79d1e3aa22ccce8f1d45165e7338e7c8b2b08bc72845939c76394224cce3b1cad125e24c84968b1f367c6da458b9b3e36ea2c3c48d1b1116166ba8d888b0735d46c7447f88fe3592145c28b1a8115fe6938d408af70a2c69d45719a4e34ea2b7c4950b323cd224ac4950ade165c7884495892a3c822b7c49d05761654772449d8936164c767449b8572163c75d42b9852e162c7524297852e161c748429784ca161473f426584ca160c7344265845e1274729422f845e099414b82b91c0d08be1178e3c84cb124c132857f1b99124e248857b1b6d124624785711b41123e246856f1b151236246849b1aed123623f84931acd11fe14f848f1aa10a7e145829f1a790a2e14a828b1a510e4e1c9891d124a0e2423f436981ea03c41b4448995c21eea04bc61f012d06ee0dd85a6840706ec65a8203091a333214ac1bb052a122465b436386c612422cfc59f0921168e1b185a28c47167c2d146219e823d5230ccf3f1ea9185e7a08f528c1f3cfc7a9460b9e2e3cb2302cf171e55180e76c82cc8c033ac476345fd9d5e3b1a2fdceb11d8917e67578ec48be73a1474e45ed9cba39ca2f1ce5f1ce9175e1578e46842b370410a45c79b8608522e2cd971b5516fe6ca8daa8b77365c6d645ad9ada3602005c00b1ab916a60058d5a8b4f32d414a41bb8b4e06ec64645a799123282137cfa904dd0ade7d3826e853b3ea47d642919f4e3eb2065c0cb1a89098e0658d428017032c0058d4683c3098c69540cb8b4e0a4415b829d0196078467a45a784c634ba2d2c2631a5909be7d5826e864f3e7419344919f1a12422d1cf8b0921133e7c484ce8b433e1c26743639ec60d8a2cfcf6106c510e67af84388b3b3d7421c43f39eb60fca2cdcf5907e5166678e84958b2e3c32166ceeb05990b2e77482ca86b33b9c1ac84951de90d661ac8f028b2f16542cb8ee1092a3bc22cbc3591dfd165676585939d6e163e750858b9d1a161e73d85859cca160e727849d845e38e2157ce0d055d0aa670582a88533382414c44979c0a0a5a117c2b9093a125c701822f1c25125e24b8e20893b38ac71642159ba60852146cdd1051909a66e782688933372c13242b98afe0ae424c8dc9093a376224cc4991bcd15fe6d9857b9b3a15c66c3856f9ae6126e6b184939a9a123e69c829f8516349214acccb04050a2e246848f053e0a546768cc90515123e68a8d16891b32cc244cc891939070e60e81c2859f306c0e1426f859e09bc2478fb684df09bc7df42cf859e12242478fb4891309bc7de436386c63ddc2498f6c86c70d8c7c0443988723dd42498f6a88730d8c7bf43f387e63dcc2498f6887e70d8c7be42cd859a125477c42cd86b23c1a165c2cb092a3bda165c3591e090aee15d84951de50aee1ac8f00855f0abc15d822f1c350aee24b8e28855f38ac71a42a985520abc1178e18855f125c71342a99c5638ca14cc299055208bc70b42a9892e389214cce2b1c610a5e14b8299045e385214cc4971c450a5e7158e2e842b085414b849d1bc10a5e24c8dee851b0b34146849d1bbd0a3624c8dec84d30b2c134849d1bb909a624c8dea84cb0aec132849d1bb5099624c8de884c7098c15780cb19e20a62131cd151a35080e10182a9052e0a3467742039a2a34620e1c269091a070c132820304c6126a1a0c34109122bea16ec001069600e41f982dc85b7184416d43e5831e02941f241558322069c0be815485933acc75a8439059111ce45284728ad7063c36f86dc8acf0ecc23d8444835b06b4572407d831e021403e431994ba0c622b0c46106e903160c780c5014a01f222dc18f08b50fc60c7870d08b50fa6141816307e20fa2232c18d08c90d960c883648a3f063c054807c8783063c1f2433d82ee0f02182c197131e26ea004c00906790776181830503ba2c0a0e5c40b167a10120cdc73f174a1d120bcc1950a3e05e40fc81650335))) (q (ReplayFast.packedGroup 6 0x1a4a318c7fb0dca18c233bc19d0ced0c3e07c830e8f33247422189250a79129629a8798875b12941d6830308ed1e7e3fc879f0a1115fe2d2857e90872bec04f811c908314dc0c0483f9daa0b2a41ec9d5139e174241dc83b160d1a8635086a3068520ee33587a90aa51a5e57e86970a0520e63d18508906f0c3c0c34835895e12c40c046958d2a05aa187c0f501e21fcc187411f95f60474597811e8c07180c30248339c6e38fa417c38d07222c4a416c29f08fe0dcc1008d3480ab015402d8254905726f453a865c904b3af440fc7691da20d6240ec02100320edc04f868e841f35241078d4a825f04bc3bb8afa80cb018c034825480bf017c032825490371d045ce87429033217c4298817900a200c0c34813998e3314097873315f51ca65838f191e463cf43108623064e1c341a885a10e521672400c05f100113fe55f84fe87eb2c041fa881184d62ee42a143919cc20e44731480b880622642ac438d9cc60e3473046258c4a0aea400c06504a51fbe580887110b215123f6c9d3147d1fae57e81cf165a07323f3cb0103c62eb427c424b94ea092a3f2c0bf03111f8e128806104ad1f866c68da2876f0a0c1db47df874617bc2ed47dd8c2608842af43c9873a18541e446dd8d2e05aa35bc6dd0d6e062a1b5cf431e8a11c41b5474b9b321d2c6cd4219868e2dbc1a24217842e086458947db814e14823ccc533031228cc3cc44c38176130c0c447d99d823d3c76a8f3b05961f5e3b38f268fab2dbc1ed47d18dd2062a3e6c117168604623e4c10509ed1f1e4038ad115451f1610d81ca8f872c14234809107b51f061be8b008f6f1edc58347bf8156101a3dec85f02b62bf23ddc85d0dda1cf23dcc7fd15662a8a3dbc553176214023d6c807159e2a8a3d2c9990cd61e86001842103111e66001818a8f2f22b42ac479584f62cec13b479382b61e4615882508f1f1dfc0c4478d84be22641eb477f871e11a401d83448efb26fc5668aa28cc318f411d41718cc200a405b8188829704b40b8814a8ef7392c5818e6b1cda0f8c71b85928ef300fc2b683428cc32bec09280a102391206055840087370e6c171866109010fee3b783fa80eb071c03a85108eeb2bec1478ba709b901de128807704a91c66174834a8e270e6c18186588a072bf43d58a570a050d4e2f4835280b30164581451d960e147417584e28dd717ac37542d585aa1afa1eacb0501220f542ff8b7d07ad1ae62f783d68a7b06540c5436d960a0db429e41e1859e34dc57f8afd1a4608040f08d3f1aa512de25b86b88b3f12dc2cf456f8e261c640e186c1059e15ba301c7130c050aee38c871305750fce25b83f28b3712dc2cd4495859e1c6438981c30d82125479c43598e260d622d2c2cf0b49125e3608496845f0b3c36081c3045e395a14cc6c10531124616781c3092236ea154c6c10551175e36085d684c70b3c1314773859e0782145c1c3059e0a2a065c2cf01950a5e0e186c1059e0a5c751459583860b3c36085948b0f0b3c0e18586891f0b3c0e1848e8573070c36082cf057109960e182cf0d82099473e457b83860b3c2bd4493859e070c249476b83860b3c2488db488ff0b3c0e1847e853f0b3c0e1829e852b0b3c0e1829482170b3c0e1810a891b0b3c0e1848d1b1d16b600585ac8c3f0b3c36081c30c3d188e25b862286c712dc1b145a3896e168a21cc4b70871167625b859c8c171c6430546058e321812165c71305950b363898edb05991da638c8f128ecf1c6478a47658e2a1c5c0c34763830208dc3b0c303080100b60e3802d03991d6e58282ef08b20e641eb4759960e06241e882eb09cd1d5e0c1827a8eab0dc46d3474b908220fc0c54749831619ac4528a1c8ab724bc498818682ff16240bf81ea87ff2bf42ad8bb107fd1d1e57e803f0562191a39dce610726398a211c0350ce5106e20d842316250f5658280910bfe0f52197c615065d1cce6638777198906ee5828e8b06c206ea398c61b030609d2396cb01100e2c0443b88468e530ea47a7472795fa1a5c43485028e4b070c1678d3708fd1b2e2ff86ca8e4712dc79e86df0c42168c2ce8721864e16841a8870c8e171184190c321089116a652a8a4880170b3c2d487211a6a1c7c385800a8e43098c005471f8402348238ccf0913aa3c2a167cce9020a33aa0e1c71903861a8c167471995fa0b3c02181c28e273b7c2358edc8e1b3ebc137470b83c2032a384c99908a519560fc8654880b02b437f84048e0f2b3c4e78aa28e0b10440e5430f830e0ddc3da830e826f13c409b84de86db2e941b643fd95f6062c35783fc808f2bec3b786f309e100c60188047005d1c0e2c485548e0322bc51141ad94b206b2235c46b134a2c1237bc037005d01fe04e807e8bbb181c2ee85da8ddf1dec3bc8b148107020c0c446eb8c26176a36fcf4f1ea20cb47978f368d970244365420d9a9208346a546dd9b3220dc6cd42039a6e15c20ddce931d4e3af2085c1bb0216080a36dce3f1ca91b666a487e51a951b5e7a18a371e8908066a482011a95109e75984271d691b567918f368da72bec368c0ab022d1b3e14882b68d9b35c46bc46cb82d20942364c5eb0bb51ade6cc88391b350e9e75983a71d69146e28d86b68d8f1e6428446c58a12061a105c20b0a251b0e7558ec080ff01fc29046c19bfe097c70046bf88ba111a35eca5114b6) (q (ReplayFast.packedGroup 6 0x224610d8a1d176a0772367c32706a21b3a416cf2f1e6e228a2d0c5a106a1037606e884d0695037606e884d16260354227470d91720eda360c2b50a85126e2c6894512910e061c0870c86b30e0444888a8859f244446f882c8577224448888df06b10abe44888df12220aba0e1c89111be244444982bb0d82070c167849b1d991ca61c087288e470e0439147259222237c39244b7870212da2b7c91111be2244449856e892b224448888df112612522cbc8910b2d08be48888df112608ba248c8df122212422f9c8910be50d6e448835a8517237c14542979122237c4888893052d165646f89110b29161e46f89110b0d123e46f8911091d0ae6448891111be224c15c457b91be15ea249c8df1222124a3b5c8df12221daa23fc8df122211fa14fc8df053d042e46f810a86e724441b9448d9222237c24645ad922216b2005c911001635b46c1461f9122244446f88930c3d0c9e1c0832686a30e041a8495191223a024a7c9111ad525364888d68929722447414949909a2c4c237844e928f151c2a485eb075e0caa4a2c2ab03f607324a1c80d101e0f4c525493382d217ac27744d790ba135c499819a86df0dbc278494186ee1ed450b493f960626cc358854e927b2b644de893b915e28822ecc5d916ce174249cc4471692113a49ac09f023124ce021892588d60d0a491c1b30a89248601b802e908705a42f584e482570afc095884286ab11ec1aa469188c21a42132c9111122237c72582648e430e042d18720923f2bf40b187eb00f6095a3e4c33f044a0b622a9c1050aa62f4c3e4491b8832062248ccaad01222c1248ac91111be15ec1b9871f08fd162e2c58268922729544e28a40885f364c21742a78e822e7c3a242a3854e0a8c0c4464b8366111423d871115f505760ae864a9223357c1118d608eab36146c88754921f17a41d185d0921b0ebc30a88d286a718f41d18352921700f41a24453960a113c231845291a7234c2e74909826a046245dcebd1175235630a88d4920f0bbc41a80270685241623d8afa92071f5c79d43398c2a0ce233dcb07145214020d2c1a50cf51a8e2c7849680871a8c0218afc920301cc043865e91ff166431248fd960e28a43db440988122d0420548fb861a0e741f042939b320a4c6cd48f99ae20dc46bc87e091ef17ac12b43d588d20f5247ac0c9089923be1de844491db185426048e991be2bec6578733053d239e1db827c852b0a5446fcc850366321a458cd7b1b1a22c246ec7691cb1114e376845291b717a4254835316ce1762225c0c9089523660b4888891af18541ce85ef0ba62e4419a48d5895218f41d786c891a72e3c2ea48d18ff21fec0c34295852a042c3998cb0919f1bfc4ba48cd943a2f0c50f48c5834e06a417f402b805601041a343d5960a0bbc1ea484d88aa213229ec421132614f2240c61b0901110e73084431cc522f61348da31b711e6673087991cc501ae03582729177207c791406387ae018c1ef435991260d6416786c10386126c7694269912609a2157c893055d125e4498496851b224c14645c79126171a10ac89304291656449859484cb224c132453d8a7a062245cc2f70a6d17962348b04805f034c028802e8bbf177c2f28882809b0134027827280bb102c02e84008e1b3a4c75686010c06183c31183270e1a0d442d0859d1e9e3cec3eb883f1d8218ac45bc4ab1d3d1b366d3842f095a1b3245ac9c904cd1fa66a487e91a9522ce73089251cc522c61b88da28a9b179c2a648ad942e2f4450c48a991263cbc2c18da31b7209a471f8e551cd63a047498ea71d7a207c24e8f3b0c4216142c784970b26165c2cc86251e4a3cdc7a8859d06c60c9c3678351099e166c451cf4b1e9a0ea478d8626911f3d0c7a28a35111d226e556877c89db0614056809309da18ba0b9c17316092256002818a8fa3022c07e41738fa205ca427cb0512f2213a3fbc28705022c4a378c1850c5d15ae378856a8e0f1ed428445798fee1c1a2bac5750af22c1c52b8afc8e871d0c5ce866e8f0f02ac23d8400860b1e0c18247818f021e1c1af48939b8e0ad46e240cb819634dc69f48919cf20ecc73b488f9e8612947a2488d94ea2c0a362c7170d0118be31786c48d7f0e8c35f44f789ee2f441e1488b8e222bea444c09105620944127cb63049d221e4e28b06910b1c6c38e8186910707fc0fd8b12910327141918aa28dc71b8c276487f8682113a43ec189076e023c43ac05f00ca0154061486f95f611ec014486b88b20bbc01c48679a4615fc57e8d531aaa080469a857089fb2b5427e485390ee1c44429486390ee1c444294861903e215e75e8ebf09563a7c2cc4855808605aa428c09104a1213e44f836c909b117c589484b88b2113a405c55b10151d0e374876f0e8521267a584388ecf095c59c825887bb2c141ee8b3907bd171643b81e28b7717142dd8d991b3636445b58d848c1706cc2a1460595f608dc23d80b7094d0b36166860a85330b34302426984d20a62131c2631aad032e0658d588c171d9c305449d8ece3ca2157c2bb0d82070c167849c85530aa436082af1c91211e1548e448ed30aa4721435986b21da2165ced705950ad615a886f15f920ee080883a901703dc40547ff81f2276c1e9825f0ab1190658285ff0c811f0e2f887c28cab195457e417f834e05fa372c55d0aea11d2349c7fd0ffe) (ReplayFast.packedGroup 6 0x18440c082d90ec1011602e80450fc926966a9894c933f290c5e98a3e910f15d42b98887148d266e3d0882486bb17bc1ae49978ae624ca4cace6b12a10d5e110861506ad08ce119866a870b0e143fb49938ae20dca4c8c09109a5263e1128227030101fe066807e8f9b190c3e68882842f3acc75a8097084a107410b4401814e100237dc8c10df526365b18274931705f426049898e3a3d124c3c47b09b211124c2c8070fcd1f6e26c87da9307094c5a88254930315d422b497f86e635ea4bdc68f12f302dc1db497786e6161229eceb31d6a109c29e43678f6628d41b346ad8de61ab24b7c59b12d3133c1a848298c2a20a24b3c5930f32165a4b2ce411ca914f64cc853c92a716143514947903e38fc75e8e551d4e1ade73589511d250a8e01b81c8800b0a8c00286b6927f02a40c048ef800a122a470caad1545236e6dc82688103020429048938152147c05b80810311218e64d8afb195e1ccc2c348539e9e1674390435793aa273c1ab45a9937a16a2421c6070bc217522a6c2b30a9920ae1a58b2d069120a641a86c890172c1c2f581690ae620d427247cd8c0e0172249c493092d1e6e58385730a6d1aee11088ec896f183c3eb86bb096d1c76299853503111bee4de8a750b511bc67a18a2d1e891b3e064870a8cbb271432e469b9d2a3a9c42b88931d7919e63da88388c63028408f416b910a061c358816a8c5b1e6c3d8850882bb08a40ae4579956615e22a5c0ab0f9915260c3853b8df618c229bc843160d126e4e78acd0f71116e2c9859688a311841a14449913e2812210c3d3127d001e2a4800703662c04388835515f5106e1d188da87e319f421e41e5813e0622003c00715fa079442f8b00879b398434d8e62860f1a743b8819a83cb0794111854283cb079458388d485cf201c42941e583ca001c57e8a571606273c4468b011286150a121c3af05cd07962a38549075e1a1a0ecc805060d054657e8a2b0f4e23340a881e4828726f432e40e7976a259a003c0070286039c0ec83cd160215241218afb10ee1f9a0a3c1470e810f360a180e7128e2c1c5808aad138a1eb20ecc8071601039e58080070a92039c388835515f5039e1d7861507e22c0c4a38b07111a050c4e283cd0cba001c2a3853b0a961524110832b0bce178420d8931125e090c4778afb01ce2bfc2be89530936193c0ec81050de206da20dc5490a8e0cac2f085e70c2a08841f88b03079a2bfc4a38b07111a050c4e2865d000e14ec2a585490afa163438689730c9e11440db81fb050225140c281c90d1e041402180ad0156142422d8afb030e1ac40b5871d160101be05b806e87e30ebc1e68b03000e151c2a4844708be115430a832b0bc22bfc0a18223128e2c1c44689c50cba14ec2a5857d0b1a196c3fb8279101602ac0ec8afa879b0ebc44681431606251c58389c51472250c00385470a961524223844508be11543258aff0c2a039c2be864f04421fdc32f868f02fa079c05483f70dee21020a1c3af02850c1e37e86e285a70c1c47041438442151c2a485cf0c2903a617d86e9079903762358448805722643164007875e2c040d9867912d2251c583889b12de151c29d854b0a922bfc2be858d1606001c57f858d0afa06cc33c8969128e2c1c44d853b0a961524567861d00562d2416180ab080e02dc49c87c10d820fbc332845f076e062413a806701d100ae57f802a800f1b040038b490f821f9c0da866507de24e422f858d0c2a0cac05580b7080e17840a28964800f06cc57d8221111a26f44b986c10c2a0cac32785e70bc2037400381fb05020b4c3bb83f110ee25644b3886307fa21945d089b7135e13841a7814287e30a040d981b70d1e06140be80a9142e086c29b8181004e1f040e441d586c6133c367414580ce06220a1c829143d03a620d81d505a5025e2138189012b3acc2108eb480572bec4b48acf0c3a2c0c2c6857d128e2c1c33c89bd0366151c29d854b0a922234545822106561f7c2f385e10d82193c4b9869101ba03a40fd8281036e0b4c347818500561ddc05680a30152135c1f88143028a025c04a8259020a14241e9882b03b21c340c3497394aa2304525496f8b122bfa4b5c2250a45226e494889a92d315242a3868692cf040c087896287fb011c1fe427d850209f24b2c57d109a126c0fd824105a51e867598eb5084e1e841d34959820204244b146798cf22c0233dcb07113e19ea386c8991156156233cc67915fd05ce42781728e131ba4384467992b2201c407880d12ca251c58389c5044606cc2a3853b0a9622342be858d16060f4c415880b031a076457d80d1058619944b386750cf2197c11b870c92cf0b0c33e818502fa08dc26c853704360bdc50b861d0879076634086b110aa07241a181d903aa117c22a87f70cbd202e406880f07a60c8c455880a92cb162457f491f856a217c48f46ad821e04241fd84e11742011a151cd990546366a34ac6ad0d2a061a4b1c66b14420d9c45287b30315148e0ad852292bf0ebc19f495d95b2092a4acc5490a8e25624adc7b306cd25661d786868da311ec36849578326062a0bdc17b0a2d25561cc823a924b0a9c492874092a715f42c68948928316542cb4911945e28c458a48df9282061a16bcb0305ae2e8429746818d621a02454c91d031511464268b130696035422848a38c4a070c449c3611d11)))) (q (q (ReplayFast.packedGroup 6 0x80c4a641ab90ee06aa56dc28315b528de74f869b0c56207c1658a36834f069c0c04adb82ce0e823e3c9c50f8d2b5e4608a55137a292a569cac30f4620e4376885d030a0bcc13d417195f6032457d82c3015611ec0b84ad18a862ebc27c4acb9b460a32563c10b052a32bc64d80c908f611842264a238f6a1c1c4f18a228a6f14dc5834ac58aea15cc5178a489583195c0c0424d93aa28fa11ac24d046a174a50cc10b143232c24f7c5e113dd2afe5108bb514392af652a88c11491039e4de80e695771a7c3b8873e8d331c5c34c4ab98fc606224dcc71113710c7618e82d691eb253c7558ec111e92ade5488a3e956b39bc2f94137826e2bea256c6a3095a1c3a451c29711452ac625186110ba52a961f18e36954307e43f54a9f88c224e254ec765137127ee07d83a6853b02040c0426f853a09ba09bc9b3026d1efe1d787be89bf1be426f47df84421f7a134c58b13f609a254dc21b115e1e1a3dfc47b0f7d2a6675e82ca91eb20fc47a4a97908e3962547cebf05952a266d788da872b331c1ca8cc4950f17bc1ce832a8f7f18543df498b80920f3a4acc6150452262a49dc8990f2d1e763ce8508856f2b3c073887712b20ff2148cacd1275040e14882b681cf039c08147c9858602ac23d806e85b718443e482da8d33268434c87ba8057271c0154a83821615c2540ce6f129d210617f884094ff0e8c53ec4591271173e1d785ce94f30bfc1804a778bde024412a48b38d4612623d7c9c910061e743d785088b9f18442e7474b932a254445985930e961a8a4f4cf251e6e3d442ce8363053a09bc4b4859b1e963d341968f190c4d21862d3886093a72b6445788ac929735c46bc858313d1230e7568ec089ab136426a44cf9e96133a3eec4a30bd61f723cac61304421f7412287948e1f35c424783710d450be611582f8870b1fdc1c5838485f30b0c17c40d588aa113406a882a83b31c540ec46ad85fe111234ac71701da1a52340c6ad15f50b9e42f82e68c5b274c3fc862c8b8f230c38786808553171c1544215842a0aa22ebc5c70bad0c9e10a85d6853b0c9c14e4291864e0a422f9c94b0be529ce4a58e98929f252c74b426384c6253a065c0cb129d0a366df828c929b35544a6499188ba2642414c221105129be1d789f69407280c5804a6d93622c02448c303112111464608450937326e4580470d93821c32015c927005525164a28afc91ab088446a483b821220ea3ffc0f70ffd0e6e1cd8b0494332864580415d8962057233cc9c30cf126d62bb89b48aa7154c5834305933a0c120bfc17f15fd0d9640189c30f6a0d9234dc69b0375163e3eb8728892f163c24b44e989d22c1a535c0a5030122262f78888810b089c042825094d30214062491192223d12533c9a10f761a644684a6384420c9443e43e581120f92530c3af130d25763da895c935326247a746fd875e26a2359c6fd0d65026606880818132020227fc9a309fd12de7c284b694bf067c0ce81808ed71dac24b4a598c2a09e2490c19f1241293e04780c2941f219442c834e931326247a1493595f604bc49a47a98f520bca192c3bb141d0376231832501b9283e17f883502b9112e1d7844a9163368c2c5412b82562bea2a8ca0f116112de75684b6870b0e141db44b79d8220fc166890d096d0bee17d866b0aa2062a248c10504a108ee1d1823a84d3124413448a7960e295445083c290fb17ac41a85d088432c0c4578420826f2bec37f8ad9008e13c409b866b119a28843d988a707f50fa61f485ef10f928f630a83f08a831bd42a044b79e5e2c1c78c83a9096d14de41a853694770dcc2c1458f8b0e0dc42c74997906a265a0eacf4b0b3a166c0ea4a378fae3c8c79d8f3714673d3c7a58a318b3a133a517c9bd160d1546453889f0aa107860f0894c90cf219c4a64a1b89f22ebc2a149519cda254250cc71110ee26e250bc1b509f11d8e30883af15f61e1c181847b015623b4114822b09b213543b14a1591962324468491b9c7e246a507c9fb1b45282e57f8d3704020992022c045081528261cc8459089904d666381351989133e1b1859b06a30c9c267829d06a209ba503c8730a89281642e87650a85280e44285c494030ddc26846e38dc6061a4ffc8c1160527f61d788d293f712b46c249f593ea125a23ec5350a6611f22a5c54b15f523d61668358859f326c6918afd15f632bc39982ce90a728a44528a2082bb06740ae474988f623d2081c1110206043c3a447239e761c8c3108f231e360ea4429444b88f6112a4fcc49d1e7527de0d98711120a1112487c835121d27d64bb858e8fe70e04749862b1e863d14753883f0a6a28d43eb87a111761c8a33cc7f30cf113a62748b8f09c511de41a84769153398473188b3115127c63578774828f051c39e49ef8c0e174a4f6ca35094927ae57f8d370402123a4c9cd2315fa2bfc69b820113251dee4a8877a923739544ca44098812017448d49e986e2368a4f3c5c90b620942212c1b303c5100623d8400883b3acc75a841d084a2c4a4afc61112bd277e0ca818893bb0af40db49db89b20d524ecc4610d1a0c824e6cdbd0519198e57e82170cc6025a4e5c08f09a526ee7a18a2d1e8926e63f8885d0a8926d6319845f0a9926c640b88770fcd26be32487dc935b128c1e8893291ef05a447b49ab807e11424d4c47b08991d862018a4685b3) (q (ReplayFast.packedGroup 6 0x6f41778a2d09dd262e128898b0bb5245669b8aff19361ccc48a437d86fa2c025b4c17d11d92d9e72a874b932a1d2c7314a199432264a58acf3b0c2e2c52560cafd006e2b04261851087ab0f5458241ab95f626cc0d54b6596022174468854296c3165c5528264948b2c1c251851b09d50e8611083a092af1b644ab808686f729d41e98a448603088c3fe830082db0dec001816c941311ec5044aef95de2c02437cafb014e21ba5aec57d0b1a2c4a0e8c1f902ca0742557c3a30c7a2aba5adc5e90946184a5abc3a3160928be2ba8a41149615745174b5594ea0a425a9cb470e752d464e7898d94ea28fa139c98d04e52d3e4e78a75147d1d2e4ca874b123a398259ac81f06c23af2527c0a3149d00ae464802a91c324a44e288e081d703ac64d46bb830a1ed435d8afe965b2bec30a80ab058602dc08c805703112b963c08910947b088451e4a7b8ffa217433340c7817a031c271400994f60022569c4b30c7a257a317c0f901ea04140b4862f160d1b8637082a6801326dc004490580861d12296c711120a2cda18bc2870a5a0c5a012c1c9004a07c2365c2b10d95181e3038ae484a717fc1294ac195fa00dc03a426384c6352406587731a4634845b08d4a84c3010c13043c78ff22b4a041c85d01050f161e383c49447270c5114893843e224a134c26906e505260a48afc8dd708dc560448d84421baa23fc47f09190c2607883088a43069c2904af188fe2cb2408c8111601250e4e78942953b2bc45804695953a2c02079c0f30d2910860768420934f2cd45824953959a254a106c2270419071e42f81c6835b269c0d641ab83562bea562c56515891ace49586b293d327a451848878aca221a24dc9290935290e5218b0089b7136c57d4a6590222c02436c86d14c92b465688b0094d3087c53441d99256076229dc92b0a7505b60b68eb2969b116432847d5811e1f525a5c63d14fd2d2600e8019010d2d1e011801f010d2d0e58087fd10ba2b42208c1b510ee09ca1eecb0505d210441ee4ad795f60b0c5a1497994ea25ca13fca7515ad07364bc827e805b13ac01681cc96872bec055886e809f01240278982837f2c1c0b48573037d19163228afc80db2d0c582406b80da01aa37ac1950de9124652b8336878b097c1e2849107850b7e16f88b8964f043c37a491f850607e428b4179850605e20b6ceb5084e05b237acafb07f6062c37a84dc8107217c48f8b26805b00b40414b45960a0ba438c80bf07b9190658282ef0c812d0e17183d68b8b2c0440381b30b89261612f87b68a072bf44348502918f26145804253811e094a362c8c70d8910865818a7508412d062b28218967f2c142f783a307ad26e64dc8b00967b08843fb825696772c0442e88d115a1290e1358bb703c529065208a4296732d740f64b378366113259ac08f082a0f6a599ca57007e2bf2598c08f13052abe2f88aaf0bb10c56583818905d60c52597c62707e52cb624688da8a9325a451886290a92166a595c60f146d2bae75f881e80f705dc0f9807b0cbd0e1e1418aea870b0a0c1428385070e0e3c0c44b1f811e2c7c4c1485185622142594c183058609fa593c665031101860308b1e80f3018c03c4b258556095a591c2b1076e21d40b183a094633cbc7928f37105a3d4451848fb85d223ea520cbd71481015e0338057080d1f5658287d507b12c7e58280690faa2c7a101c5a515fe34dc69f82028d9b35e43aa8d930d992c8600f801901420c342034b1f80d201841ec4b1d856a088c2a14b1b8366111258cc2ef07c12c5e1e8817b83120edc0bd416b87a605aa04ec09d0301154640981350311123614a85a51a7e26946bd848d0aa20dca240c30309012c567a78b118b3a1c82508ca111e5d08ce57d866b04661abc1474b0f876624e2586c21b080109a624782688c632bec09286308ed736143b5491192223d0a4bac9b30dea25d2554c47908de220a290c02f0301083600682d1040f022429040879a92352c57f820d040d01ce043807304e913060bb84c0838f2bf415a8169038d254e30e80ab016d06b64328aa903590b0658188af1366153a08dcafb07a2146c02582c10262046a2cacd711b0a0dc42ca458b9ae236141b8895286e70a542d28d3f134a15c41b9894b1ae2123c1b8858a834b06942b285548c27184c2e941b9830606e23c8c1690f212c2e235893891fb10b41f0430986121c1a44fcb07113e23f2570c0a915c11e9e5838a57137a1e9a584c35b0bf12be6110868e94cb299427f4af7879e1a1a57ac2210c120a1c13c49c1910607ca49dc2f1088d1e9e58387a71456115a33dc9c1127514161ba8341089d0cde583866b0a0a19ec19b47278e4e061a579c177050609d20a1c3d3028521d61db88750311250e53a894289b713745d784da95e3217c577c7650a85081e103818895db2c1c52b89c5078509f615e827c942f0bc422642ad96261fdc1568254822f285c08b4549865a3d2a152c2e10a91069e0d481a685430a94150818895d705dc13f469d85862b8233bc2250ced080e10183ff8e3e26920a4c69d033605241ff407d844e01f2574c817140521d6045887495cf02f41db4ae58c1a2c4a2c7ce951e321a6c753881f1d8620fc14c858e95c7088430a85d284672894513823295c3184c0c182728eaf184c3ab4adf91a2150a56ecd790fc31f8446d42038afe) (ReplayFast.packedGroup 6 0x1a6c5398ea7103e3aac761883f059a095c21a843b066201bc054818110521b1c3b082df1e320ea479784bd0ed5095e33e86150c8a00f421e802108861f246578097007e326c01b8d231d3e095c4da863d0342262c22787eb0bc22aa212bcf570f2616c41ac82568f27127433e8d85136a38dc1b882011ae23b2422784791c96065c45186171e4a3cf4518875715c2086213fca7504fe280446a8b068ed73d5c5954359936a185431c8441070a0d141a5803d016610f210ccd85136a38dc1b886151ae23b2422784791c960e1410c83451d1200f401b8359087a060432482de8ec3192432b4709925e03c459d46c7960e202c19986468b5329d42d4448f952a2c0401487c0860b123c18246bd95fa2a5458080290f810f961d283e4841b004c106460d91921e5a2dcc7690bc60d6c2fc8e591cde23d22a4c22115b5132604885ef06d112b64f18700893f2c1c58282ef074601e21b4c2250f250c16256876a85bb170c2e58446858f0b9416e414b94a21322014c0290e222bea014c0291605049e163860d0c72049a096c813026a127c24540f9960e3c6c79186df0b3a0d8c2a4826e80532ef401480f901ee1a2a014caff075e11ec5df8e89160a2ef453a89cf1eae2ed4403802903662f0471b812d08f62efc5828bbd14ea273c5da8807005206cc37287110e2a1c5c5d68a6f0eca2d3c27c85c90b8616e42d886390c661ed42848a4710f221c408289f301ba2cdc19d84e509d6115412f82e5029624a45428b8d02360da446f8367094a1c243e2414b8f6a273c4038509020a0b0c372847b14ea1eb43dc8aa702961b1c35e880102360da446f84a511e2238c182414b83222bf432289210556060411b851b10de2ee2096cb071e320ea413388e1155a2bf46918ec91d3e1eb410087731b5e2adc498844d0296032c0968ac70ec2118433c87af0016219c5118a4d14a6326c6b88d7f114a238c38888c70d9a16ec2458e4b1cc632c469b887910e227342eb8b6f0e1e17b416487691c7e12642c9835b090a26542cb85f9129e3a4c2d388570b32180c7558ec3103e0b2c312849d1e4618a430b8f3d146520064008431023d2f065de8a75139e13425dfc1b314112ef631e8a6e977712542b78f4c97731c741b44bb78b1a049a5dacaff160629d44e7861500522e3c11086a6805300a43888afb159e18741d7864b0b92130457f4029959a1c4457d8acf0c3a02ac23d83af016e2eb454681b313ee172427c81b5005219bc0c44b2f965e25a25d9c5ef0bd62c1444c8b068d9308843644bb1960a0e641ee4baf84be228434841398272153a396cb010e221cb2527c20115fd0f261428415149d0a7631e83c8846f08dc14e4b8d95f6028402b811e8c2717ac25182210c25003e00b800f00260f3c5c6495192a2392c2c94abb95762c12320cb0508d219022f2cb051576263a036c5e500d90cc619883330c892ac62f58ab097532c1c00a8ba897572c1c113898f17530b94405446d937a11b2467cad9119d155e512855686f32c140448378974f10b42148882974b18f42aa47db802a004c3ed4523897e148a5d1ccc7198a204c3c28798973f2bec23d811c973b22342c4899e967324840c0423f847e1e1a0f5cb3903d5065e11083a912222c1c0cb88f705020daa5cdc63d0e3212f425f89da97330bac0c44b158fae2c525cbc5eb15c52e460b183a0957711a45ba47d1938a11d2092c1250fa128a601f856508c202ea47dc01d11f525f636689cc86770cec19984e492eb25f44ba45d58baa2e442e947d5861a1f540c44981960e3acc75a8427012e1e9400189808cdf028c02d827883fb07f457e407b80f62bfa0afcb07134222843378abb02be062a33bc4bb0ced263622e893a917317444ea84a91319178e2f18e4b1cb10bde31e8341075e09c20e5c2f7117202f40e54571852a15c2483c6ff13661db244ec6330c722c4a356c9210d591e1e57e89b5120d141e1d7878688172c1c44e8a290a0d02ce05980bd0815277e409813513be122a5cacd3f1349137e57d888509be061a5c9c4611275141e2838b06898b3d0c1d484c5160d1c6631e82428433086438c803d07d12e3e1d78a9a89ef13dc5834b8d8c7a194c1214b8b960221dc2a240699b22369a02dc05b00d2101a3e6c7cd0a21255e3f4895697130f3c5434b879ae20dc42494b838f4e062a4c0cafd084e025429e8643007a1fac288810513012e064de8679078d2dbe69b8aff15fa348c5b740ff818203fa023c04716ff19ac55f4b7d93c6142226eca57148d104657d828f09ba02b42084b7b959e288a5bcc7bd0fd5154e17186ea87fb28a451583fc83fb00f40fe85108a5f154c3db85010aea191227fc86509fd04e609c852e90a726fc4294a0f82fa19d23cec7b10f392456657891515f515060ec88de81871ba42a04065941e13fc1a74061960a0194047806101852dde2ba8b3306852dd658280910bde01b2283c5011766141a5b9c2e910550c461418310920f220c3f54053960a0bbc5c7890700a601241eb4b6f84020dca345c3d316a1195657e857315fa1954326830d007a1a2a484cafb00962422477c8130db223bc0434b6d8aba1c0a492c469007e18fa39fc34b08d61cfa482c90512491cfe1a3804304da1cfa0fac2ef03e90bb6582839905d915063b7897d0a812dae3a6852a805b1f8c01641bd8bd2))) (q (ReplayFast.packedGroup 6 0xdc42df4175801605d46be85bb1b5e0c9a0cbc8cb032d06de08585a4835f35fc6bd842e834b271413341978d6211920bacd71160236bc193816102ea080c0858cb110ee26e2034cd8506e201a20bacd8500160dc42df4161801635fc2dd40f9960203ae43b89b881672c141d1864080df2c0c21083d314ea0ddc51f4057842e0844109841c808b2bfc30a89290d7a011457d806f01d618f40d0847b091e0ecc07c85cd0aca2e9458d844f000e2c74059833303fa01d4288818903b6015a07cc0eb008a2bec35e8b01091e0ecc0b080f916d10586075863d00de24a40228afb08f62edc35e81a1091e2a541d98b0f0aca261c22a845f163612f40e58555000e150c04d8333056a1f3207cc4bf002e004c31e847b034a2c6c2278811000e1ef415a833081d72c0457f861515222c0c4988475008a2bec24786bd15162a5449483b300522d3c53a868b11960644490854301f200a42a182b5124206442ba847b02c211ec24080ea82c3111422685c90b8616c43528309020a1914198833b0dd62c345bd40f981f2136435d8ba916fa287a07cc2b50aea11ec222844d0b8616c435d862f143e142432289e3067503ae33b84d8816b0ad40ce8b7880af2bec0508057023101be54a81b5160200a40f1404d856a2b42022cb01091e1af45488a95125224c449783b3008a156c5a1804d0b8e2c0a026cb0307a61a2c53a816b145e292c5018043160600240148ec90c2a088446a8b071e320ea45268a531c96078c71b8d230ee6032c0058d711afa16ec6c28d9106e2369c2eb8e9f036a21cc57f8d3703c20b24100867d034223e4332828d07e21f243b48021145202ec65785e31cb2110c64d8a8908b239bc3998e3f1d1217cc4a78b871caa17e4755877b0b26180c3158597107e1a6c2cc87d7103e189430b8f230c523cf47a58f4f08720d8c137896907e636bc2b74045960200a435e8a95008a078c43b804d15fe06845a78b02809b2c0c3848371091e348c3b980cb1ae235f46c28d911b4e0114026800b0b762a5458089310d7a00a436080f115223b244948e9f15fe09fc5a782011c6e18f42b289550e1623541f785670bae392c7448c9b1b5e2c1c78c8981195e0b3c399858b139a34dc5b783a90f3a165472084990ef61da45b0873b090a29cc2f1869b055e15bc2f98eab103e3c942fc862b1776180c41f83f3093a185c79e8f4f08720d8c1a840458e1208841b889290c2a01342478d230ee6032c0058d711afa16ec54a8b01125e24c435e80290d8203c45488ec91d3e0ecc02287091252013454a8b0112621af4014848f15223b245e683b3016a170c2d8863d0c7218cc50d81e31b5e05840da887710f6348c3b980cb1ae235f40f086cd001616ec4e682a91b0a23e446d88470bc62bfc0cf8201044219f469b8f5706e2185401486c1032203c474f8b031c9609fc56384751c6e264c2ba81751c7e162c0cb84851caa1dec2c985f314e63aac300862b107e0b3403786450fc600fc01e844319361f2421e85970e6632bc16f869b1146060440f8f2515c2127479e8f2f0c2e27a205ac22106e2185469187730196002c6b88d7d0b7600a4360819101e23b2474f89ff064211141aa8e3708be116423084791606392c65782cf158e3a2464d8a7500122bfc4338733110e080432781e30cd2067c3668d79129621dc4398daf15a23d5c2eb828d1b0a19f469b8b6f0e1e099443287691c7e12643bd81970bc61214539835b1d561804315883f059a02d40b4862f1e320614595827b05ea3cbc1208649065502d66c283310c8a00f419480971cc216e457087610301011605a82210c2a00a4360819101e2170c31e863903c606d443b8aff0cfa2c0c13f84750aea199421e802105be0114237843315820604054851f15ea08fc13c4045912602cc0c08037039201141a340b593fe0c8422283550a8638dc22f845908c211e45818e4b195e0b3c5638e89193629d40048aff10ce1ccc4328859110e080432786cd1296065c1f686650cc636bc53689cd0bae236c21e858b1a6e36142ca87691c7e008424c877b16c2178c242844314e61a6c1ad82af1d56207c2fc8f250c56125441f8f4b059a127430b8f3d1e9e10e41b1826f12d2166c1f98f570ade235478c4045816a0112037ce9f0c5620fc33e80f1035e05a43178f19030a1ec43eb827b0e76185c1c28597146e0d1c797825f142614ba026ca95160224c438486bd01e2123c49483b3009a09fc581404d805236bc56881e30b8a058443d8b0303c2361447c88db1c6e348c3b980cb1ae235f43aa89cd0ed238fc242800b0b760c9c2f185f31af200a457f864f044219f469b83710c2a0804360819101e23b2474f8a75110e01bc0f08d8511f2236c71b8d230ee6032c6b88d7d0eaa27343b48e3f090a002c2dd83270bc617cc6bc867d136a18540c88ec91d3e06143d886bb009a09ec0db87a10e7632bc14385f90216264c2c584990ef629cc7558ec1107e0b340f98d37136a0dc430a82011ae210d4075843b08aa1164744873304ca1a6c2cc881f0c4a12747928f3d0c4203e40d08bb716ba270207ccf57146203e41d48f4f0b3a0d8c13789690b363d2c3148f1909461b220f9c359089e086423784791eae220c0d08b5d03e501be3178645007e00f401b8c9b012e1f2421e873310ca24542fc8caf092e0994117877b1d2a) (q (ReplayFast.packedGroup 6 0x15fc71f85fb1caa161c74984b7170a23b42bc847b014205dc163476989061d12097ca6b0241027e57d809f126a04bc22081208ec30ce4583475d82ee23b22aac55516091d5638b87150805155622c85548e9723044894743932a10ca1e3ca0513920f1a1efc45905de018c1ef873d90d61f944154723953e1c8a393cafd14ae1eac13388b5138e1c9a031c2ef0bd2018a398c7dd160d1ca62a18a9d0e2a27442ad47259c7e1af22bfce3711ba15fc2ac8e3e8e472c2c39e455b94ea156a386c97f11de0cea157c927055d155658282ef0bd20f7c03185548b0b25fc2c2470992fe28ea381ccb10eba32ba152c02b05491b8653a899e8da700a42a1411790ba286c08b44d79356135a08bc85d00b2045a08dcafb07a204cc08d46c992122cb2363c5430fda1d9208bcafb0156045c2a1457995f611ec4ac84d90da5050e53a8142823301142bc40a195f6028409781188d7b0fb42bf46b99b5e1562359c63d06a91a961cc8a7c8d3b136450445b98c1e16e233dc827104622b22c3ce371962348457e89950e9639847318ba30b0e0e2448e89568cd7209c41183091159198e055861515f10f1e11083c687bf2c1417785e907bd198606780308c83270c41c462f8442235a28acb0505de17a41eb450f8a1e14540f5411795f606cc23d8116839f2bec04f87bf00ce2e7a00ec01d007a2bf200ec01915fa00740e7864315fd18864ea853f0aea11d20e7cafd039e07145af8621160e15d44de84748c4315cc57e460d868e1a8c71b845b16a60992300c5ff1631107e4df841e8beb011455145f399361ccc14545e39b0a0dc44fa441b8c7a106a2e3c78106be1e2448845bf86e22b722dcc7d9162116166c6855986e222f22a5ceab06c217ec76085018c0620fc58a44cd9ae2144224fc45b13321e62241cafb08f6152a21fc2cb05322c521d9c4ab1d3e3a9a1d8c0c106990c7604886b885cf217437041f19c7e0ec20d6c5e90bb105be38381868013002446a8b0682732c1c58285e908b2127a024c0a70905002657f800105ce002457d804912b21362024c63d06a900264eb8b031156012458081f109520ecc21f816f0ab204e45428a950a02289c581800914ea16140d6831c887f2c0c46485b887672c0c4648a55027107c658181f10b722c1431e8a868273012458188ab13ae15641d985b9160a18f409c884a83e32324581416f960622fc024863d160a0e8c22c8139089d012612f889711322c141d184590cc201240b781f11605012657e85650686009c21f85b3079e01243c6443f8002226458283a3112e198422c825f0aca0d0c01386530c7a2ecc30a85da83e329d432e41399606133457f80590272275c45581f111922c0a0f8c55915162a5458080290cd211645818a750cba0b5c57e8565087e29d430a84590b8e12cc2a38a2103e219ac0fc81930b7d171e31e87de8b8b390424c45bf97620622266cb03068222ac2668a7516051336464854e87fb2a345684139960629d458188c9160622ac31e8139068216e458283a310950b9e1fe8045160a0ecc54a8aff160618f45a58459089e0d0458080290cd20b9a1fecb0116060ff4403802916062bfc31e8b4b0746116457d844f10ee0d0417381a1099a217c57e43fd960a232438642e795f621dc01489d7115618f41fe85bf05ce2bea2dfcafd0aca29d455f84b30e0516b623085ac8b73011438645ad8c7a24ea28fc21f0a3d07960f288e68b4b2bf40d085650cc9165e2b28ba48b2b3a7c34d459391522c0a2c5c39f084116163888859140d0b5606682d48077118401d4583850a2cc22bfc435073f392c72a420781520e7c103456f8e221d0a2b5c0f501ee203c54e456781561a945b187308ab70f4c51f439793aa128c4ae4295852a253469b8570862b0e5c18a41eb83d62bfa2aacba70c85154e57d80fd0e221ddc10c44dd8c7a1372224c18b0cd6112201dc03b0ce5148e351808712ed144651d83711179142657d8caf0e6615ea273c9a50e3e042a270c49d0e461ca2250c9770e3e0d1a20fcaad008a1eb220cc6430832107c441448f9c962c0c0438799092e116a246c6530d39121e308835c888b0dbc3aa41a78c7a069c46280d1088912162b8897688ff116c2c7446589d62dc4273445f9b0a0dc46c68aca852738dc54084350e7639545a382931c7e25fc3f0410b8216253469b8a82887b0cec4bf8a4f1a4107ce2d681f283fb0d641b785bb0eaa07f2145c1b7051510d6738894e886739c453944219ce217ca1f9ce6f14e50fbe42385e287db211c72d43e58ed2178a1d8c7691cb50a366d2828c84c7098c6be400b84c6002a065c0cb1af90dbe0658d7e86b3032c00543518e4a160a1a3c7250b090cee3928d7a852b0a542bf4329852a1692085c10b0afd08de26c823686431f545824317802a154a05ac85f01690c2630a8b8e859f12845b6426988fe09a2157c9d10c19049e24381268347068c291427f94aa2dda13dc9cf0f5909e62fa831684af26f44bc42418946123211fc809061103ce07880f2845f24ac2b5421d81a20f9210cc36f15f5085e1d887da822706d4056811309c1084e0088ba884230874507420381e210820edc9270cf506be3fa86b282c334dc13181e102c236bc10a89cd03b628640d741f38b7607ca0fec9cd042907ce4be821483b735fc3aa417582ea34dc13141cb9b0a) (ReplayFast.packedGroup 6 0x2c1c29c81110de216e20b2cafb015611ec26a40518c2a0b0c2838051060504be0558615022f348c69b82c315fa08046d7822115e20e1c2a84073960629d457e866b025e01cc08b88c911962cea08bc74715fa2c0c53a866b025e01cc38882ef08b221742b98165031a00dc328834d122e0b5c4558a0111a20b9c2a281170e9e0c2a0b2cdaf1a461dcc3358afd160629d4097807303c211144e68161040234dc3a38c9b0ae204a41f78e4b152e1c4439982ef0bca17a41b08d8510ba0ebc2b9815d0c2a3e147ab8e9f02ca3cbc07782a70bca2bf40ae816501de3cbc5818c9b1a6e1c4439982ef06c221741d78a750ae6080469186151c963e147ab8e9f0dda1aac48287710eee0d7c7648171195e125c72085951caa162c21985f91d563b0441f82cd09c2183c40f8b110d363d3c79d87d71e361bec71b845b07921e62153ce8b0eb60d6c36880930bf23aac760890502e232bc24b859503760b2c16684e11d92207a0b8cb0315361d4c2a7416585de0ebc2518b5b04561baa039c2ef08b217a41d785730c2a2bec16180ab08f61efc49080ef166e01cc0b8830d10d6242436282e7140101ce05582c30c2a13040398165045620d4277412f960604bc46488cb16762c0c09788cb119223447648b050cd617941d78afd1b5e18547c28f5715f632c416180ab08f6248437780b70606326c79783c71a6e1c0a097ce890cd636142f283af15fa348c3b982011b5e392c7c2870d0e6634dc0f08161088a27341538caf150604a41f786d106b61d1c64d84970b2a3b2409786131e5d04be74f8eab0bfa18ac41f82cd1d123a4c7538b0516063d5c37384e11e36207c37d8ebd10ae38dc09742a79a461dcc22289cd0e222c0c58286ed1d1221742f283af14ea2bf410086151c963e147ab82c3153611ec49085cf0606326c79780ef0d8e15c42a78f1b02521d7c3a983ef0da23b2409082a706b61b9c260866f1c6e110c48d470d960619ac2f283af14ea2bf46d786151f0a3d5c57d8cb101562a6c23d8921016e0c0c79785cf19363b243638d370e073c6c6918773021611144e681fd05863a246c28afd0402392c541812907de1b441ad86e70b2a125c09a8a3c8d8f02ac1618615137a29244f28a1d030a09ca2e7c4610b9d19ae2f28b0310ba03ac30a83af15f62bf454d87f114ea1b1c46488cb0cd61f9c53288270e2a1cc446f46c790ba1fc45818a750e061b1a335c8c901d62bec53a815d0cf20f4c34a818f0afe19aa381c9d1147d10fe760843e80930344024450f946a14d43d0405180a2143a377c4610e911b9e74f8eab0bfa180c74487f316091b861d783ad131e2ac22dcc53d0b711b467258b03152e13c2364c2c3111629ea2f2c7fd10ba2b442a18afb03662b5c50485e516091aae3b786e71209179657d847b01560b0c30a8119075e02dc51e45df819228222e7c0c90df9137e43b84de891b0fe40e643038156186c24683030a0d165e7978b14851f0d0414745959c8239543bd4589954a25022c3c441080d161647f89e88aff0eb459c45799b360a246cc455780460084221411181f604042c9410f821e04442c945398032006c22144f195022a9439243ff87fe0a52273c895010d135e582822505a2179225bc595103d12465828e8b06c223fa247c9d90b9d122647288eb133d120e5388a4d0aad0f7e171827e864b0bbc78c43138b1212cc14e42c794ea24f214ec1a10b2d098637784f08353128c46281a883df1bdc32441a98b1215745d2413982722bea0bfc21b16fd054e4a88e92828734fc2734139858615e2097ceb31d6a109c04a8999091d04a66c28584824722bc53a8a2102a6092a077c05901de06cc3888afb05861b42090c2230a8903be04f885d04d5031658389bd092102861ef8b04813f01640da811704461ff404f80a102fe0c4c0d484b30c7a29e2050c09f022e1ff411180a1160618f44868257160d028604f81170ffa1fc442287f9044606d442e8059160602843768615075e17542f8863d0e32243400789d5097a2c1c2bc887b10e61d3435786b111a222ac44c883b0b5a1d040cd899d13460d3c3db82610d5629d424485391439028608b809f0ffa088c30a83af0baa1c64050863d034201640da8b0508b2113c23784790bbe151c0f740a1822e027c1118b05053a2c1c58187fb0ff2050c57e409f822e1fec3fc809f16060f4c370409f960e045c3f887fd013e185442287fb0ff2088c0da885d00b20ebc581855b13aa0ddc19c81230d622c1457d84830156130423d86c90335027e0628059036a045c3fc87fb013e060c0508b02818b045c3fe809f0fba2c1a050c3d30e4e2e740f5409f822e21143fd87f90ffa088c0da805916060f4c53a8a3f133e0ddc4e886b1013e02842418a6681432c1c4ea83391609027e58181170ff61fe41e98a75147e0ddc3588123031a267c4ea87f10e0634dc6d787fd108a088c02c87611d1206d453a899f148215d451f89d502721bb457d8b0710ba02840ae83250e46031404f80ef1356032409482e5025d03be57d89d5036a1eec235875d058e15e2062c6ed15f6217426b874505ca03240c080a5018a03bc09040a19c9606d453a899f148215d451f89d502723b2425586ed160e3d5c42e8769090634845418afd036e34fc27381fd088a273471b83e506b62bec6c28c9b0f761c342358d8d0ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc15282c10a5623443d1862d14720e4c27b804d03a107f60fe87fd0446090a0fecafd10b61b3c5688afa82ab11843678afb003a2c140fe8691007e249412f82e3168203bc58189bd111a22bc4d983a3155e20ec35f852b127603340678393045205520fecb0508c20e8c5578afd14ae1eac0fe84f704be0c720fecb0507461184048851483ef060c17c41ef8db218320e7c6af0ee2241a0e5c45916e506ee0158b3b035b232c4cf415f95ca1e0c2e34157874606b208cc3850d1d007600e871102321ff442e854280cb3cbc74f869b0b32207c7918f370dbe16741b1810312d2166c7a5882d1e863d1428786248017002c0e5401d80ca007457d86cf0c79046608c8065003a1c2c1d780cf019a0f3c34341198c7a0072075c2c30acd019603287fd10ba03ac582839908b214b42a140eb80ca1ff442e8ad100ca1ff442e80eb160e150c57d841f01561b2423d83af0ffa2acc4df85f512a618740d98ad7171a2bcc0c440eb80ca03ac08c802881d700742ae8afb08f60ebc0328ab30ffa2bf40d081690c6e02ac075815703661c5c38a89f703ee18ec31a85f50c2a254c2038b8d083206243f582310981055e032885d0ffa150a08cc3af02ad03ae08c8065803a2b4c0e78b07003a06ec077863d075e26f40758a5700ca1a1458240eb803a18f41d781ef1b5e326c19481bb15f632bc2f983ff01d611144e681fd1a4623a457e820102520fbc0e78b0707523c6479787330e223e14764885d02be38dc71f83ed0b16045c301860f1c9609ac71f82011b0a3a7c0da8d37092e1654097883f0fae3cec7a7872108723d2c79b8f23103e1a6c22d85390aae28f20f7c6851609019658387ab15f61c4442e8ac3060e115c19b856f03de267443d887300c907be57d85050299057e5838ac3137a29540af41cf803a0ebc2548b9681d706ec0758afa837700741108b9a82e32e8c24b4157803a12a431e869306f905560c083cf02ae05520b0c6d90fd2139a0afc40b02bd04be74f862b016e3aaa08bce9f0bfa17e475583611d121c9205bc39f086501ce663878b198901464de8266803b007458180510e2201ca028cb03003a01441d7861515f60b0c055847b016e01cc0d98ad7039e06240bb828304e901ce42d826b0a86027c3fc87fb07a6156c36e837680a3216c3f8830f0e5100760398f19160e348c3b98afd040236bc7258b030bca3e147ab8e9f0df60ea471b801d160a3a2c1b08117025e1ccc69b81e102c211144e683e511ba0d6c2fc8051003a2c141b08e9f1d1604bc0b08b0300e62c1c37d8e371b5e348c3b9811703c211144e683e506b617e472588dd1a6e0ea478c8afd0bca3e147ab8ec90596180c6578a8304b620fc3eb861716223d3c79d81ef1e5d014664d8571025238fc3688eab1d820a647648051107e165a097c117003a2c141b08e8b160601cc58386fb1c6e0ea42f283af1e32348c3b98afd1b5e18547258f851eae3a7c57d8cb105ce0b0c055847b0606042c64d80b7025e3cbc0fe84451c7e273472a823d07ca2374368842103763aac2fd843e822f007458283611d162c0c0398b070df638dc1d485e5075e3c64691877315fa08046d786151c963e147ab8e9f01d62bec65882e71a6e07840b080ab08f6141c5418c9b06de02dc4bf8117085e38fc4e68e5507ca237436884211d5617ec76082991d9220fc3eb861716223d3c79d8f2f0a1608841ae401d960601cc58386fb1c6e0ea4691877315fa08046d785e50c2a392c7c28f571d3e007407587331a6e07840b08d85088a3b244e683e511ba08745818073160e1bec71b8e4b1b5e348c3b9801d03c203ac22289cd11ba05841f28ec91a6e0ea478c8afd040217947c28f571d3e05c45818073160e1bec00e80eb0e2226f42f2818315fa00fc2308a7510ba0ebc30a8221136a0f041588671091e08d434486390ada2b1446488cb11a2199c3ab82450fee26bc23780cf089905c679782cb195e2a0c0948e3f0b1605c4744836104b617e4280421d993615c40948e3f0b16014479781711d120d842fc82a7092e32bc283892112b2088410e835d01620602028ce551936361469b82010c2a3a7c0c18051195e218c24b8b6708663aac2fe858f08b60e341c885390aae08844da8671147a0edc22186430cb6058c292851684b70d847258201025238fc72a83af0c2a3a7c11089b505620cd42f780911d8218e47558433132a39841c2868f04b6028c0b1844285970ebc377401d80e62c1c56186ed16061bec71b83a910ba17941d78f191a461dcc1ac8afd1b5e18547258f851eae3a7c57d8cb10596007416180ab08f624840858c9b1e5e02dc1b785bb064e0c3430a83af15f611ec05580b716062a6c1618a7510ba1fc433d86790d2a248c0008ad7039e194c1c38188861b11144e6812f07de2a5c7648e3f0b1605c472a823d1d1210cc2a5423d9c9639544ca8539147900760c183af15fa185457d8763058602ac23d89210fe212043298b2905e6041411e801d091907be57e803f08c21c440c183af0c2a08841e0809105620d7433b89d509721a3450b80fd06821ddc208823500b207ba181c92106050b9e2ef8afa82e33c647258e9f1c7e1b4472a8eab070217f44ca860302e108d657e819f08ea19242ba82350c890b2e1d786ef15f50a9e78c86031c7e395474f859508663aac23f81719e32) (q (ReplayFast.packedGroup 6 0x2ac10882c312422c1c109879b131e19f4253402d9d92092c7ab81e50a5206fc744822d1c6e326c5838aff16022c0c5828afb005213bc56789cf02d217ac103836714ea11cc245879b05d6201c3f785f5154e2aac4da8213075e11ec4908573005a067426c83f506621132016cf1b1ae207846bc832901961b341008cb11a6e15ec27e84f91b5e0c9c691826907de0c1472083ed0b163a7c39282a709321dec09782991e5e20fc4818619131e2c1c2f58169005a251433f8879079a066422d8e4a83333a7c78d8b070b3212dc0328a310c720664312424b960e14a40b48aff16022bec01484ef042624844c789b5075e15cc0d0829d0c7a25142be858d0bba25220f2cb0715fe14a40f28afb02d217ac2b984e505ca248433b898f05fe060426c8081062a0b0c43741e58a5206fc582892915fe2bec5818b0112422c1c2b98169115e2b344e78b55049617ac0c284e5040e0b9417587ff0a6a0fe433a84d903020b0c0f2818f139e201c4ae802905fe1a2c5778669086e020a0f2c86f03c9154631e81a9048114a657e8b01160614a458388d48a53273c114855b070600a2253cafb08f60b9417584d9046e129a150c539054220ba116cb0311822d3c58388d4840b15cc0b48637160a0bbc2ff81f50eb6081420784130caa14a4291822c86f32c1417783788a27144c42641278b22049a29dc7110a75152e3b889f08a7721dc3404531901a150a295c63d0952176211eca75136e08f21c3cafb058602ac0b283870c09123e0b2883483f305a40fc848e82c30ca46b880cb1a420a543668d7915fa13f45658161102606ea292c61b0ce1146628c856904150ace43b88c6845b0acc116865b1201148e580880710ee078a290cc9b065234dc1ac451592ae178a287cd711a4206ec1b888bc8a130a0459244159b0a116c13284c108850bb658283990bfe269c1768188810f35c44ca877b0aae021c2f143d99d4e14e435b408f960a17fc047841507320f62282c443105e0a6c59244ef90be2992238c03d07ea191a098cf431e8a11c44c48531026213ba069c0d101a6263c43e45018e3a233227ecd711476133a25acb9902cf2c1c0b384b5040d123e29a848e89f3032c14544eb88aa21343fb8b2485ab3c6c58386d11c7e1b0c72a883f05aa240c7918619104a09d4753826f1d2609144ca859d0a7226a21bcc45906f100b65838afd02d200b2099cb07148a13ac09983d089e3021c13244ef82662c4a132cc9b15f632bc13244e7875e034c068882889c7326c28444e19ae2109c04a85790a4503a6074818a89ab392c58189cd11ba13c42bc88bc88fb2c1c2b981690fba3cbc11085eb1e360e7c361883f05aa240c7918619104a09d4753826f1d260914744859d037e0bbc7a7825309c63d14435847c83fb185411085eb075e1752027c9b5160e17ac22c82ef169a20ac4058385009e07f2267c3711595131e74f8e931d4e20945758427012a1664043843e86930e141a4435f8b2a3a4a0afc35f02be2444374899d0e8112767598eb513320f2674f8e4b160618941e488a2891f0a0c28b448d87523d2a240c3851055094e7a1888f098e0a14129447f826a0c12232c80507a50996399826485f33c9417c443f9c962c0c2c4826488330ea4173441188f22522205c23b16090e964128aeb084e259c2cc4379960a0e941bc433b9d4e0cea1ffc61913d10fce57d847b0c610eae1d5847487c7240c19bcf57066d0d0e41f882512060d0a130c9031e9e16742fd88250c063c8c1818f37099d08ce5138a2504c208ca0ccc41d03320b221e4c4270f310d661ac829484c31bcc13043c79eae16721c5cf4f08710d0e7918f4f1e6e212412d834280e30e2c038439f87e602dc1f188328703209430c858485ab3c6c16a8b0686bb0ee42904315960e15cc18a4335836a13e216ac2d50dbe1674122833504dd0d6638f8b9486a309141374343848a040a10ecea702221ada085c10b0e3e087219bc2751e9e0cdc081433b91760b5219bc59d04890cd61b1831d8c320b9c1968f2e86373c8c16a43179c962c0c2f68aa507c90aee15c8ebf05750c363138f4c8607127430b42f9893a3cf2173c7d70c2d0b563eb8f3c85973ab476142a79d5617f2152ceab1d850a2e1ac85ba84eb3e14311425b9f0a168a122cf850b4105be1bb816e847f004c16a4061802e0c5a02ac05500be01820b2c01102c907d60fa8b0480c7018c582423d90f213f211ac31d160908a62b58b00844b1c5c36e420788ca2c1a0fec21f040d06ee0dd8350834708940d140f581ea08fa079c8cb01e506ee14a833a809b06ec114804d0c7a07f2026c1bb003a126c0268b070c2a08844fe41fd803a14ec581820314ea0ddc0fe8a01046907f60fe87f90ab508d6230804d160e2bf42b9803f0686097c00e8b0304060abc59d41cf90ee1c440e7422985962bea0ddc04d01662c1a026c01d009a08a45818a7503760b2c57d42318c72113a114c01d160608a40648afb040608c44648b3a84632c0c0268a75133d08a658182291192232c59d8b0514122bea114cb03009a29d44cf421d851626920fec85b15a10746020834482ab0d6c2fd404d8c7a013425e84bf05e21c2a026c04d0d9e2bec00e8b03115e29d40778b0313660c6a026c6cf15f60074230815515862c0c4d981fd03422ebc01f8565068a03bc1018a750056) (ReplayFast.packedGroup 6 0x2de0168b070bd618542af4063805a2c1c57d83af00c5021e58381690bd61f8c25a879a80e32bfc0178afb15fa084c583857302d217ac4da8921010e2e1431c80b7094619dc28e82070302136404083150c8600f402586470556146c0998070816f2bfc0178afb16062c1c57e81691242021c31e8b85042615cc53a80b702ba0b0c0c084d90102029418882f506ae129c43781850a0213a205bca7515fa2c044908093160e076405b89d5072e0f4c51f40b795b229d44578b0715fa05a42f5879b04be0bac15785410e2e11c41fa81671571024e5838573160a0de41778536810f00b457d8b07075e018a017c221005d01e64908baa80a72c0438884ee805f2c1c01685eb005e128c308855e805f06645c2835719360ca46b884f9005a066431e8b0315fe2c1c53a8b01063238dc6d78327019601e403489cd07ca0dc46c281391a6e0d646bc8d8d117a38fc1f6858b10be1c44135887b10e6014c09387331eae18e45c28f2f0bd63c6c0a581231d92057c0438139160626cc02984ab115e2c1c580885f005a066457f871104d621cc43d81270c7a048c0af8a751d921b9464d83291ae213e418c8e371b5e0c9c065807900d227341f283711b0a34dc1ac8d791b1a22f471f83ed0b1606d43998f570c6618e45c28f2f0bd63c6c57180b7095e12c40da8a750ea223b4331847b09b2066c140828705120e1406e86fd0086030c39f881b109a07541758093147a085c105883503be00ba05bc4e3014e1a8c24c811f016e17ec301860f04ea09bc122859d1e9e240c41f88c31d263a24177845910d60d2c3508a3d07122dac0cd40879d3e045c57182c90c0612c4257860f04ea09bc122859d1e9e240c41f86c3025e1c94744804f0d3a34840434139805a066457f8b0700f22e1409c8357160600b40cc863d15fe2c1c53a86e5063201e43198639170a059209ccafb0bd6185457187c9095e012c09c416595f60b0c2f5867d11da198c4ac80ab15c606141428281050e0e140b284af119a20d4253813909b221bc1a581d303ce1c742894199805a2434583412394b611d203cc053005a2bfc5838b01160629d479785eb1e36326c1948d7109f2032c03c863d1eae0c646d784ef1c6e0c9c764871103661c5c38a8afb06ee34dc0a584750ab60d6452d895d10061c1c6bc86cd1d3e1f9c08287d30f96273423d8a0910e221e46908d4b07ca200474482c90ae214441ad85f90c060b547254079805a2c1c58085eb160601e43888877032e20641d788c9117101e65838afb075e018e2f585d1096212bc5304053805a2bfc5838b0110be2c0c53a8b0507460d4c0298319024601e4388826b036a0d5c0314079805a2c1c57f8b0100a62c141bc819880c72c1c58283a308b2018c372886b00f22d140c485b70679066657d833912b2123a091cb0506a60e8c22c83790bd6102c487883d004e0eaa029cb0509de1c440d98a0915f500b60168aff00a62c1c0918afd045a15cc5808711075a060c30d819905662c020ccc1b904460fe410f819f006e06640e380a30cce09ca0dcc61b03062c1c29289dd033202a40dc8277058a2bf458381790ae605a42f584a3136a29143ac838508aa00f4339419995fa05e41d6857314be19940c482eb1359048e57f802d160e2c0c0298b010e2207942a840a7993632bc27184a0810f0dc46c28d71193632bc47483471166047a032c3711b0a35c414f83471166021a029caff014e0664580802d0e22080458180531d9208b471b8c9b065235c427c80cb00d2175c1b88d851e5e3c6c583822111aa18546d785211eae27346bc83e51b1a22f471f83ed0b16079469181231d3e045c3018d3700ca15c42e185e3037e1264744877b1d2604bc753883f1206392c0fc810901f6064c1d38415070107e65838aff045a00b4053819916062c0438888d503ca014c09180650b863c6c7978ec91c6e0dc46d78d851ae214846bc8d8d117a38fc64d8329019601a44e683ed0402348c4e78d370ae2178c24c877b025e20fc48181bf1d1205a42f5820709f2175c1f2858b022e180c74f8f5714ea1ccc0ea8caf04ca166426383c907fd075630a822111da0c2440e818513da2872032cb03005a2bfc053819916021c4458388d51a6e3c6c0298ec919360ca46b880cb00d236bc4e6822d1c6e13e42eb83e506e236142908d791b1a22f471f83ed0b16079409181170c063a7c6918f570c2a0ebc0ae8221042617ac1008f2f0e66176c5308caf11d2178c24c877b073e04bc41f89030c32282c74a84b700ca075475383ff1d12064c1b082611c96262429c88a283ab3cbc78d8b07096e01947918e890dbe3cdc12981d48247185411080450e222c1c2b9816914ea273c4578acd063e048c5aa8975030a07e433884a509d20bac3ff8189007a2d4432388cb06461b020f2c9cf070608a42ad4199805a2c0c57e819714ea273c58388d5147e2324580871110be0c8c2a141278e22217c183411f9ae226543bd8557021e145208dc53309d1029e396802c80a708b458180a702362c1c582845900a60b7208dcb05160e0e644e786e500f1029e58389cf0dc901e65828459160e0bbc2ff8078805b14a457d802d160e0ebc10985c30962261a016c52915fe00b458383ad15f611ec49081690bd626d433b898f024e081c2bf84d9046e029c08d811e805b2bfc294802d15f6))) (q (ReplayFast.packedGroup 6 0x2c0c1038209154a1b6a19dce4b1606259417a411b8236092a19acf2f053d0c9e30a896d0d4d0c1e18383348613180c19342af86c2209408d8309049a3c6c24682ae861b2c1c78c83a90619092e17c8b071e320ea420c824a867314e44e5844285671adc19d8252853320fc75382cd104a09a614c8269160d092e129824b05650cde2e2815284d33c6c1344335960e2b0c0624275863609d2198c31b06060cda0fcc1f9116e084a196ce4b16063a245828a99151e3acc213849f0b310c9e361883f053d0c7e213809509e216620b8cb0319360c640b886b6863b0c5c084831484d30c6c18e823304d209ba18cce4b06bd0c5e7448b05104a27ec18a42ab9e5e0aaa18ace4b074a2c0a134c24504a609a41968f2f0da90a7e5838f1907520a7a183c869060d0c4641f80a912060c3636a8f4b055d0c161b088250daa3a7c368859902561894547830d06090c261b088250daa3a7c745811b0da21664186812b151e0c1648182af8c3209a415742f58e862a940f742eb83ce2a940f542858e861adc150809305090b56481890d1e3109de30788c304ed0b161b081f883970e1422c87d10e9615d40e582bf876e0e1448542b3845a3d2c11b826e855f08dc116826e85570934134822d020608dc1d48f4a854f3d2c13242a186c2055214fc60f07c50a16301883f05090a2e57f8d3705150a664fc8619046609bc12283a904a509de119883f04ee09ba145c2010e1d0a2675382cb107e26ec142c90305070b9c12d825306a109e64818619046609bc122825304d21b5c4cd86d484ef240c13ac253048908fe008801508ed0036006823e84e70ca41ac8afe82872bfc0db81428387070c792849484d33d441e342659ea210e212dcf4f04b509867a7836284a73d3c1e3424d9e4a3cda125cf230c5108e672083ec846f3d5c4b742339eae09d2116cf570b3d087e55a82a684271084153420b86b60a9a104cab50bf1081e21085f8840b2ad42fd41f9884217ea0f7c951086507ae4a88e9483cf265474a41e5856a150a0efc23315f501c60388b0483af11c457e41c788c224ea097c1c7025d05be40b816e83ab0acc58041d38a762bea0e7c5311601071e085843c837f0acc57d40059ae2326c1948caf15f61ccc085836f1a6e15ec21e842f15fe2c0c1458161037236c40e7853b0009066658081d9033106e6154831682c327340f98316800b13f45a48201000a0582030c92100c2012649080490301066e58084ef0eaa099a0cccb01136621dc37f8711136209ac07886b102d61cac3b641979242065c2e080490c91065e2438061131d03a60748b048103217c3888197102e2e2a025cafd15fe248433b8b0700f2084c25185eb02d2157c26c8181040e020427a84fb07a2012c19a81ea82f716041c7851882cf0b843b286e2822f257c25d81168297392c0a58b0282cb2ec419040718112087c038415f87a608920a5c1ef087d04e657e88690d2d042e0858afe811f2bf40b48573160a17fc17783ad06f211640fa808f14be2ec432682050cca05ea09bc7b315b228ac53a89bd0e01047e57f8d37023d04c65838f1907522cba095ce9f06c21b0a08ecafb06d604ac15f8131023904ce64d8afb195e1ccc1a340a79a6e2bfc57d8733014d04be26682010a1d047e100848482373a7c248411792be12e44ed408782ee021a06ec5570541031e6588afb169211fa061c54b15f5030646085a88173280410440b793622c02054c5a71669024e1b088c2810f058c48f407193060f6c57383d680cb137c57d4063937a29d409b404f9456256a017c019025d00b61108aff005a00bc581806301ba2e1431c863d1eae2c1c0438a7515fa36bc4da8733042615cc0b48d230bd6326c30a8ae306ae3b240328b0300c62bfc016802f160e021c3ee8a7501ba18f45c2863900e217ac5718ec906ae18547ab8d711936348c14a8d790652032c366845f09f20aa457e8daf06e236146c688bd07de3cbc1098f1b0956024c52f84d1015238dc027868f1c7e3a24142828305120fb42c586bd0886030c2fd888f0c06183c13a826f048a16747a78903107e230c74989951caa392a049c6150c722e145838afd136a15cc0b485eb0cca024c5ac8671023e02a434783b705d6031c274852701721fdc237840c8127185458389b50ae605a42f58a3d05d6031c13c809309d2233429380c1030a13ac17a811b106901960998a5f09a202dc054868f05060e14032803d0c8e0d1411c843b0a3d019678d8d71052a35e419480cb0d9a117c1b88d851b1a22f471b84f905520fbc71f83ed0b16045c3018e9f0c2a1f2404b8caf00ca11f2099c6150c722e145838afd0ae605a4332813301521a3c4bd8287088211bc28f82390f0d04ce30a8b0715fa15cc332812f0c722e144da81690bd620d408f80370cfa28f428682eb018e09e42748883017211bc204412f804219c45ac83f0823f2c1c57e8573106a00dc28681d70c861bdc175843b076213a208dc03706990376583802d1219024e58382eb0235021e57f8b03005e018c580871115fa2c1c43b8a7508e2024c043863d03c609344018464816f10dc21584310b0d021e38883f5010d024e016890d160d01c657e89b504262c1c2b983790126155452f82a280c700bc57e8aff15f601e457d802f15fa084c57f8b0700e2248403180b7096216dc26c8237070d) (q (ReplayFast.packedGroup 6 0x203403740038016088464d83291ae2032c03484f91c6e175c7448b0515fe0dc46c2802d137a0ea474f8615075e00bc02b82c30f921efc07588ed0982141c00185391b5e061410d89cd07ca2c0c53a806b001600b45828aad008a26f453a8a1d0f4a0db44f087d080d7287451583a7161201ac26e8d23052a1ad445e81471c95015e7448e9f1c6e326c194800b1ae2032c03484f90bae0dc46c28caf15f61ccc08586b515960f9405388b10e4a082c69b80571d922bfc01689bd07522c0c53a80fb09ba36bc57e8d230172282c19b85a70b320a940588aeb025103ee71b800b1ae2361464d8caf15f61ccc08586b506e2029c4588e4b0db63a2474f8329019601a427c85d715960f94392820b1a6e138c02b8b010e220ebc30a82211d922c1457f802d07521a0c1978843121a179c78c860302963a2474f820b1d92002c110890d1e32180c1218e4b0db62bfc30a802f160a361401683a901f636bc7598eb509c2266419b8ea7054a0cb418a833082972bf4690885f024e1e9c06283a706ea1b0c03c844f107e3cbc23c82e7030608cc4ee8daf020620bc4a4814b048a1adc10785a704a60aec18d41479d92237454086c3107e0b344a3812080d701ac1214129859a048613483031e5e08cc3ee826f1e3209d207dcf190416180c3618079107e3cbc17384f30466021c08184430566091202bcaff044218540178ec9024216c431986391b5e3a7c7448e3700160dc464d83291ae2032c0348d85195e2bec399810b0d6a2b2c05388b10e4a1a8c19b8ea7054a13e42eb83e5041620fc1668d37160a2bfc01683a91606392c0d28afd1a46080407d859915d60c0c08e8eb31d6a025402b89990792092c17c816904a61424116841d04de08dc7a5824d1e5e05ec58b41219c6e3a2474f8c9b0652002c6b880cb00d213e42eb83711b0a32bc57d873302161ad456583e5014e22c4392820b1a6e0ebc7648b0515fe00b458181a515fa348c1008b87066e3a9c152883f059a36bc505859915d603e424e8624823b002c01683a906062bfc1008afb0e6632bc1b88d851ae2326c312824b05f2094c116826f046e3d2c12681c31e5e05e422140fb9c6e282c58181a51a4503e61d4830304960be412082aa81633a7c54c831f151d028607d8b2680972d5c050400b9602002c025871115f606cc504404b95fe2c040588afd1486027c5818b0106fa1fec3fc815f009502c6058800b15fe2c0c58084591486012c04f86c51196215431f404b9602217402589d116c902c60058b0101620e8c22c852c809729d402540b19602217458389bd160629d4025c543142a28fa009c01301a21ab2005cb010016012c38b885d14c9012e0588b01160a002c0ec804b15fa0c3c1bb855b1605012e58080b100162c0c53a8aff01f22bec490811d160e2c140ec83770fe2126c42e8121147e0f4c187804b12b904861dd83b905fe20d452f817d12d5047658281d90cf20d2c1e98b028173361457e8d230402125a03ccf1902aa0c22005cb0314ea01e4465800b170a0d5c51f400b816201e458188cb16022c1438b8aff0936217400580b906a62bfc03c800b01622c04078816681732bf4112809f02422432005c0b100f2080c6588b01160a1a6471b8b031196063469b800b19360ca413984451b5e27340dc8aff06a629d47258d85093612ac7448ec9160e3c6409c846d0402348c2b881290da21b6c0aa81710c06230c41f829f1e5e060c0fb86490f2901e66d78d3715fe0d4c5818a7501622c04582849b09563a2405c892d12560b841bb862d00f2051c5838f1b02ba18e43198a01023a1aec3cf411d8e2232c40d98ec915fa348c100847b0a5a02ac1ac8455023a3cbc13b415d960229bc03c4147960202c458280b905c2249c46883530d76190203cc079160202c45828353017224ac17083770d761e7a03ccafd15fe0d4c58080b1160a2c0c05c892b14ea22bc0a3837700f20c9a0a3c92b031502e61a98b03160208ac38a837705262c14581835315fe051c11581731e362c1c580871506ee1c4465881b30c6618e45c28d370162126c2558e891b5e3b241008921017205740f4862d08f614b40558455023a0d6479782771a461aec3cf41e9960202c43b28001030203bc0f4429395fa156c35d879e84ef326c1948273088a27347258e3711ba002c0dc8b031b0a15c409482930db605540b8860304ed0d660ae81f70afd05ce5808a750e2a0ddc0b980b100561d9435d864084572c04581822b0ff21fec1bb855a84572c0442e854283d3185458188af14ea063c115837707a61a9c4b8854e82e71fe40f44147828e0d641a94167960629d4582849b06b6063c06883d306bd051e5808a6f160202c4583835315fe0b0c1d78b03160a1bb442e8147160a00ac4688ac3127211ac11081730c5a059a0a3c14708c624e21afcb03115e0574356834101de153a1adc92114c50d66273835486a72c040588b0315f629d457f835301de0b021a9cafb1606080c4648b3a83172174015818711a2151411081b503150d2e33c81db83b6061a0c5c6151701059e5828ac30dda21741708167030e213c056822f03161ea452c40b19602007457f406b815602c4035898685331adc3618298867b0b341344073998e33143c2807314ea26f40738b7f12c6277c10d861d0e0908262ab85390b26065419042079c96) (ReplayFast.packedGroup 6 0x14c00140b19606080c0158186800b02c457e811f1d92002c6b88c9b15f61ccc6578d2303760ca4065810b0d9a133c725800316062dbc54b8005005a04dc39d816d14ea26f41d48abd1c6e1b6c3a18205016e2c1474580f90d6e36bc78c80930516180c41f845b05ce02a4119831b04a60d42058c0b115f62c0c075c00b005a295c00189bd16020d9404080f706f502c6764811b19362bec3998caf001635c469181bb15fa3a7c0588f2f0652032c08586cd005a26f41d484f91606392c53a8abd099e38dc0dc88dd1b5e2dbc14580eb0676084c08e85ef06c204ac41f82cd02523c64173823304de0914129831b104a3a9c175845b088608842c14129969a1b8208ec00b1ae2326c57d8733195e06ec19480cb02161b342678e4b11ba0cec74f802d07523a2418c8ea700d60b2c41f82cd0241046e57d811b0e222c0208dc0030a462bea087cb0506c23a2c74f8b031c960c640608ea71c6e209422d811a8163000c57d8053160602c4087800b19362bec3998caf1ae2348c0dd8afd00060ca4065810b0d9a00b427c81370e762dbc4f5828d05520fbc08e811f0df638dc0f88daf05161714745800b005a0ea407c8f191d920a1208fc003037e2c0208ec00315f6002c016802b0331043e58280b795f6000c005802d1606080c01580b681f311642b9886b05d903ae64d8d23001632bc57d873316de2bf4145896481733a9c165883f059a09a413c8097904a3c640eb80968163002c01680b114ae2c0c53a8afb000626f45808a4911920202058c00b1ae22bfc57e8c9b1a4623a419480cb195e2bec399810b0d9a06ec2678e4b160600b40608e3711ba13e40dc8e9f00060ea47648b011b5e1c440e9812f05161b6c19d82130162107c05383610bde1164095883f059a183c1348233104a09bc753824503d6094c22d8903064a0ce2058ce4b11ba0cec1d78e9f160a3a2c2f7845902560c641048165107e3a9c22d81d7059a3c6418240a79d120c6475382cb00d6029a047ca8100f1015e74f8361040d000e005802d000626f41338b028007002c01680030df62c0a024cec9012620fc74f8361043e02e2001cafd00ae2bfc001808f136a0e8c2f7822108b22564331832f009218e41718480811f2c0c57f8afd00ae000c0478afd160200a402280ea811f26d41d182210586116430a89590cc60f741f8804914fe00f417186390691015e581800b15fa000c6b88d851936348c14a86b506e204cc4588e370652032c0348acb00ae3a2c3928afb0e6632bc27c82a907ca3b2401683a9023a000c0058d711b0a326c69182950d6a0dc409988b11c6e0ca406580691596015c745872515fe2bf40588daf0d460cdc04984f905520f941508ec9107e0b346578afb0e662c043888a0b015234dc4d985ef0746080422c836107ba043c04786250572392a047c00b15fe2bf400183a316021c4401689bd049603e4047857302d2170c0de8b54823b36bc35183370542024c41f82cd0242282c054410f8a72082451e81b50d5102c6725800b1ae2361464d8d23052a1ad41b88133116238dc19480cb00d22b2c02b8e8b0e4a000c09584f905520f9474f820b1d9220fc166845907460f740058d711b0a326c69182950d6a0dc409988b10db6000c1b0822115fa17bc2c18aff16022bec3888733195e080476480eb152a193c51e85390d6e3a9c6d788251a6e0a5c08e405780ae047c005822115fa000c2f785831c6e002c1b88c9b065235c406580691b0a348c14a86b5159604cc45881f11b5e1a8c2e281ef09f20aa41f281f90956392c581800b06e2326c1948d71019601a46c28d23052a1ad45658133116207c40018daf0d4617140f78aff15fa2c0457d87110e6632bc1008ec9005a0ea469b8a0b03d6024c087883f0c3e02c2087cafb1366398c088810f0886122437a405796022bec02b811f80162bf40018e3706e2326c1948d71019601a46c28d23052a1ad45658133116207c457d8733195e13e415483e51d9200b41d48e9f06c2047c0228afd16022bec38880eb1605047e6d786a30b8a07bc0fc812b107e0b3409088251d4e282c0f540eb801626d400183a3160211640168b5111962324191864f0d8203ac0e58479046103ae2f782210ece296432f8983020a13b2001c003001600b437d8b02814f20fc19e406b9d120c72001ce371d122c1400184ab00d6029c07540fb993634dc13940eb99360ca40058d71019601a427c85d71b0a0dc457f80eb07ca36bc01689bd1606099c69182950d6a22f439281551c961b6c57e82c304423b241d486150cfa00bc22186b7118620fc1668121104a169c22d811f0d4503ae6d789cc814f01ac0018e37014d02e675380b1859a209409040a7960629d464d8329001635c4065806909f2175c1b88d8515f61ccc657810b0d6a2b2c1f28b0509563b24744802d137a0ea405384dd1b5e2bf469188bd02661c943518155066e230c41f82cd0242209450585a6814f2c0c005802d137a099c57e8aff0402002c110890d1e322c140168b0319360ca46b880cb00d213e42eb83711b0a2bec3998caf02161ad456583e509563b2474489bd0752099c691813311621c940aa86031a6e124c19b88c3107e048441285a71b5e10fa037c38d0722155c29c865b147901ae5828003001600b45808b031136203c406868a80af002c016889b101e)))) (q (q (ReplayFast.packedGroup 6 0x18942cc8d37087d002e04a853d07e20edc357877102261a3a002cafd136a000c0d085650b4a0ebc31e829d0b1a15f4002800b000618f41d78687000618f42d28afd0aca068414e858d0afa0754002400b95f61a9449c8b0508aa001c20f8333067e07240fd8606800b2bf44da83af0c2a0844110832b0bc225240fd82bd0502072451e868f006e0b7c49f400380c2392c581800b005a2c0437d8e371ae201240318a7f01f600145a38daf137a29d426e8d231936000c69b8571007a1b6c19480cb0d9a273446e816115fe2bf44908163003e008c32186330c723b241d48a09032e0344797801b00ba274c1638e8b030a28b428b829b01ba0a1478c82ef132d006e002804900c62bfc23d83a30036012a030c063001635c464d832901962c040248a7f01f636bc36681611c962c0c01686fb1c6e00145a389bd14ea137469180031a6e15c401e86db139a237420f8e8b0da20b1457f8afd02c600a400f85231962170c2e486330c720e8c22c85ef1d9206540308f2f01ce122c1458153012620fc166807313a6061433a869d0cb20fac1cd40739d161b6c0a983611d92002c74f8ea7104a27e418682af03ea116c209850480c72c0c5808aff000a012400d8073075e11ec025c221058618540558177039901265818afb01d6002c0018b0115f61c4457e80050a46012c0ca8b0303a6164c725802d0df638dc64d83291ae213e40658733195e042c36685d70bda2d1c69188e90376133c6d7803d152e1b6c3a182c510ee3b241d4836100920a2c02e806308b63a2c09482eb0b4e02a478c809315320c6c3018282811f297c3f540498e86002c01686fb1c6e326c1948d7109f2032c08586cd0bae17b46d783a90516116c175804880972bec58180eb16022c140028afd1a4602dc0ca80031606074c2c98e891c96002c01686fb1c6e35c464d8afb0e6632bc0858b471b5e23a401e86db0d6e0ca406586cd0376133c3688e9f1d4e0b2c58284f90bae17b454b81f91d9220fc166841f07520a2c18b8120807b1c242ac40058006002c016800503362c0a002cc9b0652002c6b880cb1a460a543668005016a023c6d789cd160229fc01e8afd1d92000c01689bd07522c0c7258aff02c204dc060805d04021cec69b8e371d16012c2b888dd1e321c2435c86db050a065c797405d80060764005802d00560172047c03d16062c04039c00b005a000c582802b03b2017653a8ad9137a291c51f88cb07a6046c0b7403d8c2a00f40018b03016a0ebc005802d000a2bfc57e808f032e01cc7978b0108b214b45048c9b065235c40658d23052a1b346d789cd1c961bec71b88dd02c2080469b85710e121ae402b86db14ea11ec76489bd07522c8402e8743025620fc166860f012e08cc0f3826f08b6091414582531962240c0868f19080e0bbc2b9873c807b002c0168b03137a00f423a40979d3e3a9c165883f0512025c134403d9d3e002c6b88c9b0652032c05a8daf1a460a5436681611d122bf457f8201000600b45818d370ae21c2437d8e3709aa082c5828e4b0d721b6c76489bd0aea0264005802d149a294c2ba8e9f1ae2326c19480cb016a00146d78d23052a1b340b08e8915fa2bfc100800316022c0c69b85710e121bec71b84d504162c1472586b90db629d41d7847b1d9226f430e8ac915aa0e5401e8f2f014e0a2c658871100ba1adc05c40998132184401e40999d3e3cbc02787a10e760a6202ec1110886064c0bf805c807b2bfc05a83af15fa00140638401044e085c04c82fd0a16174c12382490312190c01e81c4818f001457e8aff124219dc23d80ab05b1023e64d8329001635c40658d23052a1b3405a80051b5e27347258b01005a2c0c37d8e3711ba2bf457f892114ea05841d7847b1d3e3b2400189bd13ee1a941aa811700262c147448f2f018e292446588c9102e03d427f808f009e1e8439d8a8100f2034c41a857305ca08fc4998a2d1121023e30e8ac915aa0cfc41a8f2f14ea3a7c4de83cd011e2a04512807908ae2afc3d0815911c6120a07acb0110e221642a240c79e5e2c041d789f719360ca40058d7101961b346d789cd1c9600b458186fb1c6e23740b08e9f000626f4063800b005a29345298c9b065235c406586cd1b5e27347258b0116061bec71b88dd02c2000c30e8ac915aa0cfc41a808f10e221644108544818f013c3d0873b150201e406989e503ba08fa047ce9f05920f3404740b5816a000c580885f100e1b4a05ac0f700062b3c005802d137a2c0c53a80b5126e1a2c3e8811b01e902d664d8329001635c40658d23052a1b346d789cd1c962c040168b03018238dc46e8003000a03dc0878b0507462bf42f784591272172458f844302c204dc0b68e8b15fe080469b85710e121354102812d0052170c76483a91762059407c86431e32180c06388af00062bfc5808b0508b20dfc4d988cf016a105c1cd869c818f32c4063812f066e116c049831100c23cba08dc7b50959012e372804a80c319dc030410f8006002c0168929155a1f1c58040f7800a03dc5828a0908b20e645d885ef0642000c57f800b0366075c78c81350a722bf41008d3719360ca46b880cb1a460a543668daf139a13e410a8e8b160a3b24016811b1962031c1b9823907de015c5408603025620fc087411b83aa000a07bc00b005a2ab4001804504f62c02002c00515f6) (q (ReplayFast.packedGroup 6 0x2c04022827b111a0684230809715f61874506868f05ae028c51c802507fa1f3c27b409f91021ac4465830a81332c0c12b8088812f001431e84610895025600284bd097e172c2d64093800a2c141d1863d150e12f425f898c811323545834083877629a203dc3b516e901d61db82b1172221d2039c63d07822bda038c5630a9901ae3bb80fc800b18f4002402d94ae00b2032cb0505a22aea031cb050bee095406f83da80af02f411a403588c2060401a80ba809f0d94032404d942226f422b40438d9a0582005c00b000d00b657e82b10aea2ccc322402781920492012cafd056200fc2b280750986072200dcafd1626220c2b681c880272c1422e823480170134580400595fe002c5808029000a001c016800306262bf41c180271605002e0018ad3000b2bfc0018b01000e00b4002801300362c0c0128acd137e002c4908a7504ba0a4442981851456068c17f8007005a2ab40228005159a2c0c001800911022d2c49c80f308d603a2005c007005a2c0458180250052002c57e4025803608845cd8002803700140098b01000e00b457d801b1136203440780b080372c0c003802d1b5e326c1948d7101962bec3998caf02161b344e681f3000a004c2558f2f16020ea400d8d851d920dc411086b5117a0fbc0218e890da2055402b83af002608840278b0115f6001c016871100061c6419785f10049015e57e8d23040223a42f18319006e20fc16682d50c1e015c1d78e89000e0dc457d8733195e3cbc6d78d711936013c78c86d5104a169c69b843e809f000c2f5852a808718bc001401b800a2bec4d98711000e00b456c81d9018606ac0e986b10cda013c4b188eb05f5004e0218b0508b22c0c5808007005a2c1400985ef0442002c57e85830035010e001862f1609004e0d9823a800f001c0d980030d66001c57d87111601001e5808aff00f62c140018005000e12cc24d80130086004c5818a750006001c1898afd00f62c1431e8005115e06bc3f8830f07a601ac58382cf00e2153c1128341106e00040d3404383061e52009c00516062bec4d98003000e0c4c57e84b300f62c1431e8063013e01c4354830103520c1a003c007160e235400140078006010c002807b160a2c0c0158a75158603bc31e885d115e018c57d892100e6153c1a08013079e0a74003825f068225841d7845280e7232c56f4063960629d400280730581010e03d8b051606001401589bd14ea2b0c07786ed000618f442e8afd02721eac52b88d1102a0bcc281814902a2010c224883100c608bc0a782c3030e15841108a59032224e4052835c80c7001457d89b300c501ee57f80051606000c1d1863d08b221fc5a58afb115e03bc53a854f00e7217458180050406232456f40719602217404f854480d7001409c81da80c7001408480a080af096c153805680c304ac025405d9602013457f4057848a09ba025c6db1d3e012c0808e9f1d122c1436182a507b214f2025ce890e4a1b6c7448b050d860a9410e83a680932a0c01e403791860ecc165402794ea197411483d2803b3a2418c8ea700d5006e0018afd034215942d28b05073a17bc1ee80710c860a8c5c4400f94ea039c5c1400580362c040028aff003a00b41d780030c7a27dc007868703fa18bc19784bd160a17c44ed8afb004b049c4ea889f10da217c001853f0f4e031413583fb0ade1ba443d8873133a24141a7898480372c0457f801d00060014581802d075e18f44fb800b94ae250c1be4005875e000c31e801b0d0a3a240018b0115fe0074016863d15fa0c4c005801b19360ca46b884f90196348c14a86cd0402001425e84bf13b623a438484cf037212a478c8f2f0b4a0ea47648e9f06e236bc45e86d10416180c3078daf1d122c1458181d315f61ccc6578f2f005a0ea474f8c9b05160c6475382cb107e240c12d8103048a0e2c7a586d5104a01ac29e8e3702021a7c52a88c111422684169400b8036326c1948b0115fe00746b884f90196348c14a86cd15fa0804001802d000a12f431e84bf13b623a438484cf03722bec3998caf09523c641898f2f0b4a2c0c1d483af13ee3b2474f8d850c2a08843178371068e36bc5828e89117a1a8c0058b090da20c6430186c31d4e183c1a1401b80062c0457f801d005a001425e863d097e276c57d8b0315fa29d44de8313075e27dc00d8459089e0d0415b80030c7a0ebc00d8459089e11bc23c895516022bfc00e802d000a17342d98afd136a06842b285a50a8e00dc0da8a3d00f60ba42698089079e009401381ff11060d343fb80ff15e900de5808aff003a00b4001800509523c6457e83131e5e3b2400d8d711936348c14a8201097a18f425f89db11d21c2419480cb0d9a133c7258b031b5e00f454b85e3067604ac41f890312ca0dc42e685bd005e36141d484f90372015c301860f075e0d842d98afb0e6632bc0d0856514ea26f44fb8e9f1a6e10fc1758ea7104a1b547a5826504c2040c09886251b5e392c5818c9b12e609ac71b80830aae0a5a00dcb0115fe007401680050b7a17340018c9b065235c427c80cb1a460a543668afd040212f431e84bf13b623a438484cf03722bec3998caf09523c641898f2f0b4a2c0c1d483af13ee3b2474f8b051d12107c6c28371068e36bc45e86a30da20c641058ea70c060b2c307883f1206002c41286d51e96099413081030262) (ReplayFast.packedGroup 6 0x2014401802b00b60bc4000816b0e6e09aa010c02f15fd003e00c8aff1d92003a00cc003075e11842238003075e027c003808b007e0ac4230802715f61c4400f822300fe03f402f85e1027a019c09d8b03136a008400c86390b56227400987790aa601b4001803f00a6101457f801b0136297a036c02f15fd007e001803f056211840138afb15fe00bc43b81e2801f027c0038003019e007c744800f0bd60282007c03f056211840138b031b5e32bc6b88e37040200bc036800f00563a7a007ce4b036e032c69b81430d9a273446e80431e5e2c0c2138193002e01e426a8a810e120444541800f1a4501b604b867700d900ae001803f05621184013802b15f5016e158808b02b60da412c85ab00b5007e00f8019099217bc4c882e3013a0bfc03e81808057005c01580a300060ac40458461007e21dc37f8553036606ac358881710ee1092050c003000e022c05040a3800600fc1588461004d015e02b81f8814305a4158824f0f21027e57f8003013e290452a8a5d0e8e2c1a04fc8c116050136110804c805f088430a802e8133155c29c8b22811f0bc450b806b051d0236048846901f9018e57e81631541015e11084350e863a242ab853907d101566c285be802f005c58383d5000500c653a846c802f005c57e8b03137a099a012c9bd04cd005e00b802511822c0a012c025002e29545204025804a002c57f4025960a2c1c2f488d90005005e0018007160a005c0b18888802f2c141ce800700aa000c26b8aff160a132400b85ef011e0ac40488469007e0f6c01282f101fa00c40a240558132001c58280550006132400b82f108cd01560018b05000e02441588017099200fc23485ef0132009402a818915fe190c03186cb160e214453b808f00ae2c0c001803f0aee07244de826680af0bc431c80fd0282023400d81c100ad02661ce8b04811f2bfc001819d033e005c1e081808083000c23483df14bd00d604885ef044210a421683bf008200d407280e1055901f600280cd00f9007600e800480cb03b407883d308d9003e0078b068047008c47d40178022005c03240098012023a009c877002502060408b00805300a400240838106001204bc68d000b001400140958c1e023c1298009801209ba02ecd3715fe002c6b88262800f0174003400980120912014c00900510076004801c8127002419a408f801208ca044c009024101e60048078810b00240ab407b801218ba03bc009083501d60048b9680e700241214071801227ba036c00905b501a600488d2809b0024486404b80120cba022c0090abd010600485d0806b00242e940298c7a0ebc38580cf00e500761d7863d08c2111c0678072802706d41f88afe8013002458080131526203c406855b1605004e009800b15fd004e00480031602004c57f874700520df2009caff0012000c5838013155a2c141d187c308c2246458181a515fa00fc036807b0be20da417880fd00ce2cfc1748643003a058c042808e803b00240018461160e004c5568919160a0e8c3e18b03034a2bf401f806d00f617c41b482f101fa019c06d8009000611840d28afd007e01b403d836905e203f459f8b0505d2062409f89b507462e4c2e4863913ce018c00d889d03621d2c3bf401380262bf40048b07034a2c0a009c04100122c1c4e280451546000c01a809100261df457f8d371b5e2b3c6b8800900060ebc0368b07138a11843a48caf036e032c03489cd04022e540f983711b0a1ad445e83ef04223a7c4da803f1d123c647648b031c961b440d280c10416348c71b86031506012c2f1883f003a0c6c1868f2f142214bc12f827f0ef2195c02681c705e204142d8863901aa2cf2020c009000600d423080e305b900d60208afd136a0ebc01a8013008a002458389c5044201b4001846100e2010457e89b5075e00d40098009160e2714110806d000611842e185b304e2094412a8105050e0a044538779082101c603885b10c72279c12a8385020a229c41540718012000c2308b0715fa111c13880cf019a2bfc1088841136a00244e28aa3159e088430e800308c20fdc23c8b030d1e0e14060882a8083002458381a5160500d60098009160e2714110806d0006118412f8071076a16d41dd8251020a2bb41e188a715fa15d45998369068a0bc401a80fd008201d2038c045160e2714551861d002601c412f8009000617bc2d88461088e182c39c8735079501c612f822100122c1c4e2806d000611841288255020a2bb41e188a715fa15d459989b506d202ec15f86390bb602bc5c9401380122c1c4e2822100da000c2308b050bde0e8c04883db002601c41e28afd0aea295402b40458012000c0228b0501220ef423085ef07b601b45428a910166004c0388afd007e01ec26482f101fa019c06d82e9160e111c2e4898300c60f1403b808d113a15d452a878e80e32c1c52b8221078901b6580806d16020ad401481ce80db01b4407802903c901b6004868b1605015e04885ef056201dc1b4802500da2c7c01f818905e2074407e402580ae0f6a004c00916022bf458180890052295c4a1837c80132bfc002809900ba0ac4110803f08c215941a2863d00e228a404b8afb0112024c5d78095155a01144df8b01053a2c0c004858d05ee0afc47b852f145628b40438393013e02244df8005007e01741588093155a2ebc11088f70a5e))) (q (q (ReplayFast.packedGroup 5 0xc00b80050da21b6c0fc8603012620fc01b80610d6e26cc73185570a721e641d786150c961bbc472801302990046014809f000a38dc02e8d3715fe2c0c0058e89000e35c47258ec9002e36bc57e8d230e8e07841008f1900861b344e688dd00220014230844a802332bc541803d0da21b6c0fc860313b2392c0148b01013e38dc36d8b0300163a243688b0715fe08040038d711d92000c00b8daf012620fc01b806106321adc2f18443058e28b4043400d800a11842258afa80170e8c00286ef15fe2c040058caf15f601ec57f8b01013e29d400280910bde000c22e8f2f00222e8435886af002a21dc01180190e2200343218b07137a00744798046803b26f457d8711007e08f443b8aff14ea2b145248a57005a294c0e4810503be010455f818f115605ba00ccb0100f6005c57e801d00620064583401d995e2bec797801515fa2324040401b95f608f443b8a75137a0d940918abf110a077a00ac07b160229d42f780170746006458389bd003601ec580809f002e006458389bd07523c6471b8daf000e35c402e8d3702861b344e6805503e200140ba83e514ea0e8c264803f111200545418d2309ba07040188b9305c6114200dcafd09ba012a008c07b1602027c71b8daf000e35c402e8d37195e050c36689cd0022348c5418aff15fa080401e81f1000a1d1c58383a91e322bec0488711136a00fc15884c91e5e05d41f285ef0746117400a8877011e0b8c1f08779081e104c0028221009618e4156401580f62bfc100809f000a0ac40038d711c6e17bc76480171b5e178c11080990b8a0bd402b8603012a240c41f803705d6116c725401180f6004403d8b010032005a008c051160d00364928004801700740058005012217bc1d1846100060034012801e801b2bf426482b1007e26d40068011019e24840cf8033131a285c0468afb00c6198402c86390682035c3bb871103121dd426d82e911fa02b400d8221030609f2006c00b000a02442f783a308c20ac401f89b50042005411380cd041a003450b8255011a02b431c834101ae041c2a98afb036a01ac26d818307ce1fdc02c88830b0207b2010c1810c921c4a00fc017160e0066002822100ee000c04f80190c7218cc00285e9000e1524110846901220e8c300801f017e03641c28189074221ac1c784cb055a1824022401f800a17a4003854905de00ec13681890ad2188401a40198746021403484b1095e16dc5c9400f82aa22dc10f400395fe003c57d800301920fca007c019001e014c57e4019805e2bfa007c00f160e17ac050400f804200640078441000e000c01f82b108c2009c57d8711003e088c58183af10ee) (ReplayFast.packedGroup 4 0xdc00a886108b6030471b401580523b2441f83a90111004e0148b0300120ebc03a8051160d00465818a75000e36bc6b88055160600446918aff1a6e080402440119602099c45a899f138e232c574400d995e34dc0a1400993aa08845818029000a027c53a8aff1a6e11840068b850c7218cc2db800903c2050c26e8a3f196232bc58388c90192020c0408835089a108c08a81188013002457d800d170a1bbc00240099c9600a4580809f1c6e36bc0038d7100ba1b344e688dd008600342d78b85000a118469b8aff160608840058e891d92000c00b80091c9600a4580809f1c6e36bc0038d7100ba1b344e688dd008600342d7800508c22c0c53a89d50442002c7448ec90006005c26e8a3f160e3c6c31088c909462b6c79784431502003c3018011012a240c41f80370d6e1b6c040805480132bf4691874704020ac401f8099160e3c6454083a9001e180c00986db0d6e00dc41f82e700120f0412989031e5e12e452f86210d11004e0038d71007a2a0c3778cae8023131401c8988801b0134580802900220034002809f08c201745818a75000e35c46d78b0708da01944648013000a118469b8143089632ba009c0430d9a27341d78447127209c404b83410026015402788f30035004e7258e3711ba3c641108b0300163a2458080291d92)) (q (ReplayFast.packedGroup 2 0x392c0148ec9002e36bc57d8caf036e032c00680430d9a273400886d1152e004c6918aff1a6e08045418a75001e2c040148b0315f6001443b8001100a1c6c37c85450e5e0862000cb01160606b41588003002a100c00088c9157a292452f8575166611843444015960606b4536400f80de178c00783190c06) (ReplayFast.packedGroup 1 0x20ebc0048075160e00a4581805115f900061d780050dde00140038009075e01d478c8b07044201cc319807107822c0c0058e891ae2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000440020000000000800000880640004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000440020000000000800000880640004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000440020000000000800000880640004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 74, 77, 78, 87, 91, 115, 157, 170, 174, 218, 231, 235, 250] 0x4000880040000000000440020000000000800000880640004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
