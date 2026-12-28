import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1a433827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee19c2b847)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd85a9248)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d639c718a3)) (.fork (leaf 0x10a16f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc70881)) (.fork (leaf 0x1a22c448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf05d9256)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19623445883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x120890)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde13c1780f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c63857)) (.fork (leaf 0xe21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x20220438841) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744a815) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf8dea25a)) (leaf 0x1151cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x138840))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb155b2b4)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1298a2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd159b244)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2844e88d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x131832)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c4e899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1d439863) (leaf 0x128649276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x5d03a)) (.fork (leaf 0x13a2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf45e1258)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2344580d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe65c5388)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcd593242)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba16c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1025fd260)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16629c51883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e638c59873)) (.fork (leaf 0x13224444809) (leaf 0x144858))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe0dba372)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x11f88e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1322240c809)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfbdf03de)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb5563234)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xecdd2254)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10760740c)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be3646b8c7)) (.fork (leaf 0xde19c31847) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021f43d875) (leaf 0x1428d4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12581a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021c437831) (leaf 0x126645274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbc5712e0)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x16626c49883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xf25dd256)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a859)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1a233c668cb)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x128820)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcb58f240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2744d81b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227448821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x18622c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdfdb836e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61cc31853) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc3d802fe)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x12620c09803)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfadee25c)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb355f2bc)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xeadce252)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd2d9e33a)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x105e04406)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c5786f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb2362)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da394628a5)) (.fork (leaf 0x1e61d439863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x79072)) (.fork (leaf 0x16a2744c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12d8aa)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2444788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe75c738c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcf597242)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x17a2744d895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1035ff260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12f82e)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e6394718c3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x102145) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023f4768bd)) (.fork (leaf 0x16224446889) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d53a8)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd65a5348)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10960b414)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc34867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x102a03) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd95ab248)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c43786d) (leaf 0x125643484))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba56d236)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5)) (.fork (leaf 0x16625449883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf15db256)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c678c7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19623c45883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ea1d439835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xca58d240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13a2540e815)) (.fork (leaf 0x13e2744d88b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xffdf825e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee35c63857)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822844e891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12622c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc357f23c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12e82c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb255d2b8)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd1d9c336)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2844e81d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x105603262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c69857)) (.fork (leaf 0xde19c23827) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f89d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de39c678af)) (.fork (leaf 0x1021fc3785f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b1360)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61d439863) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1378be))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe6dc638a)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xce595242)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x102dfe260)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19224444809) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12789e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee39c53867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x19222424809)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfcdf225c)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1722d41c835)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x108e0a264)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021fc3d877) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b846))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbd5732e4)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x4f01e)) (.fork (leaf 0x1a62cc49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12c8a8)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678cb)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2744688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe5dc4250)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x103175) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x121812)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee15c1b817)) (.fork (leaf 0x1762744d88b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1308b0)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1c22844e821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x18624c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe05b9370)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61cc29833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xc4d82302)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfb5ef3dc)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb4561234)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e27c4780f) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12a824)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214427849) (leaf 0x123896)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x150870))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x106e06262)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ce19c23827) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844f891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023c4768e9)) (.fork (leaf 0x2022043e841) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61dc39863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf7de825a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc838e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x122894)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2744d81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x103e00260)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11e23445883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc8589310)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722844c889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfedf625e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10116f) (leaf 0x13a844))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16228448889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x124898)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x109e0c416)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x10117b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd8daa248)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d639c71863)) (.fork (leaf 0x10c16f) (leaf 0x125643274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb9d6c236)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023f470881)) (.fork (leaf 0x340580a012223846010) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf0dda256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13623c45883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc2a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc9d8c240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xff5f73ec)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1422744c821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x20220430841) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdf5b724c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39853) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc2d7e23c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2644b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf95eb25a)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb1d5c2b6)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe95cb252)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd1d9c244)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1318b2)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3b86f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11d88a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x6704e)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf4de2258)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe6dc6250)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc39837) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcdd94242)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1025fd3f8)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da394568a5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e634c59873)) (.fork (leaf 0x15224444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12781e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x15222414809)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfc5f13e0)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5d64234)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14224447889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xed5d3254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1328b4)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be3646b857)) (.fork (leaf 0xde19c31827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12589a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021c428831) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbcd722e2)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x87)) (.fork (leaf 0x1a626c49883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12c828)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21b42682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac668cb)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a2444688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1288a0)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcbd9031e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762744d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x130830)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61b435863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822844e821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe05b924c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xc4581300)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfb5ef25c)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d639c728e3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeb5cf252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214427849) (leaf 0x123816)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x106605262)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ce1dc33847) (leaf 0x134838))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844f891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x114a27)) (.fork (leaf 0x2022043f841) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61d439853) (leaf 0x13c848))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc0d7a2f2)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac738e3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc8250)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xee1cc33857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1035ff3fc)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1922a444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xda1341680d)) (.fork (leaf 0x1b22644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfe5f525e)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6394718a3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb7d68236)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeedd63aa)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba15426845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce1a433847) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xba16c2a853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3ac738af)) (.fork (leaf 0x104a07) (leaf 0x142854))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd9dac248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437851) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbbd702de)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x85)) (.fork (leaf 0x16625c49883) (leaf 0x149862))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf1ddc256)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee39c6b8c7)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19626c45883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe45c1380)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcad8e240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xea1541a815)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x102169) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1c22844e891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdfdb824c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61ec39833) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc357f2fc)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12e8ac)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb2d5e2ba)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e23c4580f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea5cd252)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd259d338)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744a88d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x105e04262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844f89d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021fc3783f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb224a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf5de4258)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3ac728e3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe75c7250)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc39857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xced96242)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x102dfe3fa)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ec35863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce31c53867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfcdf23e2)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d6394718a3)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb6d66234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023f4768dd)) (.fork (leaf 0x14224446889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee5d5254)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x151872))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10960b264)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c31847) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf61dc3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbdd742e6)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x5602c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x159eac556))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1da1b42682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe65c5250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39867) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x121892)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d81b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e638c69873)) (.fork (leaf 0x18628c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe0dba24c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c53867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11f80e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfbdf025c)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x139842))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4d62234)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a8a4)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd45a1246)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2744681d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x107607262)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023c4768b1)) (.fork (leaf 0x2022043c841) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12681c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11e80c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf85e925a)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb0d5a2b2)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x129822)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x15a29416825)) (.fork (leaf 0x17a2844e895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x103e003fe)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 20 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21b43584d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13623445883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde14427847) (leaf 0x120810)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22844c889) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfedf63ea)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d639c718c3)) (.fork (leaf 0x10616f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb8d6a236)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a228448889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b8a6)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61cc3585b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4781f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x10a60d264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2692204c30707350f6e1ed8994880f1cec38542db85b6264a202c6c71331100e3218996880312cc4cc43eb8ca61a3a1f4c36f06d607ba1f3c7c1148a1f121f2c885110e07b21f1c7d10f9607c21f0c96513310f7e26e84ae87af20bc1eb43dd864a0c9c0f343db832a20041ebc83303e10f5632988870c650f4e34b8a350d210f3e26f84ae87971d8c1e4c8cb113d0c8e3f187e703d90c8625783230642079a18bc7c3132506564ca87fd032a2002186c311061a079a18ac317062a079a1e2c2e105ce07ba1dfce351c8909fe13f8c7a877b09fc63c43b784fe31da1d8c27f18e90e3e13f8c7284a7094c5cb438584a62e521b6c25317250da61298b9086b3094c5c7425d84ba2e221abc25d170d0d4e12e8b8486a309745c1434f84ba2e02131c26316d50d361318b688693098c5b3433984c62d9219ac26316c50cb60058b5a862709ec582430384f62c0a17ac27b16010bce13d8afe85e303d4571426f84de2b4a177c26f15a109de13b8ac4851709dc561425f956a0a2c12f8aa685a70a2c55142cb930e1912156c767132d0aa64b2877711710a8e1d2839485430c740f3429f88d60a76326869485370a3c16a42998c3618744d242978ec2232c3c74295991a323c148c7790522264a13fcc6f000231c213cc2b300820aea134c98f0cf2287c33b426795b62b74044c5a101122652131cb5f041a2d8212ecb7d0cb22dfa12dcb6d13be2dba129cb8b044e2e32128c5cf132103de5a58b4913b22c7a005c00b168a2cca005c29501ee09ec583826515f209e4574826f15b2096c129825d04c6099c128800b1c863904534400b801629da128c2511509099e1338a8e84c7098c54e425d84ba2ab2129c2531579096e1348aca81ef09ec13280f504de09dc58d8b1d16162c1457a8af715da2b945698ac504fe097c12d8aa5154e2a8454a80f7152509fe55a8ab104fd0a5613d826501ea2cbc5988b1f05262c5c5828af715c62b6c4e28adc85272c7c58489d316150a2e1458a9103ea2a4a145c25b152909fe300898c84f72bec1118afc84cb03d413c8ae681eb09ec13f826504be096c55b8ab915622a945538aa1152a03d4549427f84ee2b1a13dc26f15a909e613c827704d22b2213cc26f15ad09de55f8003158109be5668209159d09a612982651575094e12e825315550976131825d1535098e13382631519099e13382691c8238fc5334269801629d2133c25115050996129825f1551094e12e825315310976131825d1515098e13182651c7e38f45324265801629ca131c2511501097e129825b152d094e12e82531511097612e825f1c7a38ec531425f801629c212ec25114fd096e1298a8704b6097471c8e3714bd09760058a6c84b7094453d425384a6096c71d8e3914c1096e0058a6e84a729f4128c98914f1002e4c28a6a8013002450e800a849b002450d800a8497002450c800a8493002450b800a84530024509800a800f00244fc800a800b00144da8006844f00144d98006844700144d88006800700144d78006800300044d68002841b00044d58002841300044d4800283eb00044d3800283e3262c4c389a083df26244c2899e83db261c4c5899c83cf26144c4899a83c7002c4c1800883c3002c4c0800883bf25e400541dd923e002a0edc78d000d07663c58006834b1e24003419d8f0e001a0cac785000d05b63c1800682d71e04003415d8efe001a0adc77d000d05663bd800682af1d5400141558ea6000a0a9c751000505463a78002829f1d34001414d8e96000a0a3c747001504d633080068263197c003412f8cba001a096c65b000d04ae3188002825318bc00141218b7e001a08ec5bb000d046e2dc8006823316dc00341178b6a001a08ac5b3000d044e2d8800682231634001410f8b12000a086c5870005042e2c280028213160400341078afe001a082c57d000d040e2bc8006820315d400340ff8ae6001a07ec547000503ee2a2800281f3150400140f78a7e000a07ac53d000503ce003853b000903c60038539000903be0038537000903b60038535000903ae0038533000903a600385310009039e001852f00010396001852d0001038e001852b0001038600185290001037600185270001036e00185250001036628b800881af145400440d58a260022061c5110011030628780088177143400440b989e6002205bc4ef001102d624480088163121c00440af87d60022056c3e7001102ae1f1800881530f8400440a787be0022052c3dd0011028e1ed800881430a74002409f8536001204dc2990009025e14b8004812b0a4c002409184ca0002047c2630001022e12d800880f70574002407582b60012039c159000901c60ab800480df0554002406d825e0002034c1290001019e058800480cb02bc0024063815a0012030c0ab0009017e054800480bb029c002405b814a001202cc0a30009015e050800480ab027c002405380ea0002028c0730001013e0388000809701bc000404980da0002022c0690009010e03380048083018c002403180ba0012016c05b000900a602b8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x26521a2c34513290fb611483ec86870d0c4ca4677841201da015c1f50055057e113815e830f061c4c746758302263a035c00300d505f60be898e8ce7060c4c74185830a263a319c20d0c65098600382608cc322844cb465f9146265a32ec8a5132d196e126897a85bb0b744c942d585aa264a32ac9391331194649e89988c9700244bf4645926a2662321c70f1321190644d89968c7f24fc4cc463b9276266231cc937133112c625889988c1318244c6458f8412163a306c60d1319180e301898c8c17182c4c646058c0a2632303c60713191466385899086931c1c4c842f58012146213bc34905ea2d4c07b8b4916962d5430c8b3516722c8c13b8b0904a22c2a17ac2f51665146e698851b1a6518de38489908a53264438f852882ff05fc4c746359332259c36383188c631c742cf85f68c5f2f2c3518bcc853b1a6c14e462d87a6165c34f81f08c57210442389a48c53241c313c8e9149623822f7c5ef15650bd617a8b3c8bb7176c70446258bb6381a133c26715bd175e2eb8aee8c47059c0b482a08c4323fc474461f8072011415a461d9bc624246f2461b99be0ba4670460198361bdc60e45ff9a6220d4699409b8566026c15a45fd861a0ea41cd45f18d5e071c0f8800503dd175662a829318a515266138c291836307460789f7180d13d666f87d319c1122642189a488070e4c4e8839c87bf1cec38343bb91ee16ea1ccc30707310e8648783838aaa23821a5c831105a2692196c3df13310c0e10c821285e30e841dd839c85b311a40b2843c85271cfc4c8427b89122662132c6570d1d098e4c7813d047e05fa12ec383106a265212dc2d91325094e0fa8548827b04f4201898e81eb092c4e6834b09e9002e12d85f104a609741378b7b04c60c0c178800b01ea099413d8b5b16ba0a4c1968b0b1696175456e432d95c62bdc1968b0b16962bb42fe898c865b2c145798b0316322cac5998b4085e30bc4589832d01ee2c9a181c32d01ee0c0c5958b4300162d722f8cb991745096e5db8bb50be22e9412d8ba68be309bc5bb8357070a0d365cc8ba084df0d342f882f5168609bc1818b2c8be32d6417a8b3d16650bd61378b29164e0a4c13bc25f161d09be12f82f11629097e17a85f10bfe09bc13b85ef04bd17fe1338ae08be3175c57845ef931a2ac42b68aae8bdb31840038c628bd7326c0028c9c8bd326346b583d11ad917762ee89971bb223f46ed45dd931e37642278dda8bb7265c70284c51c051766712824d1c4d0c4e71680091c5d0c0e1788b190626175c1328af485e30c0c2ec826705e117662eb8af28473306c11c8c1c8baf2bac04e8aec8b9f2d245a586290c4607c22e0ccd919da33bc66f8ce119a6280c66445bf83e2088c0f745bd8aa619ea2dcc7d50b7116ee4748a4d11c5144e1d783a50a2617da2dcc7db03e116de47b88e68b6b1fac2ca858e8b67265c4c98763114a05ac0ec87be8b63196404e86ed041516a64c685810b8617140f645a38f2623d4473414d932a166c2e287ff029a07b22d0c993121e0fac2d187730b41168e2aa87bc8b430fac0f641098d22165c08481f08b3b265c4508a41114504864c68119024218122ccc7fb132907260e489a28b2f1a3c09686908b270c1417d81ee8b23113c13c414389ce050c2c6c0710a7b024c0f74143828614f22c5cd311a660dc442489948633266449a8a5112790a8618c82a08b1313144cb44b5896a266204bc35b012e0d822c3c87510ee07b22c2c675131d13164a684c5133116064c68607022a15fe30981f08afb072c0e681e68af72524436893e8af31c8c121898e8aef271c0ff4575931e05942b9c98f027606c40c24571843604ec100456f898e087c0fe4559839a01da2aac79b0f3a07b22a3c3fb07f2079a2a2c995100229044014115931a181c08a86028a870f1415a45418ffa265229fc89d132d14f610d821280e3082c10880710a7708740f745398c4a189c4d24537919a232446388cb03e2187c31089a48a6b36ec4678dbc8a672114298c84b03e114be4228843109607c435589a48a5b07ec4e181fe8a570a141bd835c887f137c21f452993221b2c3844527891a230a292ce0b09d23832291c65303d9145e4c8871f0a2d148637d86f91349142622f85088a3f1a5451186928a3b1c7c384451b907a20e40f845179322171c39d870a8a2b220443f81ec8a27166c4ca42d785ae264a288cbd117cd143e60d82211839143630a86170919142614782de8a0b28943064503900a2652094c10b025207b2280c8bd148a2302279c6390c6513c632988b8853f11a414f42499bda09246f743719a620dc469944ef9b7636f446a88d703e113b618584b289d7340c68c44e39af208a46bd44b9921e23b224ace0f092912b64358996894b0c6c1c944a387de12ba24ec99308d20b5a217c42f1c3112562178e168927232446389a487a3218c1e88992891b25844ac89a489171cec4c84489897227c425744878c12288c305448592c21d044bf447f9176297445f447d90c615ac20f447b8b86163a23bc63d03e111ae2618463839e12d2221c4c3096910fe0e784ba885f384c1258e14884f283c1cd441f883e2632212c98d0ad61072211c6cd0d9607b2207c7f1081d107e3018a2d0c0910764c6873b0b8e180a20cca0b072910564c8871f0e76171c385440f8fde07b2205c7cd0f9e) (ReplayFast.packedGroup 6 0x26642c481cf0969153e2a782528f8315e434447bf843605043c347bd82ce079a3dac09d0c051da63ac87690d2d0426285867902b604222acc1e70afa1eba295c20f0a56086c0f7431d863a02f42ac47af8272058409947a9921e23823d0c21d0126083a2c8c2790b2223f44c7478f8b3618442fb478d90de21c40f6478b919623340f84789931e06d401c81808f0f084c4e68214898b130c26286388f0b23dc4764783848e093c4d1478184e209aa3bfc02f017e058c015477d851a09aa235c46b13311dee14983488ee30fdc1fa81e68e3705f44f3817e8e0f06c40da81ee8ab3026403e8558898b13144cb4701931e08fc09c817e8de326644a488730c711bbe43c887b03d91bb643c81d58ee21a5a0abc1d5027207e20a8c15102ae22e2375cd3f1a820dc46928d071a211ba64c8871b0c850f466df83d08dc3366c6d846db9b3636b21d8cd8d1ac20ec236ccd371a950e3e1c78d268dab343469346c99a1a3482360cce519f50a5614a8cce8d6f32e466745eb997233522eac5d50bd51ad66108c328d67308461c415382a6302a323cbf7181517c65fb8c108b7f16fc5f34335866a2f0a2f7cbab178517b619a8bbc8bd32eac5de45dd8bd217743788d8e8bd317a46ce45dd8bba0ec43778d628bbb176c3768d4c8bb717643758d388bb30e3c3748d22871f0e3c3708d0e871f0d4436d8cfc86a30bbc36c8ce685df0a542f68cd0852b0a541778351071e321214ac29519750bbe2e182ef0daa312a2e1c5c30d9230d22e1c5a90d82308a2d4c1530d6e30320a9c1530d6a2fe20a9c5bf0d662fa20a6c0f101de04844c685810b8616a40a9814c8b7f0d642f78bd286b30cd41ac8bbe866b0d3c19a8bac860b0c143ec87e105f616fa283c6a9037e17c2279c9910e76174c383420d841a21ec36584f287b321943d042599236191a0b8c25902e1031e1ec80c684af141c12b425f84be1c02145c25f16720a2c2ee8b50869f097c1a785d91675092612485da8def1bdc2ed46fb84921bea3bcc6f70df51d9e6dc8dc88ec336dc6e447579b72371a3aacdb71b8d1d4e6ca8da88ea336546d3474f9aae0ef23a6cd2f1a891d2e6968d448e9334bc6a147479a5a350a39fcd031a351cb666d8cf08e4f3374678472399ba33ca38bc36d198909fe61f827e8e2b310413f4711983230aa387cc1718551c3660c8c2c8e172fbc601470997e23012005c00b17bd1c160058bdc8e032ce41a7425f8e02097c5884701961a2c92189ce1d06250e1670d831286af3874710434d9c363882137c26f178d0b4e1378bc4801709bc0058bc884ef0b4c5d7426f8e020d341c2835704ee09bc5bc470185a62eca37fc2d317610c4e70f8312885f384421745db9c02176a37dcdff0bb518966fe86248df337ec31242499bae092237bcdd50491175e6e985d68deb37442eb43d19b9e0f42379cdcd07a117a63788d8a877b35a41de43b79ace0eda271cd6509c617a46b944e389c63602378c6ef0de2357c2f48d6e8de3138c6be46ef9a921bb669a86eb9a3e1ba668586e199f21b6e67186d9999a17b614a8cb686db322c1b6436999120da21a9cc8706a517ae6418350852b0e3c2f685eb19020a5464845eb8bd6327a2f6cca9195509fe628827e8673313c19c42f3989a0bca2eacc4905dd0e3e36a838f0bda311c2ea8c568bdb17b463246d598621b2660f86c198121ade5fa86b597ca1ace5e785ef97760d6619a8ba8869f2d3c14543358bba17bc1ac834f16e22d3419a45ef97322e6a2eecb370bb32c3459042679542099a1dfca9f04cd0c4e1df83130bb238aa189c3131c650efe1df85dd0bb238a22eec3131c6109261248deb0bba3782124c2491be9175e2eb8de90bba377a2ebc2491be50f461e88de70bba37721e8c2491be10ef61de85e91aed0ef62718d84876f0edc2f48d74876f138c6c143b1876217a46b843b189c635fa1b6c36d07620a5464c43b18bd6329a1b6cca919650da61b4836d052a325a1b6c5eb19490da66548cb086a70d4c1b4829519290da62f58ca286a732a4657435186a20d4c14a8c9286a717ac6504351995232b213fc27f06a2175462f43518bda31b219cc3bd0672175462e43398bda31aa179c3b705e6175462d42f38bda31a2177c3b105de175462c42ef8bda319a169c2d306da09dc5ba835285a72e645cf428b85160da41a8833916e50a2e5cc8b9c84cf0bcc2eb826705de0a2c16985ee82eb0f444c6417382e605d403d85428a5f212429743219332136c19046a39332137c19044899a6234cc2c5848880ef082403e807687330e941cc44738b7623a423989928b7b263c34f85bc8b6b08242da4577843604ec2bb85708af7083427945598412156229cc57b133114de46388c90a7214da350c00912fd12de1e884a488f7082423d447d88fa2632242c009090909561498254852f001414b43d5841a0f520c1c5f5145217ea0c0c98f030227740c144b3933212dc50784b28d3b1c2c4c840b3844602ca257c4af1331001e0038748867b0cf44ca469780021d5a349c89f132d092e12589748d1700143c7450b8f7a264a126c24d0a151a2638689908d0f1c244c8468590062652341c7ff132909ae000826a8cff20044ca45838006160a114c22910d10f9e1f389928cfb1f1c4c9467b8f7e264a33cc7c1132504ce1068132867f0cfc4ca43418682))) (q (ReplayFast.packedGroup 6 0x26b66cb8d131a5634fc6a989ac937b015402c81fc937321ac4828784922f34ec271c9171a9e138a4d6c3b71216368c3b3891709c626b46a749b5923a26a4674406180c2019c0fe405d80ba018c0fe49b38bee287c2fc46058d3e18124d8c6c50d8607b2452c8a913191d9e4cb8d971b3e36d43b38779085e222424a86f9114a1bd232dc9550cb515e64c88579135f146451d8686935b34ec36a830b1a0d1d663c687590d2d26ae2c3875f0d2d226621785d711310bfe67082ff19bd26a666f8a0319c11b6636c83b0934f14d46d78d991b3d26864c78187137606124cfc991069228bc321499d920e23824cdc0a103dd262e6078c248ff71bd448587fa8b83170444e453b843614ea486c30f098612ea480c901121a0d2a4c4c99909ba073c259425b9326096c4fe82d6890f121c4c6498792ca14e24c2c3f10ef9260e13882bc8a9b15a42a68252930304e40c441c5856e27ec15a41c1838207144d1497f8136187c0f7497d9a7e370c6a98db3076e25ee4858da292f3263c0b3893a92ef02240fd497593f60d024b9c59b03e125be09e864092d31b1c4b4894092c716543af81ec92b70d844fe835e927324e44cb495385220a3c4a6c8c3146a22f24a2c71f0272263a49ec71d0b3e17ca49dc98f088e24aa49cc6931466197249ac6c712ce2502497c00306f607ba495c03b02fd24a64ca875f1292140a492c7750d2d248e09c823f03f10aa648a82a88ebb265c0f686ef0eb91ba63748990924321b44b289408dd31cd4374491f89fe0a8a48eccc9132633a467584f5196a1ada322c9670c89246e5e58bcd037e071c0f7457f8c2215fa039c17f00e619d203ac1f900ea07f248cc273057522462b58606851b0c2414687809117089c0f847fd932a2154341461d8c3a222c4488cef1a0233a43fe46a18c3a222c44886a08fdb18743f646f78c3a1bda2eec88b11220efc13388010bba36b23a7c88b0e9d0ec6448888b07610f4630e83d08de7187437944e39116138a37fc3bf0dfd175640085d486a720041a9436990020da238bc8010e2d0b4e1df82d284ef0efc13b433584ce0efc19a426f877e09ba177c3bf1002099c177429584ce0efc400829482a70efc13381528b530efc13385a88bb3099c40083bf0bb10d4613383bf10020d4467d45ed84ce0efc2f645c3877e099c2e145bf877e099c2df4359877e099c1ac434f877e099c1a740f7877e099c07b470b80161c2a384c00b0e110e3e1df880104ce0e3a3bcc61d0ef1092630e82488df7187437d45d78c3a175a37ac61d0de91d4e44887528ea322443a843b791160eda1dec88b1ab20ef248bc8911b21242e4488d929213172c2e681ec8293052409948d78e3a235a47fc99109e61cec0f685d106910f7e1ef89908b8b171412948fd8b8a153a47cc50f184d23c647788f3134916f64c680ed0aba16022c2c98f0b7a154c34f858491bf0f041c948dd83e21e2c3b688be91b31b0c36287350cae05440f680fb04c9235e39d87128eb71dcc3ad48d58fd21fac0f6465592ce252432a458594661612469ccdf060a33821bec9930ad62454285437586ea0df44d148d185ce00dc15c48bb920e23a2231c99909be118a454cb4b0c322d222e4cb090b922c2a453c86d0f16197a452c5351b85228e13383bf06b218bc28848a185c60b944d14283878a0a0c16e489f81060874100489d9326186c67644098752102244dc42f11331be424a8888912f1e443ca81ec90f70eb420cc419072d1c1647a88ea80170efc38288971772225443d800a912f0b4c0054895904a2e92448cd87110636221dfcb6d027a2dba133c89104ce155c1df4891931e0efc01f8266911735741da8d5a9113388c189487b84ee09ba43bc45f087902a63178ba6814702a4051836090d31dac34b4121824223023aec75d0a7d219e14783c106c900be017802a90cb182407f860290c7185430b89a490ab28a42814853834a05b43414849931a07c42af85809083264c487856b021120fe4c686110b4a182241ec777118920ee4c9890f0ad6142a144c28904d50ed61da88531329107e019802a82d726342d7841e824305ac45c41138226048241cc3c108051ff667f86a19a2e34a43fe465590da1952046c4dd097501e604680788d37258c35046058d3607c2089c11b02261812145cdaf1b81097e6928d3a81ef097c07b828a906f33a441accbd19a5209e6dd88d91b7920965e581b91799208e69883811a65208632688c1026a1a5240ecd9f1b5d20661a683849017099432b880a901f2f2c3578bcc8cff2fcc5fd45339a6214cc69941198232044c33f46a192161a8208ec503023a15023adc75b0d2d20365e586a91799202e08086948ffb1d34375874f1aa61d441db87fc901302741ad4127932605d433c856b13190486090867e8247048c09381ee900b18cc0f648039a5234fa03cc0790ced200663e827518fd1dfe026877e8fff241c13247fd8eaa364c3f687fb9b461fc66d98dc284bb09740f747ed8ef21bd421786f9069a12541c247e797f6303a098c53f026219723efc60d1456181a3eec98d0c22169c304445388a610f23eac7df0fba26923e9c7b506b5144e1d686110a251f4626f84ae855b02f405f81e684eb0ab413a89948f9f111c01d82b28f9b083c4f082108f97094c0f647c79332137c13d47c59332137c23547c39292) (q (ReplayFast.packedGroup 6 0x25343b68993131a1aec39d86d114f9192614b899104a2042c0e88159000a266435e86c70d96273432480f101da271c1d280050eda264c52582430a321cec4c64a4b888e15dc54180170595271e543894c8c93241c09088e90742196450f89930d7614ec3248787138e0a4c10082430d391e8e540898e8f3f1cec4c64407880e263236bc44f15111b4612185188d7700e417381c48c93001453e853b04861e1c149851887b303c40768a86859700e42a14297874a26441838629131a04441ce84ff052e26640ac82cb0f462a2214bc1d902ba0a5c4cb42cb8ed6292c2114111878229fc2b589928217264435d815d02b20444085868301ca036c07181d101e61b344cc8a71120e2384314899707922a04465813d05962534324876d07b21e7a35dc6bb13211b3e4bd8db284b303cc1e48a81027a1b5c16586cf04b21b42544c997119619723dec3b3151105a60b487bc951b15dc5414a8b8d6a175253ec0050a7629f40ff45578aae00fc4c74a89806e0af2543c78b132d2a162b48316950714ec0f7808504012a064cb88cb1271273609e83c886c70d8c4e6836483b3056c0ec894c868f0fa4185834687930f244cb49ed97e6143c5fd898a83b7290c0e88be114f614445e58bcd13da2ee445285bf166505760ae81db1299227e11f889e94ff05d41e08993122a1db44a681d90cf529f607880ed027a1a4c3c58996831304ec0c4432986520e4a53dca43131a2ccc4548358869f0d3c521cb0904a22c2a0cecbfd181e290a0acc159033a253253cc56b10ba1f2253bcc3719d20bcc41a4a758d5a335a539c7970f3207b2538c4df0616130c2008a1508d529be0f3809906b51ae635c86bb03d908b61e2822d114129b627f8a16869f0d3c07b88a91669258e4ca87fd12c61512523c8bf148e2302535c13d0a7d26ce2fc85f7136600fc121817e93f70e8c4fd488b86f62114445463793221c7431b459399be164c6704a6985e6309461b485399be214c6704a6789c6367a532c03303cd298e09e817e8ea717ac3a94a618cae231252fc9950b3e297a179c90b05e5175648585d48673242c19c471592161c5213fc90b04fd0bbe48582ee852b242c14a435192160d4252fc995129e150252dc94310c5222e44581ee84fb1cec348426b84fa09aa52cc3b31329014e027805306b529561b2805b06b529461d28307073d170666c85c0949f15ac3474a4d9a2234ac3a689c50eaa1de42178889092a1be437a8dc31b6625ec4eb8d3f0dd619fe2ff8d1c8c03309c2a486010cfd292e2b18a2e949311242ce4a458ad61cec2cb47e199be1f846704a438a1e3092516c4c1049924864a489208b1f196404e80890b1e28b22b0c5610d3e1a421edc3db132925ce2d5860287b725cc1ed49fd8ac627d2417c995105e27f2520c78b0ede230a51fc21f0432268a51ec65914590a2e32c820e819f1bcc6cf828a819b033c06682b89477241c21488e8943f113c4cb88f7131d27ce3c3821b0b191e3e4f98a1f0f1d242e6228243188509be485826f146a2f02137c26f17b128d65e58bcd13da2ee2519ccf7063e33d2517c5cd0a9d28b637788048c83190452a853e93df1cd44c843f3820a07c20fbc1cb07e60522016c087047e07e44f781f6805300b40148186945321cc4cb4a27931e1b2c36687cb007e0602511c90711ea23b250ec5d10ba607b250dc1b70366268a4a0c873084625024dec5950b1d02ce0f7853b010a018602e8061137a02ca50ccbd50c5e284a50bc307078227da509cba70bde263c5ea8bd7104a2ee42f4496d916a36aa229c96d0c95110622084529423263c09d81bf030928362b589f48e271cdc2e3871294171cdc2e387129413138c503cd3b1a7a17fc68e86c8940b243c476456d8ada2632501c657120e22e2500c03f04a527fe04381f893fb1d8c3fe45678ace159416a49fb8756268a4fcc57f0c1927de1d2839c91fb235447e49f58e8609924f9c59b0c2217e24f8cdc10bad05ae4c6885d02d527a60ff89c70401273e60d823318390d164ca8343138e0d123a9cce90c362472388c9490ea51c3639b83488beb1c443868c1b183a304c4fb8c06823717d408d85f2935716244a48988926f003c00a82a1050e0f041ad4753933218e451e863e8b93263459985c901ed1d4626f87d28e9f1d3c3a943bd877a1d4a1a9c3bd0ea10bce179835285a70b4c5ec490b84de2f6a3a9c90b0ea50db64858da486d30da4400836d198d1cae1b48cc28d5b0da466043b79aaa0eda355c371132a14cc35686ab0911090e121872b131d0a2600982888eb31dac3ac48fd81ca26aa453c8a7132d235e2e388d68f2303944e745bd81d616f23adc7910eb5216e1e0839a8cab19544cc41278782049a3e8c5c70e62185430346bf8d7a266435f87d08ddb1fbc376485593322524436893687970f2c4cb44cb8b12132a1f8c79911f90a361f8828c90a71f642c987e111151a6e42d869a834b05b44ca81a510aa214a2f7c6ff0bdd279e4b2863e93cb02c44d149df8d7a18e24edc26b03cd12c64cc8547096127664a4899893af354c1db49d58ad61a3a144c7710511274e3f2899893a321f44cc48fd8ac623f22a8c5630b8a153c2a882b28b8b158c2e249cf81c21f8c3ba89aa9397228415d447b8b2a11ea4e4c54b04a527163a78750938732d465e49bf86b216fc28888251771) (ReplayFast.packedGroup 6 0x1a3c32c87a10ed215fc2c080a30c1a05d418f838b060e027413c85510a562a9421141f7827207da552c75f0ff91da60788507144e1fa43b440a3931a15fc2c0860d02ea02741ce820f01460eac51f4aa38d96094455046ed8ebe1bb2550c98d0e76290a3eec98d0e761f7203dc2430e3e01ea512c0f101de15fc3068a25107d076660d81d918392a7e4c6882f14960f6c54ec57f0b7a1574515ca2b0c192a6e09585548ab7156c4e4c9c903d929363c588c30a021db432781f0948726344c9885d0ad6180c08688418aaa2102504c139026509ee18d827a820b10cc2188a0881ff03fc0828690946704342aa8108936726cc0ca857e9413266418d87c693cb0c1c1514841932615ac42e8115108108de11b8a090bed237e18f88de857f0f1415f8a54937f26cc1da86498c920e7233ec45508ce2a4214ac2950d810c5e4c98317144a19f22a7c5650a9d26b63ec81f0858f27ec4d182bb014a0e7a015c03300560b1c15b46df86e2341a36ec6df0dba22e2485c56914011be637c849481570acc15b80ab13c9200618d88388bb7090c343452588ce2a1454843bf8a4a29320acc159148626fa1d8c5251359099e5198a4302b2242c1d8880104ce0efc2ed8d4a8ecf14943b3461d9466149430e48a382b2290c45146a18a4a1a823f6c5250fd917765198a4302b2242c2ee46c194661b0239fca330e7d13ae51984ea866b290c19a42959486056414a4153948605640a945a9948605642d445d994660564521890b0bb117b652185ec8b87290c0ac85c28b7f290c0ac85be86b3290c1ac40f7948603da288c1590a211c2e0ac870a801705640058bef18090e3e51981591486242c1c7442f8a4a10ba24ac52509292a665198cfe952f05645f64a9582b22faa549ca331a012a464fd89a307720e72547ca3f1346022c0e182130cb21a52543c90710e623d447646718aae19c40bf4a85847606cc0c244b991ea21cc3c984b894431b2c366855511d918c638e86311442060a541c98d0e6e15fc282c5050c1129fe4c9885d0aca142a53ec7771185148e2918a4694ef1cec2b1868e949719344668a46939727ec4e54a218aae28261da82b2939b25c450149c790ba20ea3eec98d0b8e21743ee884886a30eb43e742ef82b228cc52182ef0d8213bc1a8489b8a4a1bec44d407b931e04ec4d0807b03fd26762928d970daa35044eb897b14121d9a4b7c55d0d5e09f2495c13d0d26295c4b748f9943e19d244cca1f11ee24ac4c748899292021c4ca47a38ad60454084422f845e268a3cfc56b121e1a423b5c6b305e51c2632c868e8daf21f431a466f91ea21cc471459990fa241c476406580ca010c4cd43cd879a0bd22a6c14b0f0d13be66489a919950f660ac8bed0e110a5e60a854884b3266443e8650846f17dc51085fa8467171c4c641d9846e08cc0f7415d8b8e26320accbe103a22f8a094cc07182623e2088c0390569042e09480dd03b626646fc82971a0e042c6a381d919c205746998e0d01e203b4519811109fe372c314899d120e32d42aa80fd024223a466586570b92301c0ac8c2f132207445f080f101da13bc6d5876f080e347451c89c682b325343c589968223076c4cc831b022204a406e8159052e042c0ae81d1073a241c1d781210b32195c12c43c9932214643cf412982b20a5c085815d07b2076c4cc831b0222056414b815d09fe0e741d789970792166446581290ed625321ecc907024204ac0f688e102aa1ff20edca4b03b632d4511899683b7264414b89950dae1fa4483812102560f644848b1f185e195c60381d117c21af45f9870b0a1e1c3c13f88d50b921bfc1378bed17fe304c6138c3b06720da452589331bee1f9468e8a331a0e351c0ec8ce102ba34cc70680f101da13bc6d586ad0e4e13ac3a3866f19961db42a6894d174e284c3c58beb1b3227b40ed89c5186e191c3aa82f30d6a32f42ea85c10bd634046748d1519fe34a46888d3f1a4a275c69d897b09c636cc6cf8dc31b5e1bec6e088988cdf36ac07880ed09de05746998297132a1b5c3f28d1d1a0e28cc61789070242195c60381d117c2264435e8bf30e16143c387827f0256172437f826f17da2ffc6098c2718760ce41b481d919c21ab439384eb0e8e335c6768d011a2a34a469f8d4713ae0ef43aa87e9126637dc70689090cde264438f87a30d3919be5098beb13da30dc1798cbd19a633a467f8d111a4a34ec271836d1b66370c37d842f1112125437c85d71b8236bc6cb8d9e87b3264436b8907024204ac14b899511aa292c476899d063e04440ac83ad08060f6421d898d04a21cec2b1869d04a6090c33789cd1275299e69d8a66949726440858907024204ac5398cb50aaa332c14b89950dae24cc6fb87e51a3a195c68381d919c2057469981591c1a03c407684ef1b56292c46d8a88949728cc60381d117c21af42e48d471b9623a461789c797e61c2c287870f04fe1c5c39684eb0e8e1bfc1378bed17fe304c6138c3b06721ab466b8ced1a0234546948d3f13ae0ef43aa8779085e222424a86f90dea370c6d9897b06da366427188f71a76284c6928beb1a2227b453b8cfe8f471cec4c646d7852e05740ac87fc8da3264c3b68a848c930b1415d4297860e0a5c1d283d987360446088898c852f05643d1899104a2074414b864907b228e420343d982b21b5c261815907b2)))) (q (q (ReplayFast.packedGroup 6 0x2632084c31b09be05340ed8997120e26e443981a30f0a008c2188429086a10cc0e7843f098212fc08487eb0fd2237c194898d02ea035c08984550cfa14943bd818b027a28f41814113948a049c245856b06a904262198431087e12fc26084df039e24340a681db132e26e40d18949004604244cb8907137221cc3c28023085210d4219845508ce0414315877b058e0c0c0d98219150a19640c087cd027a155c04e86330b6a26340f6856504a6174c4c84109937e241c4c684b7091615ac1c9811305a204221aac83b02b616020a6c31b132e26e40d186cb03b6241c4a48023085210cc1ca83a5029a26e40e88997120e21cc3c28429086a1154233852b031626320a6c6a9131a12dc41d848b0ad6053408441db932e008c2198993083e0c6c4dc8431085210cc4c9899710e62524496843510ee076c0d1835513260f04218842908660b644cb89b910e62524496843510ee076c51183510046237c483898d09160a7c1c585dd0f221a3a20fc6d107820e4a1aac431085210cc4cb89b910e610d443b890714961abc4c641a38636241c4dc8a19132e21cc46d8a211292008c218843508660e544e4839307560e8c0ba815d131a16cc26f80d708aa1dec0e78a3f0f0e1f340a281a301320d5420f89da8b672914245856b0b66160250cc99306362726219802307820e4a41bcccb132632d430d8836937f0ed41ca49b993320c6c4dc49bd8eee27322d6c5ad137926e64dc81cf13310a9e1538180937310c421984af09be26622dfc5ed0b7d25861eb859b0a8924be2e3898c924315a412948d3876a0e5a42fc181038602aa0eac75f03a921262eb889a908328fc1094759938a1d52368c31f06361bc234bc8411325034e43088590925034606980d08047094401183df1319192e41181ef06f734c41bd8d328c5723d43c988ec8b8b1f9449045bf8a2202a40ac45b190be192a2a8c0ed01e229322a7c83f10910346068817e893734c46998823125e14ca228c0eb01de2932011c02313210e2e4c6857f0ac615442e2860d076a0e942a5811903e104ce4cb8763151104163af87730d2d036652580d5905e0f6a051c4e909be14e201fc6bd1292074434e868f048603ec100842301121d7c2a040238a9e041436686cb132e114429a894910e607441288d97086210a421a8433120e263439d849b01aa028c18f8907020a265c439854f131a0a7c39d86cd0d962524128842907160c6c183853912c2008c51188ed0aa20d4415988f311de108c01f850d11fa1d7c3ac818311661ff438c868f0c5604ca051c4510a9e265c082887301b210a44cb8251020a11442a786a91996241c439898d053e119421884350866110424d86cd0d9614d44a48d9714e6008c65a8351142e19242df861b163e341c1d583a311aa26fc05140d994460d4458f861b196a10a412886a91996241c4c6829f08ca10c421a84330882126c36585351292365c2df88d5142e192453b8d0707560e8c32c80a281ab264c6648555137214ac25c8a450ad61e7c070890b0aa229dc65a8351144e0adc1c583a507560e8c32c8b1f016a06fc1828d0711a61b44051857f01b203542d8860c937f196453b46a98d9a1b2c16485550a5612e448582b6826715740f840238716241c4cb8873053e1cec36686cb129207442188429086a236c53982b30576008c15081390266196409f868f078a15742b18223084607c43af8a888b7f332c4838105132e21cc228854f131a0a7c24d83c108ca10c421a843308821cec29a894904a2365c21489bf08ca10c421a84330882126c2a7898d0e76041436686cb132e114429a894910e6365c214890711b629cc65a8351142e192430d8b1f1a0e0ed41d583a30d52028c32c868f0aba158c211875f0b7e19724dfca23196a0d4430d8b1f0bba1a3c32c87910aa20e941d583a31a0e028a3c8c98d0d9a1b2c21188fd0eb20a44459857f0a72183426f88088bbb21cc51186cd0d9615b42ae8563084623f43ac82910afe07c416d82230b360f1409d89be853f1cec4cb8949119a165c14f8563025e108c3af86928b7f04743c540a39b56351c35e8bf30e161b1c603850f0e1e172437f826f152e2ffc5dc8bc114322a54094871513da30f419c83690e5a13ac3568cd719da2a4c68a8d1d1a521d344e28755131a1cec4548b3303a209446178517186e2e9c17985bf197a191c66986b519d2175454c86b71a221bac3608d2513ae1b2469e897b09c636cc6cf8dc31b5e37042eb8249113610bc6fb8819125a137c21f84950216028c25f86250aba2a3c1e8853317961772354c0eb01de0a7c09788a68937153c4c6873b020a1af436686cb08a2265c4a4887303a209442148433120e1f945508965149614e4085857f0d5e29cc35483510716126c13c82b30576008c01f82e107ba060c29d8139048607fa357c7e50d9a1b2c4a487910846158c2a889c9076a0e941ed46a9920e29cc32483b5074a2a7a2a7c1050d8e1b34365899703a20944214843508aa119c23489930aaa26e4295898d0317153c2b28a0103020acc0c6818b07560e8c51f87868a571b2c366855508461dcc47e445188a2264222fc6a90d5e07c222ec98d1326290c0958a4e88a310cc2148997020a117c230845108ba2a8c273890710e61b2c4c986cd0aaa1e1425c86c7129207441288435131a291439d856b0f3e) (q (ReplayFast.packedGroup 6 0x241c256815d196a351c5d3827704de2a5c58f834f14262a546008dcb1326285c617888f180e04a446f8c3b0a320ce438e86ad132e341c4c9861b199632d45d3827704de0f6454b834f14262a5460085f5185e09fc38b872d09d6335c6768a931a2a3474694874d13da30dc179883715321bac4eb83bd09be073c2878bb90bd236ac4c785350f8618743aa85cf0d6a175435b86c1083e138c1b68db31b861bd4124842f1032125431286f31b8236bc6cb8d9e929f1cec4ea40b5932202d44a78997016a241c4c884ad11c21e7446f899f0a5602d448389910636137c25688e10f3a1e6c447862911be0b3465a8d471b9637e40a9494f933221f43d4879b0f3a108c42a899691bf1cec4c64153974e09dc13783d9152e2c7c1a78a13152a30042fa8c2f04fe1c5c0948c3b06721ab46648cd70e46301c2878bb9133e1ae44f68c3705e632f42e08cd315261cfc41d8a9902a50b361e082cd0f6e1ecc1ad809d083902d658f834f174e26446a3827704de0f6454b8a13152a30042fa8dcb1326332c46f84ad0c5202d246fc9991bee21f431a82d10c52301c09489ed196a1c5461e861b0e2e0ce439686ad19ae33b4549873f185e30dc1798837153220ea44dc5110c8d14c618383e90a790afe0ff823b139502d64838991111e2c7c6e5850311d2287c4cb899307820c6c4c785d909ee03046a3853509be23645d3827704de0f6454b834f14262a5460085f5185e09fc0948c3b06720da466589930c361cb465a86ad19ae33b4549873f180e143c5dc85e91b5634744c78d9711be301c4c9819d057e144429e853117962f341da80b50386226c15d48df986e0bcc41b8a991a2e20ec6948df90e9a1bac4a489c513ae173c3aa897b0d6a36cc2ea8dc30d6e1bd43608249083e10bc27183571b3e0c4c6d784951b821bcc31248d98e7626322e7cba7131e267c35e892d02162fcc41085cf0c8e0564599489b86ea0f12447c735133e1b9c28188d911c1222e39a899f0d861b1428a83a090d334c469988230e2520ee6d589971b2e14d42df46d78dae26622d2c5a514491fc637987ed8c4a12523c8c6b710a61b020a9cba7131e054c674476991e223a23acccbf19a51c4e425888a8e13166c42585448dbf1c24107415399be338448e82fb0fb219e40a946d199a63494357cce91532344208cc98d0c220464306417f94d605fa0a9c1530ba91aa601981808d4311344d1469793260a0417082da82a7054c35a467997962f3448d822308bd187626f8d970f8a341c65a8df91a3a264c665861b0e5a335c2758ced0c3a2a4c6698679197a005c00d82f3123630dc288819c8cfb02640f346799bf2347425a8d9709861a846838a991a2a20dc69482f30e9a30dc4e282bf0eaa192c4be87ec8c672644316c735133d16ce4bd8df90b6514c64c983c11a3a192c29e87470eb214c22dfcd1d1a2e16fa298c64b1a3a0fa46838d151a5234fc4eb897b1b66370c37a8249113610bc6fc835712920c4c2988495186e189417986f3106e370454c8daf1a22367c69289168a63301c0ce89ed0a22167c406880f0a8a0654298453d86ca0d84140853c8bbb30dc17942bf803a00844e7891b184a14445fe8c0e82ef05dc09d82bf056d176601c82e7056d054e58f898d166622a40a945bf9a521d3437589c513ae1d542dac97b0b6736cc6e186f5113516b626884bf0969166652a83c48aa70a4416d4551848228b215dc2bb13760ae2292c09d090d140e4358996896f1d544bd87f10fd9122e447850288cb21ac48287048883168c4cb442990e61e1220fcd131a4a281c36f8d3a879f28740f6856504a50e7e39d83df147214621ccc98d13261a5c2b5885d12e50e5e35b86c0872715b43ff438b8fb20c5a1aac3ad05650ca642a899685a326644a789de858f155453f429f84ce176468e85ff0db10a763df858c8047008c4c7851713190a2e2a986130305076e363871283470a740f8855d0c59062e3b687d90cf5056e18d83ce829b1ae431b41278d8a16b2089ca370aa104266178a8a807f2ee42df40239372008c01f8991131a1cdc4cf403f8d8e2642011c023132100ae32386b48047008c2e3898c8047008c1ef898c804726e44cb8873004610a421a8433120e074436586cd005615543c2803f0c560c7c46f88d5072626340ba80d70aca142c33c8a0102b60adc058818b148a1cec2c0403f9372265c4398949021218fc01f86cd0d9600ac2aa84e9120e23b447788f30f0a07440118429086a10cc4c68a450e7615ac3cf868f0cb225944f287a10ed20e2c2bf8581084618340ba88610ebe23f404e87fd052214bc1ae403f9372265c015890710e61b3436585550f0a0744214843508aa119c295818b131900ae4dc81d1132e21cc0118431085210d4219890713260b6446f83c1007e2a1c1a8802b14a2044c150813914121964469898d132e252414f873b13661a3c2cd855d0ac607c4211876310d1044e4cb89b90866008c4c988df021210d42188539007e2a1c1a883c108ca11041cf83ab074628fc4cb8435086610c4214899305b2166447788f309d207444398907131a0a7c2ee873b0a1a1834347809d051500fe1e08431085210cc16c84351372008c46f846508821b3436581d1120e29cc0158393072e0e6415083b507560e8c09c8a09147e19644c689970e7600fa084c1090b8e) (ReplayFast.packedGroup 6 0x19ce0c289b70ce51df65098a948ea733ac54c474d8b8e0e7a15ec3ad05791c4e05b89a28e230c1c386c3a507351c1650b8d068b330a3c2cc46c18aba183235cc2490de610bc3128357092a0c4a359ca1d0e191a260da806a88df11bc2ea4187830e04f429f438b8eda0e2a342cb1f174e263c4c68b33115205622acc8cb0eda230a2a6c0f301da03c446e44d186da36ca260c5c713190bee3ec82fb094f175433c846f91361ad220fccb51326332c30d8396882f337c67087e113590ff62ea83c9996a1d4a1dcc4d108010dfe54c89a912390dde669861c815702ac48384ad0c4d054e4418152867724644cb432d84a20d22181c4a7092e07e2166c251069109ee48388730c4d06666988d3306ee0dfc4d1418d9332136c13d41538e0a265a0a4c2470605050e61d83388157241c0558999028621f44704143931a265c4c789b3137226444548ba704ee09bc1ec8a97163e0d3c5098a95180217d40558df7133232d437887110d9a1b2c35e8c07025215545f989ed0e2a264c6658c3d0e2e186c19c872d0d5a335c6768a930e7e050c32381591665050e36586cd0aaa264c617861b1a8e332c2878cb51a3a372c35982f3106e2a6468b8d290e9a1bac4eb83bd0d6a175435b86c1083e138c1b687668157241c4cb80ab123103d6358871d0d1102d61c08712815702d40a48471132611bc4f1845909b626cc4c8898f0f361e7418d80ab0772263410381cf056e054c51f80990a9a06343c184bf01ea0ff43be855903321aa2055c0b5132226cc0a4898f08e2264c18d879d0f3611bc4f1845909b60b340cc898d040e073c0a1854d060600e413c821f075602aa166c9b3016a0524238899313220c6c3ce879b09b61e2416689b1133e1cdc4c642cd839e173c4c680990b8e278c0e7898d09b6263c0d5819307920f7c1098181030a108c0f5803302ed0ade27b83ab0aa1081e4d88737133d050e0a1821306060a1410f836313f6028415d41778ee226220a4c98f016a26cc4cb8991120e24640e78417196a2e9c13b826f07b22a5c4c789b3120e02d44cb8991123226e458f834f14262a5460085f5029230bc13f8717039e0c6c26d8d1d1b960a3c30d83c10bb2219c0bb835b14aa02746cb850f059a26345998ccb0e7622a42e3872d133e056428c839f17fa090c5f982970be230ec6128339186e1ab41798cd7106e227454c8a931a2e1cfc694874d0dd60d4c196873b040e1b8c10081ff0d1e0cec2c480fb0aba26c438982b6865b301c32386b50baa1adc360841f076e25ec6a384e30ece37e44a4832d0ada03ec2ae82db08461c4c1e2814f0aee1ff2196c98d0b2e183407f85e30bbe15fc389832c882f264c3cd879d1376264c4cb84db11be267c35c841706360d8c1ad898d013a29142b585c70c1a14642f185df0afe090c0028763108a1a1426183a50aee09e4059432d8ec6201a15bc14f0ff90526483898f016a26cc4cb89911232136c4df831b0efa073c0a482b7132626ec4c78907132e24644c9879b0f3a073c0a4831b0efa136c46f899f084612cc19684c1097e030420b898f10aa2634019885f0f3d26ee0ba8425131a1cec2e383df0ad6043454d868e91b31cd44dd42b7851e0adc46c898d0486171c28c49bf881a02d21e4c24307910ade4c783c110aa295415b49bb9362267a4dcc03b06a90ade01982b700e60f120a9c153041e0ee451f49b58b0e23a24d9ca1f120e140c474497d97aa2a524b9c7a1078924664728a5711c1230650f8a2911d121561508a6e90770b8448c4711933221cc38846978936245a0a4c139029113b626184ec8a0f141c5e6461d99d22a622dfc8c9118e263439d856b0c0e045414cc2990f150bde17b8a3e88cb17a428841d783a6075c0f340b588ca02d2295c24704c1119648385030c4d0e0e18d8838816b263c28180b50076241c4748a1f06a90ca62618d06838334c4699864b06fe0ddc0e042d18f2611920fdc6c7133d06760fd89dd03f904862888bfc816b04844c88907016a265c4cc887d10aa1b343658382816b04844c880b513260f044e08697133221f431a899710aa028c0e882d08243241c09084ad0c4d048665a8c2f174e09dc1378a97163e0d3c5098a9518020ca40948c3b06721ab460381210a1e263c28180b5104a26446a3890711c21e743cd89970a6a365c13b826f07b22a5c60085f5185e09fc38b8dab1b9629ec288819d186e0bcc65e85c119b22a4c391873f0c3a14ac35c8df917e616fc3238a990d6a17542f589b48c3b26342e383de8b9f1f3404b853a82a71f341b08219043e054c51f43298242140c4c8890711c21e6c3ce89b1133e1cdc4c6412189be073c28180b513260f044e0869705a2140c09042d18356069c0d088bb13e6287c3c441219322241c4cb88e1131a171c39b899f0dc61b9c372812102a223044d888cd01f627e20a9c9fb015a0aea05ac991174e09dc13783d9152e2c7c1a78a13152a30042fa8907016a0b44256862902a50b464cc887d0c52238431a82d1196a301c09489ed0e2a30f438b83390d5a173c3cd879d08460ca22e7c34f14262a544f68d471326332c50b861b19ae341c3968ced09d62a4c6178df71b9630dc1798837153220ea0a9c31b09be12b44c8890711c2173c1668997095a32d444788e10f3a1e6c6a38dcb11be267c2958df902a5173e18d80b51322))) (q (q (ReplayFast.packedGroup 6 0x584380417190a2196a0b1c16302c2079a0b7c4df042105364d8857f0e06060a084c9930c36332c65a85c30baa107c6898c2f071d035e39287190925033e6958d130212107a037c90711c2265c055814d132626f403781a70356263c0e780d7015626440a68993120e292c1d783a5019e03b43ee40d7857602c448e8279056e035c05889bd039e069c0d580c1018a1e1a06bc16f01ae031426f821282df0c6c1ce414d932202ac4c7814d05920aec4838997074a0ebc52580cf01da1f720a6c997132205342e3898c829b01bc23a81a7032606ac0d0898f02de01bc22d8475034e064c0d581ad03422644055890707560e8c0a8814d039e28fc3c3416f85760b9c170816f00de264405589070cae291c39a898f0576292c0d0891d0af215cc1e282230f16271a0b7c1cf0a76085410984d3123a263c15b88a1047609842b980570789053639a89cd029a154a0a8c2a5054d05360ba883e827f0ebc21388d280df263c48e806f00760d52037c0ab027e140c037413f9332259429c899681b330943b5406f932201bc2e3898c818f0c3c386406f80de265a015c5d50d0a00aa037c991015601bc48389931496031c46587dc819f292c1eb85450b36165446e86530aa9031e52386530731031617b853a80df2e9c58f834f185e2ee42f489910156241c48e88e1117603643ba814f00de23bc479859f0e3a18c44ab85190e7a1cbc29b834b1186201c4ae82be80df033c1d7814d131e24742ec82bb05c214ec16282e90162219401985570bfe32d45d3827704de0f6454b8b1f069e284c54a8c010bea30bc13f87170c36241c470879b19961cb446f812918760ce43568cd719da2a4c39f8c0713da30dc17988371532345c3a4850f039e2fcc45d8d4714962ee42f480c1141e11e41cd84810906031c0b8806f0446227440785110c8e1ad42ea841f1a2634ac69f89d7077a04fc6fc8965093e054432c80c4829b0c6c32440cf8c36241c470879b199632d458f834f14262a545d3827704de2a5c60080ab11be04a461d83390d5a335c6768a93180e27b461b82f3106e2a6468b83d90bea09fc38b872d0e7e263c48e8d47019e148c27d89be81b324740b780d9075e0c6c32440d9815617fc65a8ba704ee09bc1ec8a97163e0d3c5098a95180217d4617827f0e2e186c48389911a8e247445d814d111e04a461d83390d5a1c9c60389ed186e0bcc65e85c115261cfc0b789bf1a0e34543a48bf30a1e073c5dc85e901b2203c1df85111532191c35a83fc877f14d46d585ff137634fc6a389d7077a1d542878bb9163e0d3c2f4880f0a22191c35a85d511c2372c245879d083e1c1469d84e306da36cc6e186f5049210bc40c84950c4a1bcc6e08daf1b2e367a067c5ff0e92143c5f988df180e14d46d58dcb1a0e34446958d3f13ae0ef43aa83bf101e144432386b50baa107c36a8d3b09c60db46d98dc30dea09242178357062612543128d97019d0efe6838a4b0a6a36ac6e583d7125237e46cb83be857f2134478416f996a2e9c13b826f07b22a5c58f834f14262a5460085f5185e09fc38b861b120e263c4c880ab1a8e247445d814d111e04a461d83390d5a1c9c60389ed186e0bcc65e85c115261cfc15b850f039e2fcc5258bb90bd217fc6e580c1141e05bc1d788650576155c01980b105c60ba416282c908f228fc1cd88370902120c54c80c702e2345c3a4806f0446227440785110c8e1ad42ea841f1a2634ac69f89d7077a0afc09f8df9093e031432c8a7713190afe4e48df90b6905be0608cb5174e09dc13783d9152e2c7c1a78a13152a30042fa8c2f04fe1c5c30d8907131e26440558d47123a22ec0a6888f025230ec19c86ad0e4e301c4f68c3705e632f42e08a930e7e143c0e78bf311c214d45dc85e91b5617fc6e580d9101e144432386b50baa0f2454c8d170e92148c683848b1a221e74695841f1a7e1b544eb8d3b077a138c3aa836d1b66370c37a8249085e0d5c18984950c4a1bcc6e08daf1b2e367a09fcdcb0b6901be4c7888f05c60adc51f81cf11e60f1409d82bf018a196409f806f148e05bc4d082430d3a060c39e8536818b083c02780c4857f0adc0e784d3091e0afa291c91d056e073c2ec83a50986219415d855701620b8c1708a3f136e090c4ee89770be5122e4e48df90bfe372c6838d111a5634fc4eb83bd0b69036658f834f14262a544f68c3705e622ec48388e10156292c29a8dab1b960f5c36983a51a0e03642458d1512921e746fc8d97106e148a369c0ab139e263a291ca99077d122e2a2848b0b2a148a0a6c8ef11e6238438e814d0c6218dc4ab851901f21cf4397893d0a6e0d2c42688f112ba1b4c12549cf90ca0aec2ab82e907ae2274111859b02360f142a282430aed22761eb878b113a07c24e4c4230b890e664c6873b073107e609e81f8938f26340768a9c85470c3c15142c793261ddc1634865923a0aca41fc98d0b5e25c441f860910ca1e2c52388c30c9e1dbc2bf49bf861e0e9432447059a261c1436a49bb9a561c1468849b78aee130c05949b389be0a7223dc5ab08f526c64c6857f145616023a2c7450b6126b628885f08b6b36ac29a87551b2e16d24d4c30f13ed22362b1868e8fc3264c2aa87e089172234245491d943e28ec435899691bf25c43ba887f140522763b7885f8ec61a2a3f0c9930eee271a12fc25f076d) (ReplayFast.packedGroup 6 0x33b41e4406f943e14fa011c02300dd114627a8cb4888706c44d04441931e08fc49d441391061102206c0e90a650fde1d6885a86ef264c665861b06ed0d5e65e86d086270d5c18940a5814a265a1edc9930eee21741be42bd888e00ec15e40a5804602921ebc569145d0ede07d89f4876303ac4e3438d9a760eda1c2c7190bed0d3639d888c868f1cac66b433b806a060217dcd3d076d0b2639a856304c902ae4b284e1015507de0b381f6858b130c185843e851302b4389427b83da15a439a8264847301cc0f7422f8ebe2492116c96702261cdc228854e8457259453e421f869a0e12089c1130a9908560198546842332d430e875319be338417d86b683ab16542a040ff81fe07c20dfc6a50d4e26920d5c98d01fe1b020abc413081a12ba0a9c87503a9053607b85e8816333b41cf40ab861e110a052c907016202ac4c9879300de054c13d80a5031902ae0528383015503e6261808703f902c64c780ab0076241c07c83ad016103e64c780ab075a00ec03780a50566287c2398883031902c646082b2815701bc05880ab035626440df81ab10e6241c4c8806f132623a447788f3131e230422b846d0156029413c81cf042203e42548499131a055c4df8649075e0ec207cc06f132611c40e781ab10e6241c4c888e911de23cc48c80ab12921374052890d105e26342e3873b07be146449687190b620d2c3fe875f128203e407d8597029902c613d8907016106fe4a481bf120e24643ce89651281084610f8219139506fe3cd86ec835701bc206806f014a06320abc5c7057d04fe4c6856b0e8605aa052c4330149049e6958d3e82132f2c0e18bcc819f370435c40a5932e033c052410197e616a42878a8a819f241c43586268163213c3b288f50c4e23944418799136a16544c489ab09861502052c0a506ce2632052c98f120e01bc052838d057602c41648101039e13744c882510156263439d885d07be109422e809d13c606ac10540c5947e0bf406240b18202143c0e7806f180e263c48380a5071a0aec0588a0f09ee2fcc4c882510156372c0608ba7132611c414485c905ce2ee42f785e9018a0e645fd898d0e76146412180cf092e23040fe81ff0566012c09c8a648203241c19d899102021e743cd8207131904064c78991014a09442bc80ab024e241c037833b071a0aec0588a0f09ee265c060899308e20a2417382e1039e27bc31685190e321c9406289b70dce1b8c347869501f604042c3838b08e608543af88ef056600cc09f82e105ce26dc1fb815713560224341883307ae1e2c084413f83ce263402585b103fa0d2c2c487fc821304bc34940cf999632d46178ba704ee09bc0058bf317fe17d41ec89930c361cb460a854902861ab466b8ced079237e46cb82e105ce351c1c68a0f09ee263c4cb85ff181e30942ee8cbd19a618741df8749138a263445480cf13260b845f983f7027204fc2ff840104221624261841f105e129a067c2ad163e2ccc34286471516033c20f8d3f1a2626744eb8d0712f6130c3b384e31a7604245e58bcd123606fc042834682af04e40ab8201097e031a09fc48f099e07fc063c22d04562282052c0a506ce2632052c2c5131e01bc0e784dd141e13dc06080a5045e241c4c7806f132202ac16280c7027e263439d85c707be1172117c9e30356116442040a587460e6c05282ba827f073c26e8a0f09ee241c060847108ae08e41cd83a3067628fc3db87b3027e1964347873b131904fe107809d0849031e65a8c2f058a143c6038ba704ee09bc5f98bff1826309c0a186ad00161c3c1ec81cf131e01bc4cb8a0f09ee264405589071b9603044c98ccb08e2115c30d823919ae2ee43968ced027e2f041e485c9018e0e6c2f483a3073228fc5fd822f092e21cc23988f311de0ec44c6422f932608e4117899687631cec2e383df0a3224b412187190b6207f41a580890a890e1e07780e907b50b164c882c50d6218b2162c991120e0b1419d879d0f36081c4c642c5931e02ac0378991132e283c27b89070182264c23884570e6a073c4cf86c30d8a26342e385790a321c643928239018e04fc1cd83a3147e1b9c37185b114ee161c23988ef069615144b180890b1207f2093c5cb024d08be6078d971bf2264c30d84571996351c6178a0f09ee32d42ff80c1018e04fc1cd8d0707460e7c1178749184a27142ee8cbd19a618746888d2b133a107c54586470a222f2c5e6880d101e070c06a89fb0b12133c20684b284730b141c382ba845f306c60e8239045d08466fc8d13076234ac10884008903141c5e544799b76233c6de445b9796117c5e6444f87821292226c5cd01b6156a217c5a51319109e07080e711f9076e38f81da86d31c541b4427f84fe0da21fec7150e2d0f6613f871686af10bc1ab434d885e0d321e4ca930e7d0efe5498d16873f2a4c68a42d385a62a5a137c26f152d0ce661e833887332f5c54a438f8d6626421c5c8d913210d9e3a6899086530e2c4c942f78b5a2662179c4ed133103d607a8990857f0e7c4c8410590de04120eac7e303a90ade2278670854f29c44cc42a586de139c18383c101260a3c1b34289801e0a2213cc44d056d08ee4958996842b287c51d42138fa22632108c329133906b627186d51a75069e2b487350ffd01be037886b132d01be48386270a0601bc055899912ca14e44cb4193931e)) (q (ReplayFast.packedGroup 6 0x237e43e86288c8319044cb477183ee079a1b0c2510f61014e6098c26804b264c14784db00a60092033c8f510a1016602c806706c100963b8802505a9237648789d491b3151c1624051860e014246bc3c10da1234e429861c918f1b1c32848c18b12222419e48bf920e298245ec78b090522ee10988f0914723dc474454f8a9e2632447c8f711d1128e251899888ff2334326847e911b241c23488e88f030a1c3c0488b843a1e1a0adc15b13312216317898e910308ec49c865d143e1b6a43bc577088e0b2c41d81ee90eb21b42ac486f8c9e233443588bc90cb19341a647af828a1eba29cc993078a11c429c828290af287c47b857290ab287c47b8788900b0b84402462191e21882428ca1f0cb60aca424c995010e130c3414817902e2532304c98d0c2e215c30448418e760ec23efc7df13190aee13982ba8b6325ac3a089030b6120fe4838a4a906f15542854531878214c2368c6d1132517ee48388e0846f17ec11b482b87820e7240cc3ef0fd103fe52280fe901f111c35d451d8a3a2642083c1150c0e041c0f8480d8f1621b43494807931e111c0d88180900b09cc15c439b82ea0e6a380c701131d128e26d84a28d3f157434f83d28fff073c2964561921e15823f4c44710ed154e4cc87e90aa5195618f83070caa2652141c28303dd1f46482822a8f93167c16c898e8d2b1a540f8468580ae1f32285c87d120a2382271c995060e0dba129c50b0f92094c174868487e7138c1b88d3a82a71e6c0a9411b8306046c1f947bf839e26ca3ddc4e710a90fae2b5891507d51ec6121869c890b2444242476b93320fbc27f818c85eb13f417a448590c212123b3c5c7131917ee2ab85fa8eb7171c4c642f587860bd23a6c4df0a7900fe1a7803e82b3228c0ac898e895f07b42b187ca85a70b4c5e5826f04ee2e9c5d289eb17990cc6257899280f71c7403d41f9866207e2312c0dd0c491cfe44589908e7b1b1c505454d90fa15322a4c54913210f9607283e4889b038422647298d7a235a163c0db058d0dbe1b7899480b7007c02d44d789ae26621dcc3b91331104e1f784128317062c4c9438781e20e1a38dc44711811c5e4cc865114a618e238ac93f133116960ba85a4894b26bc4c841718e5205c224ac49513210cfe3f484a484bb09746984085810a0cfa389c9e713311c3600d80170b851c16010801d0b851c0601d87008e072654139836b06891bce3378996870b18541c246ed920a18aa26ac5891296222449142dd89ca135450d405187d20d8a018c2dd00620b52025c04b00a20672371c78b03e21dbc4a646db8e36263a341c6831329146e113851a8b3316644c9463d928e296a134c63d04d116662cc828f05b91b4e4a889551349182e113860a88cb241c474403f807e1192368c3c50a7d16362c689988a7f264c16d89c105b9127e47b8476865f127c4cc41f984ea0cbc0fc853e84db09b413546b993221cec211899e8d6b37046fb88488d371cf434d46b381e2182a10dc21b0362057a353c27514d50976699882304b91a9627e83c707391a5631e88a68d0f03c407689071481182e4c6857f03e2169c305462d82ca263a03dc71f00f618b2342c5570569028605083448d0709c419e467384ea24e20fdc1fb1321093627c824c858f264c48282c681eb03d44c8436f810a0dbc1a0467183a21af42b8465b91ee00ec4c74585931e1c7c2c2464985221ec416a4645810a0672321c5890986194231dc9910b8e18da232cbb9131e2e94317846489e3220448384f087ab0a443bb835e87a31b2c1ea42f98db60f4210bcd3d09c501c610d821680b7005c02d8070818b086c10e80c505f20c040f745f3810a17cc0ce42cb888e005c00c82ca85d70bac51f433b867607ba318c23f13fd18b63c481ee80bf017c2f946258ca62012300c23f0a76018409d852c867f26544ba833e8be7265403389750be517de5fd8129182a18022f9c06700be0cfa2eec555079d17661e0828f14a917564c781b5006a061a14cc98d0f160a642af86068ba321742d3882a8b9719cc4c745c98ba20d222e1c91b0c5e263a2e0c9990d8e19122dac36102ea142a2d6c2510d39154e4cc89490b5912be3df8553095d16b637786388b53107c36445a585221ee416a459f8a2e26322cac9970ec62a022c6c4230c71082e04c820a8aa70b842a9455b932e23dc435855a8b0f13ac3a3417191f605c220dc41b1b5515a62a387c6818f0b8417380c6872b0ab41ca455b932e18f4466859c8463093c1e640c78462031a2a9c28105b908be437822e8a27144c0ba839c88ef265c3c5865f026611da2a7c607022a0a62030c53b00c207ba2a6c9051441152638f89090d0d144614985108a73011c16b4537855a0e6a291c9990fca261a288c71f0b8e1a7211ac1ef078a011c16f4231846a08c40f742178282085a283c7bb0f72120a030c08300c1140e04f853a89db2a2c20f44d7839e137c2004299918e232414c43cd89ae0f32270c56d0c05082e26e814b0415133e5fd898b0bb90b6622382d887cb0f9449244af8b1a011c173825a894f0c7c41c415782ae36aa252c8850eb5127e31d8a5d0c7112563438a310c85123e4cc886d0c690ce66128338891704ec0f743b9897e0ee2241c8c3146e22fa239c90b030111b6435811281eb171c07a4459931a1cdc2a7425993321b1c4b3825888af) (ReplayFast.packedGroup 6 0x642c941d7816211441cf41d3932a074c18a81d6896f275c6fc84b68f5b164c1cb47a58f4a1eb448c4079855a01e2230c46107de261a090c121181d262e04e8504930f05944c343a7874e264a112c22504c1260e4d6854092eb1adc6884581980e1602090c5ef112a048224fc99710d6127a4a6c121111d19be3c9866e913718741df4893868e17aa1cfccbd073d0e6648283988b0304842c04887824226b2438cbfb110d217e1fb89928fc30594285439f90fe0e7a3c6c89b12e915ee438857a854f073c153417782ee2662342c447074a260a312c883085a287c2dd43798e7622420cac86d06f2123a08cc195023207c2237cc070a1e11ba2f5c61b0161133e28784ce8b03303c2a0c50f14d112565f9895088ff1c54449894c80d717fc68e8d2480c7018c3424047836a011c0354395997a217a1bec0e301ba1e34312433189fe113a0aac8a505dd053e65f85ea812f24b424a40898112264c1f78096823b0eb41ca40898112264c04bc4ff058a26544cb89330f360412044c4990956128425487e1132626344cb877309fe0df44c68517131e264439d893d0ad61dcc4cb891508fe13fc0448875125a0cc2044c14f02aa26342bf85810a0a05d404e839d012e0ed41d2811d14be26540f88949000614ec044854086fb0df40ba839d074a26544998104811302240ce47e181ca263407387e0872b13fc1ca49898c8e229207fc98d0ad603fc4484789931e05942238788930f111c21e4417882e186c4c9497788ae13bc1e443318b8e1cec1a4429b93260f04238829b03520cc2484c34f12122e9a322c21d0c891c2e5dc870a873f02c41cf84ef89de334a4bac0d9106907564ca87eb03a925ae2e3878e83471cec0d14963863a079a2a4c0e301ca1b342a448e18e3607121ccc55511c10d3e1a7897d073228d42f448c39136036226ec4e909ba230a4abc4ff1145255654585c3113525464d6850f14d1252e4c68b3312951c4e2078712929722a42f649478782006c1408050926b0f0438849239136225432348c1836a06c42984379929224cc49a43738e0e0dcc1bc8a1a897713740e784ba911f301c2878887981e0ce207bc0f712fa0e6451a814c8e171ba45e0839912122e9c0a6462f8bde04843178ba687b31c2c1ec45a38be220cc2fa81290b450cd63748334873f33bc1cf43bf99de0efa1e4ccef07911cae67683be8e471cac391487f8e563362356c6ad0e45217e3568cd885a70b4c5ff485185a63002005c2d3001509be1378bfe906709bc60045f184de002a0acc1590be1191e0ac86468bdf05645fe434f869e17ba37fc34f0dfd03de07b85ee816b03b405a885e810b02144ca42838506264a257ca1d095d189607386248553221c154447590fe248a118c47504611f8e47a88508f63252446047af90fa24d23cac873111d195618d86548aa703942a946ed90d61bb2226c0dd089917062e089988a0b14144c6437f81c20dfa3c0c293013a1832200c40113311df60e587ae8d6309443d842c781ba0b1a117c7e3045d0f5e3ca83d681ff045407f43d98bea0f622d1c14304fd0f66419827e84ef243c2d140f58d622e9c13b826f0efa03d461783d88efb251c61783d881eb1ac45d3827704de1e043be80f7166a1d0c00585f517fe03d45f946b18d6209bc37f80f7166a26442e3873b0e3e1462387cc070a1e1c3a358c00b0d622ffc2fa8c2f07b11ba607b86fe8d6330bc1ec894713222fcc35886e880a7301c2878052928f301c005850f0e1d24fe1378781801630042fa45c190fa1702184c3090f0118b64c982c70aaa241428a88e08383167c31641bd856232d20ddc1c1037606f40cc4933931a2644499873b133d0fae39d83ea924b192c36c42a98ca60aa2491c79b1249222639a81fa841b194c1064683810e130c49144d59112135434181e69247074c491493d8b8e26323f6c087124509ee48a827a85f30be43f64753932a0c1c381411d932a25243af811c8b3b220c43e815a881309d43b2835087cb0f04204437f81ce103c1f24239931e09cc223823886ef26342b1873b0fbd04d61bb837f0c3904be09781350b3912ee26184ff07de12ea35bc61d0ea613bc35b47d5849e0f32176c2ed1329075e4ca82ed03ad1a0e52c8682874f11c414d424d90d616da120c4c904820e9c126443d89fe10f2205c7d50816071249cc23f0ae115be043856e9257264436583de9037074412883de902f206c40b492984a20d22310c7190c42240a48ec0fb07a5210e69888431a65212666589930c361cb20b9c17302f902964ca891d01491ffe09d87fe85db0ecc42442eb8f0e14ec17682ea8537264c1e0829a8c1f15ac307491d84ea150248dc3ed147d244643985ba921b00ec22383ad013524265dc862f11ad20ce2fb81428ba3264c1e08330896b20cc2e84401896a2854200408587d202140f7403f807e191a1e6c4750799240e38c87251349149e48388ec8a371ecc28543f58926149a190c015001e26641fa832084bb146c12e472787520e52391c7230e4e13bc66b48919122263247dc4ff11f523f648a8a0c91f705d418d84028bd30d3c2f4460f90ba183a0dcc1b90d3123961488482812b025404f836491af2f044be407f80fe19da353ca1f0d4d1b7e4c9801f0042235a280c7cd0dbd08c627d823086bf0d941af81750f6904b609681350a01))))) (q (q (q (ReplayFast.packedGroup 6 0x17c41fe87570f8a341c27584131a8e34740678b1f12122fec6078993131a2ccc52287670a6605da104cbf312122fec6038c0f0a1e29a437f826f0bee050c36f8993121e24643c98cb51a8e372c6648bb90a6a0eec4c78ba70bd208440e3820913ae25da0d5c5bd035605d4404417781b205da23dc73b1319104e58f890917f6303c6a389ab0ff630bc53443f5932615ac163885d07d61684191847a87ab069c39f436f8e76263214ac50f067106fe0df8bcc844334746888d25122e085c411837b0d92170c14a420997e634446928917042e34c469988230d92212c37d412b87ae213c3b2833f0255071e5f988030bea34c469988231a4a212c24081c71a21075609a8d10838f11bc09a41179326264408b844d019e265c0e386cd0d96108c2aa88d50209071e4c8898d0b8e0f7a0aac4e909be0c6208bc5ef1322264c48780cf131a15ac2e3873b04fa253c522899710e6071c36686cb08ba15543d188ed10c2216447788f30d3a240c08b86cb0d9a05544c78873074207dc4a484e7121e155447688f311de07444c6873b0b8e15ac45a88af116e109c21185dd03ea1784150860d013a14041ea82210a5e092a08bc9030e3225244c685c707ea035c246876d03e215fc423860d022e092a0e3c991131a1cec4cf415590e6155447b8a04825707540f640cf932e260c4c8899302560b444878995074a1d4c0e3899909860c3c1b785c306e22c7c37f8bf304de24242fb85f1196a0ff443585351b56351c6e58d0919922fec5dc8c2f02861d5c275820912ae1aac5d3879d0eb617a439f846f12a2301c09a86df1a22049c6cb89d70b66033c68e86d502aa0e5c39d888510a508264cc830f0f8905de36f84b68257071c4cc89951326260c4878991061e130c1d2898d0b8e1cec46e875309ae073c20a85190692220c2098625131e090c09583a10aee02cc104810d0072187c0bb847d0302009c3884983838e0a9c4ca41c7932e264c0e386ab0f3a1e6c35c898c8f0b171c39d88848ecf2c7c4c446b59b861ad237dc8531305071e4c9899513220c1c1d28767122a071c27f8089073a26340ba873b0d721e743d141c7838e36ac4cb8535132a2c7c37f8bf304de17c448485f717f626441b88d090bde223c6038c0f0a1e264c6178a690dbe279c68e880306d21d5c27587491a8e275c1de8755177212e43c28ba70bd208446888d25122e13446e186fb06261be42eb8dc11b5e365c6cf478590da245410685490aaa1e124f3c1c7132e26444c9886d122a08ac52588cb0fb9071e4c889951326279c1d283070ece1c0c2f784e7131a145c4c784470e7615ac487843b11ba09f41ef869d0cb2074412187a10aee07bc01c81c70ce922162d386110c1d0bbe45482ee8423332465a8cbd19a6143c603899317e604d4108888508dd27ae2878c0717e62c7c545898893cf26444ca8993060e0e94260898d073a15ac39d817508fa0454487892b14660f7a4f2cda11379260e240846f072d02a62a08983015205624f1c8f711d10a566648993052a0bba3d1c9930f4626324efc53512f51e4648b821710461e4436449dd8c9a20f24adcd2512b5242637f890893b7214409449cb9b86367c6d786b592f61ad23dec2e70f79271e0fa88d48e9b1be418941b1836a06c40db81b30e9925de4bd8d9f112626f44e548d78d9e372c4e3473393ae245c3678976819f1b3c6e186f50e92245c4e28d9f06da36bc06740078e66001a44ac895069d128e25188d713ab372c37a49cf9b86175a4e1c5d711ad2296452892292ef367c6e18daf13e2235e39c89ce8ff70d1c65e872b19a6271430e875509de1fea27ac45712ee13d44e14895912a235a4e7c713043d16ce3a58d25138a251c2d949cd9a4a26ac357433581ee225419a45b38eaa275c2d944b78e8e200c4e284b6938f224c6e189c7043d256e533895a8ff7224c4eb87fb043d272e6e18313138f1bd438947fb8ff61c4a4e0c9171b8626fe6cf895a8eaf33244c9872d08a21ab21b6c36d0ead26f61b68db492f725ec3ab495b92f636d24a3cd2b1a811d2e694874a8beb34a46a045f18be217d2005c00b0be91de66fb87788df737dc37d46f99bee1be2449cdf90ef11ce66fc86fa8e2737e437c40d381a62632310c86b0c4113562c4894909a90f564ad83d489cb1c4c4cc424f89ca093a229c73908a50de61bc898c911300844a345498a9226422dac5b513250a9e15389988bdf22244c84159844a0562120c4450481154e0708552889b1e74226423d91261b7a112c34f0bdd047e0d9823d048e047c11249bb89f60e724bec36713190cd619a897c936b241c47449b3905e15fa469c4eb0e911dce4698d1085770e9415d4155966a26bc0aa42f58ee61772127c24f05e91c3e005870e8e3b26342e3871d0e761462289c98d0a2604524afc95f11e113be68e84ee8dd70eac27b839c80b3024c02c87cc89df1bac2778d288e5734743a587471a520dc4683839e89df1cac27783be837f162c42181be877721ac1dd40d381a6153a355c90f1231082e10581628533034c14c41bf837e1aaa36fccc913260d1c0eb4047878a011c0f745b585021b7a1eac99307aa16d247cc1750c0d061e47c8186826b32fc6698134852b114414a474d8e9a0dd41b949af983a088460d49ad8042007c2c949ab81d203ac20b40f381e203cc20b499d802e) (q (ReplayFast.packedGroup 6 0x159a3c7c6c912491de64cb8d970a6a1b3c4bd874c8413208c1bd82090d91103620680ef0ef1075666481d48e9b1adc395874c881b341c4ca8917081a1de66648791132506e60dc868e820b155408246c18c261b022b3c9971b2e14d42b344f189e20c8a3b9c917029e25d469247698ee6078a3b3c9d707e61b3c3b1c81d0e1337043844757906220b448087688e131d8439c87088e97226c22883be8e931874228862e8cdf03141d289110cde287c15d81108e8f220c0e785190b76189412188f510761bde35d89b6822314ec062811082430cd4090469b8d36370437b83128e131bdc302c69b062509a64c7860504d207c234bc57f0d8207c22efc5df1329178e1b888d2875f1e3c1e083ae826b03bc07883c1026a0ebe1d7839c8acf1d5446b42078e1226520b5c98d13221cdc0a9816b0ace081a2efc763108a1ff2054cbf3015115162f185df0a8911e636787610dea0c4c389872b0e72209c34b881c84531cac38941e39a4a251c4eb86cf13be1bd410f871308f21caa0f0c1e303c208a21ddc3bb13211cfe37f889512111ce66e289d48baf37142eb472f9b861ce2124cdc304911cae6e189d48dc3367c37046fb997e21fa37bcdcb0fe11bd66e588928d6f372c3bc469b9b961bda22bc4570e950f261e4874a89d713ac3a5468d88ae1d1a33cc3c90e8d18f622b8748852f0f243a44225844a0a5a1dfc6b7077d18be35b8d128c3b187468940a98c5e02a2040c0811329056631781588a5f21ac2974185830a263a0fdc1fb132100fe491803e88fb11f44c6462f866a18ba30fc3690ead181e0b4881883930fbc3e44135826a265208bc6ab0f36045a084c93310e625244b440478e5e1c6428c401b97962f3408481c8802f263400b801900360b9c01c80470c321f7c346862711c114464c6873b0b8e266443986ab0d3624442b5885d0f361e744778607084618f438b45098a22263219ec3c10a1102163a98084810302040e6833c8c1b26643f788790e2909de11e839f199609dc65a428393260a3c1e082a500620a0a2f6c28f07821ecc3e94335866a24222d9c28f07821eea2d3c96f03e116864cf869d03a2090c2bb801f03dd16463c481ee8453218c42c822885f3265c6cb853505f1158668e83711005125658f898d166622a43234159892a20940ac452f91ea149a10dc8d50b1905060a0821a87e321b447a83f08a0726644b2886d12921f9438a4501844a303a25ec657122a1a6212fcd1d06e2097a200c4bd09a6100227ac86b1369081e103899089df1e6447143f38daa0fca26bc371024d086e09d821a867b06741a0850306790fc61f886b90f2e149a0c2c165085a061225bc4e912a5128e28780d8891b2e9c1128bf30151007e00b801e8093067402487cc803f007c3d089e105390fd64c885c707e90eee49583bb07bd093e233824e8517171c38f828a890f2fcc603850f114a2a2a23ec5c70e6e10ba229c90510c2114a22ec4e70f4107ee39b81fa88272c7c1a78517174d05665f98ba502b2143c53444119a4a267435743f58e3e12921eac3d513210eee36683a086df09bc2f84177847a05dc05843338a2a18a2177c5a7090d0886080841e8423367c37089bd0d6908262e181d882ab055449b418d963e06320eccb1f131a2ccc17741ab963e252a0d3cbf310460dec4d7895482ef2fcc4d6899d01e6076433c88c2819f033c4c8413592c207c208bc6ab0f3a0e2a067c0cf022e26342e3898d0e7626344c9891508ba0fd208bc177022e266427f8177022e1dac4c9813511fa26320c6c98d166622a401f41359a8e045c0bb836f132e033c58f86ff17e609bc48485f717f6223c1538d071326301c2878535122a36ac58f86ff04de24242fb85f106d21d5c2758d9717f6303c68e8cc91326263459988a9148a00fc06c83470dbe1d2c4e28755185e24245fd8c0f007e036468e8cc913262ee45458cbf026a13bc68889d71a4a1b3c6e189c31b8236bc6cf8221122e2e9c2b0853282ef265c08b8999019e264c58f890f063605dc0e78919185e1e4c3cd879d0716137c0c681a70e7626320d3c1a71a0e0e94179875b110614644ab85bb0486263c2bb81ab066616441f441ab931a15ac208835e834f264c48789190f2632d466486ff17e609bc48485f7028629d45fd8c07181e143c53483d90eae13d43958d471b2e271468e8208831b264c48789190f2632d466486ff17e609bc48485f7028629d41ec875717f6301c607850f14d213d43958cbd1a8e372c5dc8dab0a6a0eec5d385e9042213bc4eb83bd0eaa224c18987130dea370c6cb86ce82ef045c4cc89971326243c18d8d47098221ac13b8177031a263439d88dd148a195c5dc8b1f1666263445485ed022e26646cb86ff17e609bc48485f70be232d41fe8d1d019e33245fd8c07111e143c0e787c5181e00fc3ab8a751a0e03642758cbd0e5627140d38c2f0421069e68884ef1a4a275c4cc8d9709b614d4208897b0356128c29989c082ef264c0bb81a70e7d05de4cb85351b562c7c37f8bf304de24242fb85f11326045c4cc831b10d609dc65a83fd1a8e372c68e80cf19922fec603888f0a1e1f1460787571a0e365c275841302ee2e9c2ad8533096e1b7c6178a6882ef2fcc66481171b96265c4c9890f13320c6c4358277196a36ac29a8c07163e24245fd86ff04de17dc447850f1b2e) (ReplayFast.packedGroup 6 0x301c599898d11520cd43f383390d5a34746a38d07132a265c4358535199204bc4ab8c2f131e2e9c534849514f60e7c54584eb038e0f244eb8d25077a10340cc412f931a264c2b58cc90e760d9c5f98c07163e2ccc45483350fce171c18d84df132a265c43587c304520d9c0e78d9702b6143c58f86ff17e609bc0298339120e0dbc1fe86ad0012137c00f8d1d1a8e341c4ca899710d614d46178a69073e20d427589c5031a34c4699884b0ed236ac19083ff0282192c24d864d0d3204bc42a819b041508a64c785850e3e23dc2ca851304d106661b686f50626365c114418d9b2e13ac4e288030ace275c6d5897b07fe1bd40a0821f0b261ce4389414986f6007c238814b051e052411a8199084205020abcd071a3a32d458f86ff06ce2fcc137805306de0ff42878c071666263445483350fce0ce43568991120e265c43589e3174e125406c839f09d629ec4c784df039e351c4ca80090a6a06344c98ccb0536186c6178dab02ae069c6cb881d13ae13444e28708831b265c43585c7077500264cb886b0c520d9c0678009132e2644483829f133221ac4da8a1f1a8e1e544c786bb17722c7c5d385e90a1e1bfc5f9826f00a6301c48487e706720dbc1b48cb50d5a186c4c6818d0b8e1cec06c839504be140c1d885111a1209746658177106a18f435784d713ae0ef434d83f3083e30bc545425f996a0d9c2878b1f0dfe2fcc1378053180e24243f38339031a03641ca8991131a1cec2e38b33019e00244cb8907053e266443589b5143e351c3ca898f0d762e9c1b783690d5a186c68e8371126a0f0461783bb0d1a206c35889eb0aee053c20f853100a2226c30e841b1b2e158412f89c50ef10a7e00483a506ce033c0e78991132e21ac35b89b5131e287c35d883b136e090c4c682778b8e1cec28c421b86ce073c483899710d6222450b875b12ae26d44c78a1f0d7626dc1218406834f332c68e8cb50a1e301c5348357034d055e40185f51a6234cc4118d25109612043c686ae81ab26643ce879b07d6086a004c99106ce265c4ca80090a063474067861b196a143c58f86ff17e609bc0298c0712121f9c19c818d01b20e541b783690d5a341c435827708ae26342e38b331a8e2ee448389990f2a2e9c2f48535185e27ac0a786af077634940df85f5034e08244f2874f0e560db437c86048013241c4cb886b0012228c4c740099b2e055c06a8c2f0012265c435890712ae2e9c6a38367019e186c65a850f163e1bfc5f9826f00a6301c48487e7067229a41ca836f06d21ab44ca85ff1322341c4cb886b04ee18f44e285fb120e14d44c68b330b8e1cec4f583b1029e1abc09389d712f61bd418987130e5626fc48b86d5083e1e9c3c28a451139055e4c88009127a24cc0238997132a2524417886b136a23bc479898d0b9a16c44e4834b1549035606a8d971a8e265400485ff1a0e0d9c2878b1f0dfe2fcc1378053180e24243f3833906de0da465a86ad1322033c30d89071772265c43585c50f2a17ec36586cd174e15542f48ccb14ea05dc31e89c5185e29a441a86af024e275c6838367019e186c65a8991132e265400485c50d9621ac2fd86cd0aaa332c2878bf3180e2c7c48487e714d220d43578bb9120e1e545d385e9126625244178d470bfe1e441da838708b611bc20f86d5122e18440ab40d5985e365c6a38367019e26540048991132e137c18d84c10f221f0c1da8367019e186c65a850f163e1bfc5f9826f00a6301c48487e7067229a41ca836f06d21ab44ca85ff1322341c4cb886b04ee18f44e289070a6a26340c6873b15160ec40a786af024e275c4bd86f5043e1c4c39589bf122e1b5420f8a4510ba035440f842482af341c4ca8b1f131a2ccc454829e8013241c4cb886b0012228c4c74009932e21ac2fd899108f6130461782791a8e0d24004402586360f0426f8dab02ae00943db85ec80130d9c4cb86b71322033c4c68b33115200243d98687021a10920bfc4df0eca1e4418d82af05621f0c0bf42099a3a0e3410482fa84cf1c34382853d0bbe081c22d41bf999632d468e8bb9163e2e9c067861b0a1e301c5f9898d166622a44f5829f083e1c34382878e834f347448b8217034e16a20ddc9bf1b561d32004cd1d06ce033c30d8d070a1e2c7c37f8bf304de014c60389090fce0ce45348bb9174e263c4f586fb0162265c4358629196a053c4ba8d250bea275c48388e911e6365c1b783690e46115c4e28ccb037e107c00486c9042e184436c826703762f2a0dfcd1d06ce033c30d8d070a1e2c7c37f8bf304de014c60389090fce0ce453486fb016232d40a789751a4a17d44eb8d9706de0da43918457138a26545dc8ccb083e1b2410b86110db206fc13340e981d21aca01cc2e700721a222e6c98d0b9a241c39d856310ca26c23c8c31b1055159e6cb88d30acd19e6483886b0cf11d8e4c6885d01fd1a1e1f585548cf3292c34389b086cf0d9c4c644519992264c33c868d08a220d23a5ccc913261d643a547618ac21abc4eb8d250d9e245c3a64567938a159a3a6c9971b2e14d43b1461193ca265c6cb853513be184239cc6af12b61caa35bc90710d6278a34dc9971b2e14d44bd89bf0e99184639586e10d350bbe4c6861105dd19fe48b83bd09a21d8435b83130df21cac4d387388793053c4ba4229937e08a214bc2970cfe0f222b3c80313ae))) (q (ReplayFast.packedGroup 6 0x1ebc4c840259326265c08b8008802f34741b884510c361a32004c997001223dc43584648013265c004886b0c510026012836717e6301c58f8ba7069e1f9c287849501b232d437f826f00a60ce400b8d09073e00ac4c9861b199620d435784d706de0da435685e31a8e275c1de80090d360fcc61784ec805700244c889970a220d9c0048bf3180e2c7c5d3834f0fce143c24a80d9196a1bfc13780530672005c684839f06de0da435680251a8e34742b0837109d6275c1de869b122e34941e48c2f151500261b389970a6a00945f98c07163e2e9c1a787e70a1e125406c8cb50dfe09bc0298339002e34241cf802b1326186c66588350d5e135c1b783690d5a178c6a389d7077a00246178a8b083e073c26f8d970ece0a6c6d5402b86ce073c4c78025098619145f98c07163e2e9c1a787e70a1e125406c8cb50dfe09bc0298339002e34241cf8991131a171c1b783690d5a0e946a3899710d614d4482803f008e16c43bb885d185e2a2c1e485e309ae275c1de819907e626d42b5873b005623cc10980d3072e137466487470965011e6a3850f1a3a15841b884eb13ae30bc1de819915161dca01fc991131a171c4cb886b0775005e65a83670a1e2c7c37f8bf304de014c6038ba7069e1f9c19c849501b20e544c6836f06d21ab44c789911a8e00944cb8047002e00fc1b381cf131e00944c6800913220e944cb886b09be0bcc0798107131a171c012800906ce265c31287470d7620ec14987be820f16d44da8277143e090c37b40f39322265c4c9886b0b7623cc4c6885d0eee24142d885c7084a16fc41485ab118a194c31640478a0634741b880471326332c30d88350d1a226c61785611516275c20f83bd0c5e349448b869a808f26642428905132e25242e3886b0a161c6c2dd879d0f3623cc47784230b1a0c643f987f50ff22564286838511e217e40f08557081500e639d86788057263442e8ce1135603cc2c987a50c15005e4c8898d007e00e4015898f001216d426f8991131a171c012800906ce265c435873b002e168201fc367039e263c01284c30c8a32d42878b1f0dfe2fcc1378053180e2e9c1a787e70672125406c8395131a0dbc1b486ad1322351c4cb85351a3a0dc402380251322086c499898f132226342e3803f1325011e6178a8b029e0efc14b856113ae0ef40cc89171a4a18bc13b821b048633242bb87ac807f0d9c13c8025061e26441d289970a161e743cd84230ef6176c01f866f078626ea01fc4c3039e27a40b78787033a04f42c74025804a265c4358628804b30bc1b38997132a00942918d1d1a0e32d42878b1f0dfe2fcc1378053180e041c3f38339008e26344548b33007e03641cf8d471322052430d8157199620d43578d250bea0dbc1fe86ad09d6275c1de81a70d35055e6178367132e26644c68485132a148c5998bf3163e301c02388a9007e05246838d1d0dfe09bc029836f07fa143c08387e706721ab406c839f09d621ac54583c91a4a17d44eb83bd02ae210c2c589b50ad6146c45d4157922e1a6a0a4c5c71326265c4cc886b0775011e4cb8b1f008e29ea097cd070819041e4cb8b1f069e011e35b8ba6804b04bc4ca80250bfe26446a38b1f0dfe0d9c5f9826f00a60dbc65a83fd1a0e143c603899710d614d44c68b3311520cd43f383390d5a041c30d8149073e234c6178157131a26542d885c7132e21ac42e89b5008e10941bc827711e61d5c40f854482af332c41a86af024e275c1de8199122e1b5420f8a8b092a241c4f18ba682932fcc58f898d11522ccc19a87e70a1e30bc5344107932624146648b1f0dfe0d9c5f9826f00a60dbc1fe850f180e26344548b33066a1f9c19c86ad132a17fc0e78d471a0e00244cb886b0a6a137c00f810712ae30bc5d38a69092a0e7c54588d30792049c4eb83bd0332245c36a83970f0a214a083c31b132a265c26f87c3131a264c42e8777120a16c42e3899710d626d42b584250e7623cc33d881f1052153c0d289dd020d04be0128991196a26544c68039199600ac30d8b1f0dfe0d9c5f9826f00a60dbc1fe850f180e22a459983350fce0ce435685ff039e351c68384df185e29a41cf88d3106a1abc09389d7077a04bc5d3849515160e5c36a8917039e265401c84df00120a6c6cb81ba825f00244cb886b11ee142444685d08073265c2e286cd0d9620da015c9970b8a1b34365862c804b055c65a8b1f0dfe0d9c5f9826f00a60dbc1fe850f180e2ccc4c688a9066a1f9c19c86ad1322171c18d84df1a3a073c6a38d070012265c4358535120e1cec097861b078230bc534839f09d600944ab85fb131e2e9c24a8a7b15160f2469285f513ae0ef40cc81a70ad61ecc44887b50ea218642e782cf00710096097898d0b8e0c6c26f8995132e21ac3e1820b1a0e347458f86ff06ce2fcc137805306de0ff42878c071666263445483350fce0ce4356812f185e29a41cf84eb1a8e073c6cb89c5063626544cb84df0f860f04375800904621cec2e3886b004a34c46998149109636ac0f183c9151612545d388f7051611da012c44f06ce073c0ad850f163e1bfc5f9826f00a6301c599898d11520cd43f3833914d20e7c483836f07fa1ab400484df003e34746a3899710d614d42b3818d004a053c2db802a8417263c2c288f7075e11da097c907163e1bfc1b38bf304de014c1b783fd0a1e) (q (ReplayFast.packedGroup 6 0x263c2238165130e119c22a81fb131e09e418d84df0efa073c21f84bf152206cc123821903021efc3e6803304da19f2004c9910982002438f851908f500264c880250012001c23d898d132e0fbc44183c1131e111c26084390862241c28c82430032195c405826511fa147c2b68a1105aa0b5c148802b078900660038991004a13fc260800908f6146412189070872006458f86ff121220cc5d38b33131a22a411285f1185e050c1b48023177217a40548723132e14d46cb83ef1b56220c5368d07132a186c4c784471a8e34744f586fb016213ac4e28755008e34743158a450f3e32d4508814f12ea126c69288030e65011e66581c70eb2275c35786cf1a4a1cbc10f8713139e370440e815711ea05fa015c223117900664c880070012265c0128a6d132a065423d8023131a13042188907133e146449686cd0031008e4c684c1057d002600384ff06361f1c4c689910012265c003802514da26540ca8949126621b427f890706621e44260873b07be1464358892d0d9a008c21a801880471cec00384ff131e241c1da8995088e1fa421e80231042042c05282750556166c2d381868033265c29a80071b2e351c68e8c2f163e1bfc484883317e60f642fb814317722e9c2f484ff0f220ed418d8a6d09be265449989490782099c2c087231a0e186c23786fb016213ac4e283f1196a053c4ba8d25128e275c4bd84c112561cec2878c0703b21b2410b89bf00321cec4ca8949020a15ac52289410bba11342f38118803306fc3708dc10bae092410f82f91b5605bc1478227003100964c880cf09820afc4c640098636001c27f84c10d7e18da003c007133217bc0044021847a20d427586af1a4a251c1c6867e803b067c0d082d4800f001c1b3898d004a2644015898f0b8e00240e785790aed001e06c8009131a0fd4012801d0042011c4c787070276041c1e0831b0dd62644004898d0b8e265c4ca800710d6241c04e80c709f617ec4da857910ae067c0d0819704b6192405a40c7932a001c4c88367132e00240ca898d0b8e1cdc023809d1b563474083861b19962c7c4548b33066a1bfc5f9826f185e0f643968d070bee050c5d38a7b02b208f41e0831b0dd6351c01282270f220ed406380090cae241c012801d0042263c383813b131a089c4cb886b01da16f42ae86990206046c12189a10336067c0d08197079a169405a825a818f14cc2b340b5818e120c467815e813b009400e8021131e1c1c09d8009074e067c2bc89a0808f0094083898d166626540038ccb13222ee40d580090e6e241c4058b1f0dfe0d9c5f9826f11520cd42fb836f0e0a221c14a83691092011c4ca82270a66241c0048367132e065458f88a9066a341c30d870510d614d45f98d1d0b0e30bc08080f311462e9a00cc31b0782263426d886706b6081c2ef809d0d2d001e4c68107004a089c004899707820c6c4c888fd000e11c414784db02d600244c68025044e001c14788fd08e21cdc2e38019132e0d941ad809d15061db446580b505d21eac27082de800f26342e3800908a611f4482899710d611b422c8a830afe07c43d987b90a0e216436e88eb1192035c47881830206001a083c0091326045c4cb4101910e1502079c6ff17e609bc19a85f70286351c09f81010eb100960798025020e26420a4c993058e054c0f6413f847a200c4eb83bd0d5e349448b8198804b063409f80f3004a36ac1e08149008e03ca0a4c99509860e944c884e30a72052209fc0f3027e00220c6c0f3001204fc4c9416f89b60c6c1e0859881e703cc4cc85ef0011055e68e8917042e208c1bd86c90b860882079c31b004a36ac26d898d0012265c4358157051e0f042ec83c506b602744c885c701e61cdc23886d1046a0b7c482842f0a0a114c00284e10c26185430b8a830f661ee43c5864f11d6257c46241578012265c08b899281e700243a183d507260b6a012c009131a0fd401280f31322041e4cc898d001216bc4cb87370b8e16c412c86091286188439e40f3804a03644c880f3131e264c1e081490012263439b85af0b8e18242d8830f06ce130c4cb886b120e09dc0e7804701ae17cc08341498012263439b85af0b8e18242d88971132e21ac48382c904ee0e2c06b8775117d041e29c88e50da103ce012813f001103664ca8047931a00242d78971132e21ac48387430e8a26442e384f50d82182447988ef094a035c38c8621117e1d5c369824b0ede1bf429081f0804b00944cc85ef001100fe48389fc804b2634012802b87ea0022012cb1f174e29ec015836706e2009430d8d1d0dfe2fcc1378b33131a22a419a85f706de351c617814304fe123439180d91a12161c6cb89c5007e332c023823d0ec1036658f86ff06ce2fcc1378b33131a22a419a85f7005600946178143174e29ec246836f04fe1c8c4c88d4706e2186c68e8009132e14d40ca803f19960d1c3468047113615844eb83bd0eaa1bd418987130e56365c3674047963e2e9c53d836716662634454848d132e21ac023403f8012045c4cb402b805626341fa800880572c7c5d38a7b0056341c4ca80250c36347437f836717e609bc599898d11520cd42fb836f185e050c13f848d0e4600fc665823d09d6351c68e899710d618a465a88350d5e34944a389d7077a365c23c4047906a18a465a403f8012045c4cb402b8012265449989971292) (ReplayFast.packedGroup 6 0x36ac147828d054a07dc2d98071046902564c88009133226343ad80b5012a1b2c1ef40959322006438e8997001226644a4898d004a263c00387890102285c4448935090a1d6c21b8309012a1cec2b585a10a321ac405187190e4a2a343fb80d3047502d658f86ff1322006438e8bf304de014c1b78c2f02860da42878c07001226644c684130fce29a43918025131e20945d38a7b08de1bec00b8371132e351c68e8d0903ae365c2b089c513ae01ec48b8d2507920fc465a40b1828207ba040c991001226644c6875b01021b2c1ef4081801226644cb804d163e1bfc4c880190e3a2fcc137805306de30bc0a183690a1e301c004898d08261f9c5348723004a33241a38017000e0c1c3ad83711a8e34744c78ba70f12209453d846f0e9615844eb83bd0102351c0128c2f0a1e301c4c880190e3a2fcc4c684130fce29a458f86ff04de014c0a18cc9068e263c4128ba714f611bc3a5856113ae0dbc1b48723002e0ef405840819a120754692891700f602046d540b19322006438e8c2f0a1e301c5f9898d08261f9c534898f104a2c7c5d38a7b08de1d64012800704821e24183875b06e2351c68e80b113221c744cb80090dda32d46178bf3131e209458f8ba714f611bc0038165088e1e244c68999072e0bfc4d6873b07be168436680a305ba155423988d481631d246928917016202046d540b1801201ea04ac99903a215f44e3832e8103139c4c8871d0e7615ac2d0836b050a0d7a026c905010100960128d07185e143c603899100321c745f980091332263420987e714d2145c4c7882511522ccc58f8ba706b211bc4cb89950e76267c36580b1196a0f2437f826f00a6050c37d81d71a3a34944a3836f06d21c8c2758d4713ae0ef424285c7000e006423483c1132200244cc8997133e1b3436581d102ca21b46a385550d3a149c12187190e4a215c4778489122e01ec6d5828f0296139c0fb845d046a0f1419e804d054216cc04a8984804b34746a38c2f0a1e301c4c880190e3a2fcc0048999131a104c3f38a690a2e263c41288a916662c7c5d3835908de265c4ca873b133e1b2c0588cb50132332468383c90dfe09bc02981430df6075c692894706de0da439184eb13ae0ef436681d1000e05943c485c710da14d46cb807b137e36ac35a814b09ce1b8422e80250aaa1b6434e85270d92090c42b87ac803300244cc85ef003102c64ca8949025502a62aa8428810310a42a48554803302044cb8019126a02a450b4019985e26345998517174e02041e08d47132a341c00c800913322634394899080332fcc4f58d971a3a30bc58f89090dfe168c5dc80190252050c287898d1152301c59980091332145c5d3850114d21c8c30d86fb016213ac4e28997129215ac4c8873b07d612142e3886d122a267c06a86ed04fa1b342938cb5129e1a740ee88f307921c642448d25024e082448b807b1b5625b414784e7116e1c54213831f0f960d6c2f0898a8153001c0048999131a145c4c784470ad6264439d84850b8e0f044368915097209f421d869d0d621aec50887190e4a14c402880d3096d02060678080814b245c04ecdab00f5020600489990102263204ccd0703aa3494097408193221af431d407b89a2265c6cb8535139501c60198806808f001c4c7816505b208544034023800e263c0b284470f12265418584c30e06020438386a911b1002e169800a80331cfc42840098012001c27f8991003229b44ca81c91b561c744cb85350f92365c6a38d1d185e2c7c37f8bf304de167c5d3834f07b229ec4c688a9166612342fb81430e46341c0118ccb068e17ac27589c50eaa1e441d5807b0f12263c21681c10782186c18d823109be073c0d8818102a200cc0de849d0a8e20d404c86af1a4a251c4eb86cf0e5e087c38989cf1b82207448b864b035201c2011c007132213fc00c80090f921e441d5859f038210b402381c9132e21ac26089050045011e0038789131e0f0418d823109be073c0d880470b9d01ee003859f0f12263c27f87c9085a07041e089970636065425584a10b9e08c40d88047813208540c04019808e264400c89970636001c27f84c10f8e0a9c23189950b12263414588830b2a05c438f8007085a156c24f85190afe25ac2cd87410e62213411b84930ce5011e4c880191326265c260802b91ee153428e4023931a114c39b8007131e111c2b586570c6614640dc86c30d8a1c64392818101a6155c17a84828033001c4c88009132e263c43584611326241400c81130982264c4c687370ad618cc25e86e50dce04b4541401980322c7c37f899100121c745f9836f04de2e9c1a785f7131e2094003899709fe29ec44382950c3e26344548b331b2e11846d58789132614d42608d471a3a301c26f81cf054e143c3238c2f132a341c5348a8b004a161c36f81d5138a200c69287550e65006600389910012265c27f898d1326263c482886b08c20c6c260802b074a0e740ba822d132211ec4c88009000e00644c78993011226343c480228057264400489970032001c044898f131a1e244c98995032a1cec011402586f621a414e853b0abe184c3c087cc8047001c38e84ab0942007c24c8165088e265c18d84c107e2267c35c85190a9a07d43ce8921048601ec15b85471216012404c809b03d2173c1c486768033263400384ff06361f1c00384ff0f12)))) (q (q (ReplayFast.packedGroup 6 0x3fc400818a825720044c9412981d613fc40089930dda265a08ec0eb07f20fec254811c824f263439d891510da25942ac87628243263439d80fe823703ac4ca830f09fe0b141fc83fb0e4d04660e782e705c20182076c0ed131d044e4cb89490b2a1a7c34a410b92ca244c3a2410988462662016c23f027619c4262802c80c314ec11f87ff00c1028e1a8890d088e00ec13881c50afa079c02181391519015609e880c805f266435e831d132a08fc0e88351088e0eb401d827505960ad42a18061113e024c2c48997027200bc0fa81e7014624da017c9990d7a074444f8139132e0c741e0823f0d9a108c37780010c7e05a40f382ad09d200bc3fe82c100a9041e27f831d0ad1041622285508203186406f40f383a2073c1974051840215c409c83e900a2079c047834481df08fc0b28575067503b611f816501da04ec49d40ed921a1642075c4ff0045012647b80488083010402180de81d3265418a82ec8173265426381fd01720d0206ac9431331033e4cc863f0c7207442748967003d02d606c80ce8157243c473409582660f2c2248262811b02344cc404f8a1e301c5f986e904de014c027408d92ce231a034c13700d225ca010cdab004101c618388388067287c47a88f70cb600ca018c53f0062266a027c0f710e1013646a86f08093263c11f80488097263c0b280388093287c32d86da808f263c223803b02f900e64c7823f0076111c039897f030100ce4c782b5078a04ec0398173040100ae0438245099207f2011c0d9000e008c0198325064e00e401589910012265c019830f132a17143658023000e11840e4898f009a264a01cc0cf0c0e263c28b898c806726440638007005600cc01184bb07de073c04685891266265c435800901b2265c4178995019e001c4c8898d0b9a1ae409a822f0ebe07c446d8130806700ac4c8893d0046265c0038461131e14a40268993039100ae003876b00470c6c4c88023039e00ac0198995131a171c06380d9019e265c00480f105de04d42e68811102613c2019c995001226342d8899710d620fc48385c7018e1e2c0f880a5148e13a44ae86530f8604cc41788f3016a0c8a015c99710d6002441f80c7132e002405580d50149008e0048023132203644cb8007131a00ac49985c50212074436586cd0292167c3e4898f0f1212642508033132e2524004896510d61ddc0a987d1096a2504226878a806716d400f804680570c6c00389910056263401c859f0b8e1cdc0e08033039e263400485af12e2263c13c8007132611a44cb84630f220f043ea82f70b120e8c50d815104b614fc2b684e105221f7c40a886f1365011e0f7853b0092011a01cc02b000e264c2cf87c90382013a019c0d9039e2644003802b1326167c4c782790f9210b40e08469131a171c4cb8009098611ac03880ab09b20a8c1788a1b030200cc258804b040608140d7856d007100ae4cb886b012a0c6c4c8898d0b8e265c23185890055013e4c78279000e10b40e784630f221f5419884df05ee0e8c50d81810066151c02787cd03d607940c24095854e001a015c56b0129008e0758995074a001c0118a6d1325008e4c880d9132e265407484c3039e00ac4c78645004503ae00382a7132903a612882a2812b24540048a4b131a025406387dd10ba1e2c417881708390256004898d10ba025206cc991125e0afc4c640d5801208cc4d4817505dd031e004898d0b8e210205ac98d0e7600241bb856310c607741e940a58dc6002204ac00901de03a2042ca1d131901ae2b0806a8103062c07f406b906a3474035405587020d7402b805501bd01ee18f885a80e310044cc406b804a03ac68e8d07132a200c2fa841110d10096683839f106a341c4ca88030bea27342994019824e01ac4a3401794e614ba004c0090a2e2632004c0091332005c4b380710032264c012887d131a24d4183899104a21b1c39b86350101005e03880191326186c665898d11522ccc58f86ff066a20cc5d3822514f6263c0128825129a30bc2c0834713221c7424387591136158449f83691092005c6a389d7077a24d40428a1680e300244ca80710dae2642038c9971a3a00646658d07131a22a45998b1f0dfe0cd44198ba7044a29ec4c78025104a25342878c07024230bc534823d1326186c4c8871d17e611bc3ac86af1a4a17d46a389d7068e24fc1b4884908ae365c1a9800913321cec1f8899f034e074403d8dab09ce0a6a012c009133217bc00c8ccb0a1e26344548b33163e1bfc19a8833174e08946038501067200944c78bf3092a128c1a3893f06d221244c9861b1a8e0f040388a170e22005c61789eb0eb2226c2b089d7077a02164c8873b001226641b889970032264c30d8d1d000e0fc4219881b083e1ac430e85771a4a0a0c05240719a3a0064665850f131a22a45998b1f0dfe0cd44198ba7044a301c2808339004a263c5f9849509460d1c49f83691092264c30d8a7b1a0e05dc22b89951a8e265c29a80091332365c4e28c2f07e2071c0d381bf13ae0842012c009133226343948990803300944c88009133226340ed8071004a26444c68737001226642e38019132e1b1c32a896710da0206003898f088e1e244ca83a50c861f042ba808480e300944c880090dad00964c8875b132e00244cc80250a520132012c00700320204234802511120f044c78165012a) (q (ReplayFast.packedGroup 6 0x30bc534408b931e08fc09c8978806f233c05840238c9a2334435883c80170864295400383ea25f448a8003132a002c011830f0986265c0e982ed01160044341898f006e13fc09b408b861e008c06d80dd055a247c43583a08017036c06e800b02dd00de06d80dd0aaa0932005c991000626541d28753060e24542b281f50ba60d34164873b02ae1964348869d0016090c4ca8307074a25f4043831d006e265c09481470cd21c8433180d30cbe198413a816a806f263c01d844706a2028c13880df055a05a44a280d0801700244cb80b50a2e217442d882b0d4a263c3da82cd09f2050408881d1041e139c093400381b60374005800309fe12b41d040038016000c1118037075a00b401cc59f087600e2016c0db01ba0562005c9910006088c2b281f501b603742e9873b001605bc03183ad022a05d420182a10b3e00b201bc009006e1ddc4e984b4805b263c0b38038802b021c0168998801f003c00a80e8810325f40d3407b92fa025a034c97d10ed014e077898e808f02944cb402581fe008e07580068017008c07f80e101b603742ee80230aca1cec1e989150ba6000c07881f50016009401181cf143e19ac380806d02b500961ee840302ea0482005c0dd01b615540e7859d0155000e48a80db01ba0094001855513220d3445887a8800726440018025006e24542b280e101b603742e9827b0e760d343e5886507a622c445688b3020607c4005844700a62922005c3ad006e00f4274856503ea0acc12982b504ea05d442e83290fb21a2c161884506c60a8434e81cb00d2090c3338978800703f44c8873b000607441a44003804a00dc4c88915076e1cec432891d01fa1a74121834d0cb213a43d08003004a13a448a803700f60f844c880fd0e761a74121831d025e15940fa87b30f6a24dc0f3899713b2020409040038006009403d899713b200dc07e89910e761a74121812f03ea02042ca82a10015000e0d181f108be263c0018047121a122a040c595079604f44bc407b81fe00de004800701d60f82012c99101b6037403d802503ea00da03dc555095a1ea201bc0eb063600dc08340538cca263a012c07b0aca1cec1e985d3132e27640948715063e1a74005866902262662005c73b0ba6066c03180dd01c2036c0b7869d0486351c4cb83ad04f60c742b289150b2e0d340fa898f0076111c1a8890d08120ad404081750736100c16684fd09f204440e8898f132e276420b865912fa1e1c0cf898f1b2e32d45dc897d17e6002c169805307fa33243968d1d185e050c53a850f180e2ccc38587e714d220d444d8457138a265c4ec83371a0e009435789d71a4a06845dc8b33174e05344c7897d0a1e30bc5f98c070e161f9c5348997025232d405680b70036132c23784cd0132095c04e8255115e022c0ce8692834334c41b18917011e1dc404e419f83fe18040018054833b04f40234081922a020203dc0dd01c2036c0b78063075a066c0ab8915069a19642b2873b07a609ec2e9897d0782265c4ec81290e2a0c7c03d84a70d4a0d8416685ad09f207442cf8147131e00ec22382cb121a102415a82eb0c020b9416183630512022c023813d14d61a4c0ef82988337140c4cb406f838a01bc15c419986360c7c2e0899081ff00dc07f4127824e266202ac0551331042e0858998832f259c4cc404d809a26620cac0370331063646f899883170eec4cc4185922226620c1c7e113310606106899882ff13544cc4177855226620b9c37f133105c6495899882df20dc4cc415b806e056a0b5c7b11331057e43a899882b320dc4cc4157890a26620a9c6b9133105461e88998829f00dc1dc414b867e26620a4c22b1331050638d8998827f12e44cc4137806e12c209ac8a7133104ce01b84b28263103c4cc412f94ba2662096c6cd133104ae01b86a2825321b44cc411d90e62662082c6cb133103fe4cc84ff063621ec05f8106819b266436687eb065d032620c898d0e7624a2044c6870f361b3447f40638012140c4cb40378112264408289310d9a1b2c1cc803680c3020c03180de806f04144988089000e0eb44c980cd00c200dc17382b5143e26d2030c089020a24c44cb8061131e23dc23240618112001c1d68105132603fc06689910d7a074401d8279063620e41e0885b092e13ec0648060819b264436586cd011229cc37940618232018408e82b5019a027c296844b123503fe04480071326264408286bd01fe0eb409483030f2104a608289970112001c49881290cb61192094c1050112001c4c989910d7a074407f83ad023a0b9c170853b03fa125c3c8411d827a04744988927056a1a9c15c411d932e264436586cd1262249c04488f509de1d7208dc4f7145904164c8893d07be263207fc9910486263449e873b0d3901e603c81e680df09d403740979326186c6658cb50a1e29a441a86af17e611bc0d3841f0bfe06b2044c089131e167a044c0eb09fe04a41d6803b088e0ad407f80eb025208fc01d83ad088e0ad427f8105121a26344cb811b081204744a4893310da264416c89871326022423388fb0222220446688cf02820c14095899710da03ac01d823f0236252420484ff023a073c440899112661ebc48382d902ca0eb44c684e911561f3418b809311b600e404b866d0c8104ae4a085650f3a0f9a07fc907025626344c8873b01d624f427f88fb0ad6) (ReplayFast.packedGroup 6 0x4c18c4041802604c201fc013021100ce0098404805b004c096402b80260352014c0130251009e009811c804b004c4ec40218026194200fc01302090076329837d0af6298a00dc98f0d1e06e40b286748033263c383805280270094005400f8efe258a006c9d90199002e4be899700162634003800d1326264439d83eb001e1e6c2aa8a1d0a320d2408685e50a09003e3558992801b003c0038383132e21ac00f800b17720074599870b13b61c3c2878c0717e61f9c19c8369132e1adc5d3814d012e1c8c003898f0076003c009861b0a6a21ac6cb800d19960d1c11e8d470c520eb413c84fb185e32d441a84f50d5e0a5c50f8019138a0ad44eb811905c6065425f801b00f5007e4c6856b0016003c003802113221cec2fd83eb065a0e843d98026801700a44c9800b05a2265a005c00f003a25f40e78007132e13d435b8a1f0cb6263c1d682b501360d5411f8279005600b400e800f132e13d435b898f000e0eb450f865b056a026c1aa802b04f208fc024813b0272073c25f81f3006602fc00f812b03de1c1c27d82fd0602010c0054033847e0eb4020801f03dd00b6300813305fa0c04022804309b2134c005c00b134500ae003897d047e012409d8139075a196c0e78091055a00ac0f7860109220182015c007047e2154020807d02c5007e0e784df003d00a6007801d12fa001c014886b132d00a631489b5143e265c35b865b131e0eb413c82b50136046417382e505c612fc3c187be80430e0c50783f6801f008400781d1132200ac01484f3131900ae010800f03a200344e889910bf6001c4cb89d90de2033418f898d10361a1c42f4021800e167c11f898e801f27444c885fb005626440c6897d17e6001c65a80f513a200342cf898f0076241c0a08ba7003a186c01686db0326265c09e813b13b2140c0a880cd1a3a0e846658d470e5a0eb44dc877f063a0f0459982b50542079c07b804f05ce0f1402c8271185e192c2738d07001e0082016c997001a26440c689070b3e263c0a089d10bf6001c4be898d1372007401d83ad01360ad41738601066e341c6a38bb90c36143c5f98cb501ea2e9c60389d90a0603343438ccb0e5a2ccc385804f029a1f9c53a8097106a365c44d829700d627144eb869b185e0202015c993005a1e6c0848029132e003402683eb131900a6003800d0b3e263c01d890702821b6c4cb813d02a20132013c10f021a180a00ec00d003a1b5c4c8401d93221cd40138993000e263401485d30a32090c32b89070ac61a6427981d1007e07d40158199078212b44da8627143e19a44c78057007626e40dc81e70cea023c00e4029804e264c00383ad13221cd402882510a3200a401981ed0002001c0138993075a241c28a8051055a066419981cf136a287c32b824300ae1adc4cb4057875a1e4427d811b131a263c380803b027201b40b082b502fa053c28f81c31141014620c8a0f10b500ce073838a8057009c4c98007075a02f4193885a8053264436280e501c60e3c4c64027822e265a009cd07000e0ecc4c789970d06004c013806704e20ab2013c4f5132d004e00383b30076021c11f84c3039e265c009805d006613d200ac2ad0a6e040447c4013810e0ecc06f4011931e04ec221400f980e133a006c997001a263c47b84f4801b265c00688f509e90036007800d1326265c355879d0f36054c4c6400d8782001c0078027132226544cb811d002200ec04383b3047e015c06f80bf002605fc04684030056001c4ca800f007625f404383b3047e015c06f80bf001a00540138011131a20144cb811d072202ec06080c302fe00a44ca813d027201bc0f383c504e2016c1a140299132227c54683c5082a061401482d6805700440038027132a265c0078991007625f404383b3047e015c06f80bf002605fc00a800d023a019409e813900de079c1e282e305ce0004138821d00560acc3f1817b04c20a4c02f805080cb001c1d9803b100a265c4be823f010e22643188201151a132410c80c511a200ac0fc83ec80bf094400387170212238c07d85ad0bca1f7a009c3b3007620144be823f00260c3202bc995126a032c003402b876600ec402897d047e15bc02f86bb038a14ec01588a080271fb409c832b11a22a32008c007004e0054009801112fa08fc4ca8087076600ec18880bd100a01fc05c853701be015c05383c7078a07bc0e2812500bf112c350402783a226344c8873b133d0056007800712fa08fc4ca8027132e264408e8577002a0c7c4c6881b07ed009e007800d132604ec003823f132e047444c85ba801f073c003897d132a130c11f80f900be001c0078995004d017e032830f00bd01964be8007132a265c11f80870766264c01984f4804f2634003897d0d0608fc04383b30076264418782ad0202171c1bc81750a6d0036003897d132a0034341800f098608fc04383b300760c3c156834101be073c03a863100ca05e40e2400d932200342e3898c801b26544cb811d131a00344be8139000e26540e5889f010e08fc4cb811d076626340c58993006613d2006c18b001a264c0138934801b001c4ca897d047e265c04e897d047e265404383b30076003400880bd062207342fe80df00ee02642bb81750246149204ec3b300760c340f3809904e20acc3f18179030a264c468898d151a07441ef4099932a09cc05082ba812f))) (q (q (ReplayFast.packedGroup 5 0x1dc0048409004a1124215865d005600da003c0050046001400784f9049e1dfc1e08009004226542cf8997000e00940b28469063e0a8407981390efa051400c8005036a00d40b2823f0efa10ac4c04019885600642e58281031e064417582de8047003c27c8997004226544c8800d00ee093c1e0859f001203b40b28469131a08fc2b9801905020d8c1b980310b9619d4048813d007a013c44b83ce801f00144cb8021132a2644006859f001203b42538059003e005a004c005012625f41e0877f004226544cb80770052093c011859f081200940b2823f0012023444f831f094e04e453584f9088e003c143836306ea06dc32d86748057001414083c10efe1df4150800f06c6027c1354021800a265c1d4877f047e00ec01581d1039615f4186827100ba002c0b2844700a61ef4028802109d223040c48530805700144be8087127200ac005800512fa08fc2b7824107521dfc1e282e305ca008c44f89a302720c34352402b800a00ec3bf823f0056145c4c6402b8016059434282bd01161e2411c830d00f1008e08f8004802300b42e4400983a205542be4007932200cc03f806f008500164c680070a2e263c4c88063132a0e940028993088e1cec2e380d9132e00a40048097133e017c0e8802d0d3a005c121880f107601a42bb80b3151a088c2c4813d00f601b42b187df018e178402288db095d001600489910e76171c04b8997122a008c002805b0afe183c2d580290eee019c0088009012e265c48a8023000a016c2bf89910f0a00a402380490eee22e42b580810e76171c1eb854b00061a7434080d70fb6160a008c04103da01d423a40059322031c0048097132e245401189910f0a1cec0f88005016a00443d383e302da0194001803f133d004600280090eee025c48a8997005226443c2878b118a194c0448a78800b00ac0048097132e245401189910f0a07c400280070a2e1e244c781650e76171c34e8243002207bc03182a5132900ae0048097132e245401189910f0a07c4003873b0b8e1ddc014869d0e4a1c642b5885d01020f6c33d85b90fae05b44d2802b11b62a22017c013131e08fc01d862300e600ba006c0130019025e00983e080c7004c03140918026052a044c01301122662047c013027d023600980ce80ab004c02a40818026042a03fc013032d01f600980a9133101ee009860c80ef004c2814075802611fa037c01310fa2662036c01309c901ae009818080cf004c0bb4065802605ca02fc01302e10176009816a80b7004c0af405980261bc202bc0130aa5014e0098873133101460098716809f004c0a8404d8026123a024c0130291011600981348087) (ReplayFast.packedGroup 3 0x7c00e832d087621ea004c0071322263439d80090022243c4cb806b00f90026002800713220eb4183898d0e7615ac043898f0116265c11f85c700760054138808f0f9d001e4c980050016001c4ca800907ca01c4156843706110026002800b131a145c0454007800e265c4c8800d131a005c02f815c800f00144cb899100ee167c4c7800b121a0eb42238009000a265c4c8859f131e08fc01d83ad000e002c2048025120e009c4c6843b007211040c3822312de0152004c071094e03240178838800f001c4c7859e800f002c0028021132a265c20480250b3e059411f8029000e11242ea8005001e265c0148021132a)) (q (ReplayFast.packedGroup 2 0x3c2aa801103a20054156898d000215ac0f6801b0006196402580170026060a00bc88b031e19d200ac991000e00141d68009132a167c4c7823f088e00ec007801103a21bb415a804d0052009443d84f9087600e404a86750446020c22f80df131a1e7c05782dd00c100464c8834900ae0212007c991000a) (ReplayFast.packedGroup 1 0x589971322000439d898c800300140038991001226542cf898f0076111c11f808b0dda01340068915075a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000840020000000000000100880240004a0000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000840020000000000000100880240004a0000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000840020000000000000100880240004a0000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 55, 58, 74, 77, 87, 91, 100, 157, 170, 175, 218, 231, 235, 250] 0x4000880040000000000840020000000000000100880240004a0000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
