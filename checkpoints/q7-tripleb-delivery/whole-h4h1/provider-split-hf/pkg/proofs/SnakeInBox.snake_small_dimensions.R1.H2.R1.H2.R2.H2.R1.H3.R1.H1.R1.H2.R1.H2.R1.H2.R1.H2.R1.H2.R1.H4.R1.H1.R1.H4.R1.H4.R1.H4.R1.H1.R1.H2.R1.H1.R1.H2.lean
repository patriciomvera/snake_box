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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22f452288c08bc318e431945d98ca622e22ebcded05a237ba1b8cd3106e234ca2e7cdbb1b7a235446b82948b93272407f45bd872e281c1c945b79a0634622dacd79059635ea2d9c90f11d916a670785a88b63264c23482d68b1b163470c45a98b1a385a2d2c8c9118e26922d0c96112b226922cec9610e8225fa2cbc8bb14ba22fa2c9c6b90c65163670983131c29162636686cb04d116063f885808b0f282c1ca45818fde09a22bec7cd0f9e26922bcc673131d15b6183839a8acf1c3c4c845378a6e26522afc99305b627fc16b42db85b6264a2aac6c71331154632189968a8f050410a45458ca61a3a2a0c36f06d60a4a29fc36d09aa0d7a29ec885110e09a229dc7d10f960a5229cc965133114d641785348a6f0814400853590660a52299c653110e18ca298c697146a1a42297c7630a5b232c44f452b842a279410845298f86264a102c9950ffa0814400452786220c3412e452585c20b9c14945219c6a39121f5c3eb18f5147e1f58c788a3b0fac63b451b87d631d228bc3eb18e50d1e1a38b968a230d1c5ca450d868e2e4a284c3471721141e1a38b8e870b0e145c444ef870a2e1a276c385170913861c28b82899f0e145c0438987122daa266c38916d1132e1c48b6689570e245b244a987122d8a250c17916b512661ec8b0489230f64581448b87b22c02240c3d915fd11f61aa8ae287230e44569447b87222b421d0c3a115890f6e1d08ac286932ad41ed8349154d11be1ed8aa284ef261413b44638ece265a228c965084f1ddc45c442581360f3c07d4421863a0972208c64d0d2910263b088cb0f1d0ff66468c8f05231de4148899287d731bc14e8c70804f03ec013810080af0acc02b82ba87c7263c33c8a1f0ced0f86184836b04fa0d8a1ddcadb15ba02262d0808913290e265af829b16c10e165be865916fd0d2e5b689df16dd0d1e5c582b117190cee2e78990866f2d2c5a489d9163d0cae0728b3482f305e45a28b35066205e41e883d9168a0cac57a8b05162e05e41ec8355168a0cac5a38b2b165a2c7c5898b0307c22bca198cb0913ae2c2a195cb3515d6272c576417987c605e41ec8b0707a22be41dd8ae907222b6419d8337068e0d2c1c283310656390c7208a6886570cac53b433186622a121c2c385151d0d2e1a58a9c868f0d1c5564337866e2af219dc389159505e61ec83d106aa0e441d08b1b163a2c245858b0515ea2bdc5758ae515a62b141f5834906762a945538aa1152a05e454943eb956a2abc07543e387b20f441aa8b2f16622c7c1ef8b17160a2bdc1f0cae315b6271456e43df963e2c244e98b0a87b70f6c548829715250f6e19d8a9487b32bec1578afc87a30d541dd8ae686ab0f441ec835506920cec55b8ab915622a945538aa1152a05dc54943d987422b1a1e8c39115a90eee1dd83a107122b221ddc39115ad0e8655f829f15810e465668299159d0e2619b835515750cde1a3833715550d1e1a5834715350d2e1c2834b15190e161c283891c8238fc5334389865629d21c2c33115050d5619b834915510cde1a3833715310d1e1a5834715150d2e1a583551c7e38f45324355865629ca1a5c33115010d2619b833b152d0cde1a3833715110d1e1a383491c7a38ec5314349865629c21a3c33114fd0cee19b8a8706760d1c71c8e3714bd0d1e1958a6c86770cc453d4337866e0cec71d8e3914c10cee1958a6e866f29f4198c98914f10cae4c28a6a8653002450e800a862f002450d800a8627002450c800a85a3002450b800a85970024509800a858f00244fc800a858300144da8006856300144d98006855f00144d88006853f00144d78006853b00044d68002853700044d58002853300044d48002852f00044d38002852b262c4c389a0852726244c2899e84d3261c4c5899c84bb26144c4899a84b7002c4c1800884af002c4c0800884ab25dc005424590ce002a11cc78d000d08be3c58006840f1e1c00342058f0a001a0fbc783000d07d63c0800683e71dfc00341f18efa001a0f6c77b000d079e330800683c3197c00341a98cb6001a0d1c6310005067e3178002833b1604003419b8afa001a0ccc579000d06362a3800283171514001417b8a82000a0bcc53f000505de29e800282e7001c29d800482bb001c29c800482b3001c29b800482af001c29a800482ab001c299800482a7001c298800482a3000c2978000826b000c29680008263000c29580008257000c29480008253000c2938000824f000c2928000824b0024290800a8247002428f800a8243002428e800a81eb002428d800a81a7142400440cf89de0022066c4ed0011032e245800881930a7400240c785360012062c299000902d614b800481630a5400240af84d20002056c25d001102ae0ae8004814f056400240a382ae0012050c1550009027e0a9800480ff04c4000407582560002039c129000101c6058800480df02bc002406d815a0012034c0ab0009019e053800480c7028c002405f8142001202ec09f0009016e034800480b3019c002405780c6001202ac05f0009014e02e80048053016c002402780b20012011c057000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x32a465945098a1214341fe8c968a1b1e8c6524509995232c2276c4ed0a120ff464a45098f46328a276cca9195d138627084ed07fa324a276c7a3194113866548cac87d70fac27087c318bd13863d58c6c8957147c25587c318b912ae3d58c6a8903147424087c318b512063d58c6888f7146c23d87c318b111ee3d58c6688df11bc28680bb16ea13b2237cb99173d0f6e1ed850909c212ac5b943db97322e721ddc4810f160eec23d83db08de1eb2221c87b0c761b04433426b853a0aec02b844304d51a3614c80950d191bfe6988d330e2e1bfa3bfc9950b3621044004679931e1a7c3bf4643931e23dc32186788da3086c09d86d10d691c464c780390e21234e14d85e091a30a6404c8076916f0a6434646d78dae2662335c1410cd522be38f89908b3b0ca42ce440985821022299c29b0a65060e2fa8a290bf506064c7818113ba060a2e4c5c9020502ce15780b28cf719ec4c7433d867a26523abc29d0ead227e44f89968f1f0b043c748ab8f7a264a285c3170a151c3638689908fff1ffc4ca48a7853a09aa2c1c29f0b0521a616588688f8f1f1c4c948a58f7e264a3e0c7c1132504ce14d8132867f0cfc4ca4341868226521a2c34513290fb616583ec86870d0c4ca48a3853201da450c2970055057e158815e830f061c4c7489d8302263a0bec17d131d226e0c1898e830b06144c74867853618ca130c2c704c12196451899690c719e44c74849914a265a16ec2dd1325211e16a8992907f24e44cc483d927a266241cc32912fd20c649a8998903f24fc4cc47fb92762662385c9371331146614c858e89971c2c4c8448b8e0e26421d0c3290a3102ee26580bb16a60cdc5a48b4b16aa186459a8b3916460e84198cb0906762c2a05dc7fb09162cd419887fb01760e845928b0d09021e2c1dd847b07b61eb42378a9f13722a82198cb1f16460cc41d040bb961202ec585460d9a62183469947098e122642318c9910e3e18c20bfc17f131d206e4cc89670d8e1c3a40bc0c301820972351cbcb0d462f3240ac69b0821204e29881a90d3e0a52408c841108e269216bc99305aa0b5c14080590525202e483880591d2292c47047ad8f5a2aca245c48b16791b963728e088ffb1b9470347fb89162cfa1ddc3bb15bd1e2e3c58aee8fef059c0b484208fdb00e402d82b48fab026c126820a8fa7378c4848de48fa3337c1748ce08def306c37b8c1c8f9f34c441a8d32818b0acc06282b48f971abc0e382950f8b0b0414947c398aa0d6462947bb984e30a460d8c1d181e1ee64fb8c068e7f337c3e98ce08dff210c4d24551872627441ce45498e761c1a250c29d06121e02248c46b122e264a23ec8f70ef90f7e4c983c90dfd0f6648783d18cee23821c4c831105a26921c2c09b09ce082a1c1c46902ca10f21acc73f13210d5632b868e86970e0c41a899485b30b644c94347852e152209ec13d0aa2263a195c3591a3905e61a587b9068e0e141c88b7b0712124423e817906aa0f441ec8b5b16922d7458483df06562c2c5a585d515b90cae5718af706562c245a48aeb01c10cae5828af316062c64595832b168111f623e8b1309420cdc593449189420cdc2488b2b168605e45ae47b997322e8a1a5cbb7176a1ee45d2834b174d1ee61c88b7709de1444266cb9917410e4626687b909162d0c1c8849116591ee65ac848b167a2cd45ab8b4b13b62d22245c39116522c9c1ef83a186922c3a1c8c34908fa2c521a4c48b0f721eec1c883a10f5a0d223ddc3bb15c11ee63c58af08f5b2abc0288ab08f5731841638c628f47326c1608c9c8f4335b41ea8d6a8f3f1e7c4cb8dd911fa376a3cfc98f1bb2113c6ed46e5932e38143728e028f1b389418b8e26893338b41948e2e892311f458c84990f160f4457a447d89221e341dd847c8f1b2bcc3c5caeb013a2bb23c4cb49169618a431182948f0f33646768cef19be33846698a0319911e164ca830904e20d123c1c295055e0a4a3c0c28704d51dfe2a9867a8ef71f543bd477d91d22934471477b8fb60a522e1c5c30b8a09a23bcc7930ed323d447347678a8a09a23b0c9950e9629444014751932e228452088a28e971fec4ca41a98d1e06a43484747860a0bec1494733889e015a398c039060a0ad238dc4e70e361c8e334872181260a4a38dc1430cd51c5e6988d3306e221244ca4711838e05f2387c999126a294449e442186321082380c6e5132d1bfe4c98525052601142af46fd9332259443e89348df70d6c05a83608df321d443b82688ceb19d44c746e5929a266236fc61305291b760e581cd04b91b5e4a4886d127d1b563918243131d110e0588292887f10fc22189a28da3271c0ff46cf931e059435bc98f027606c40c246b5843604ec10046a1898e087c0fe469d8292082a346c1cd00ed19f610d81cb026e080233bc79b0f3a09a2339c525056919be3fe89948cdb22744cb466b8436084a334c20b0422028c330c21d0525197e6dd88cf1b79196e29a835d0c932114323c84b052915be0fd89c303fd0146028856f13251916142837b06b918fe05082928c632644317c6cb0e11187670584e91c19182e4c8871f0c15186e38f87088c1b20f441c82948c1726442e3873b0e15182646888d31349181e2c089348c0b0b5c4c9460397a22f9a300cc1b044230722fec6150c2e16822f7c7111321179640289948bc7) (ReplayFast.packedGroup 6 0xeec3d647838a420eec3c145078a420eec28344cf8a420eec26743378a420eec19b493f82f224fa4d6c52113860eec4d649ab8fa626aa372c7d30dc924e63e989388f171f4c3c54a958fa6248a4cfca5f133d2a4e52f899c9523294428e451f94a2356428f4a8f94be3642271ca5f1b2511762e585cd04d10f2e271845d0796094427e83a0951b05240994a8b84ba1084146835a95071c745414a899322164c39d82690ba2122a2a4c549132117162e2854e950f18046134a7d91de23cc4d24679931e19e42a9869f14f92a1614a89d90eda22fa541c73b0e251d6e3b9875a95031fa43f58268811b259c4a4808c94ff02e4080467b931e19ec53eca330ce929ee66f830519c10df64c9856b122a22aa1bac37506fa268a53cc9990d8e25a44184a77969618645a44349932a34241b883488e6f139c0a5820c8e0f264436389910e6e1c1a53ac86d13b22192539c763052929c61dd85210a0e1a8c3014a6f856a29b617182e5134529ae041821d040129a64c884cb0ace174c2c44a6793261f44676456d875215b2532c58d14c724d4526c5a9149d24f63c8879504d1161e1d68587072d05e6290893d14c62ee45308a4d02f1298e237817894c306e45d24a5f9b0e220c6c4452196da04f45b743bb94be0eec2ab852094bf263c290803f077529466ae83b51ab5293e71184ee949b0e4405d4a4b8d462e9a516ca2d11812916025802f805e228230bc6150c2e2692521ca290bc928fe3bb88c490a70a2445343b5876a214c4ca4a2d83ea22e2515c3c10aa10236436883e80f3023403c43db8d360a521a4cd111a4a34ea19bc349066e0f6a511ccbd19a506e65e581b91799287669883811a65079e32688c103ce1a5250dcbcb0d5e2f3250ccbf317f5192669886491a6507864cb88730eca23d40f0475b8eb61d5a3e0c9930f82290c2944a1797961aa45e64a1390ce09a2505cd291a7d01e603c88a2938731f413a8c7e809b01344e1428b8516229a1a5c34b05251f7e5fd8c0e83c319b40f088488fbb139c0a587d488c71f7c3ee89a4817b02f405f825c84eb118c13a89949413111c01d82b2940f083c4f0821094030d1c13449f9931e031445b889c8a9f153c1a349f78daa1c324f9c21b028227424f3c25d0dba279203ec31d017a01f24f2c13902c204ca4efc90f11c1276e10e8093041d276646588cd0529275e4c781b5007206024e9c9c70685274610989cd0429272e47b88ec938b09c445349c3805e02fc0b188a0937306c40da8540916f06c40da829280fb026403e88b6936b26644a488730e1521e643c887b04d126ce43c87718ee21d5a4d8cd3f1a820dc46928d071a21146e6c68d610a3526be69b8d4a935b145c693491f9a1a349a48dcd0d1a41245e6728cfa87fb0ff4667490d9972333a3d5ccb919a91e8e3d587a2921330846194901984230e2478cbf7181523665fb8c108f071e0c5f344a989522f0a46bcbab178523562548bbc90832eac5de47cb8f86247c69c47c38a2e246c69145178a2e245c687451789c2243467e44e188f62424673447b87fa1f0c66843fd87fa11ec270851719090ff61fe8cba88f71eb423d890118951eb63d688f118691eb63cf88d918451e7e3c688d718191e363c688d517f11e363c1884117d11e0e28387ad17a5141e2548507177d12a626784a9175900ae14b804b00550c1618287d90fc20bec3c145e18d5206fc3e5459393221cec2e987068a2321c414d86530c76164a282c29b10f61b2c2f042798a0a09e21a4c3490a210f6e1a48b3907b61e7c5a844cf8692133c3c68b3a8dcb175c37249398bae24e24d5c931127126a66db8dc8934f36e46e349a19b6e371a4cfcd951b5126766ca8da69337355c28f498d9a5a35124c5cd2f1a85261e6968d42930b340c68d498399b633c24c0ccdd19e125fe66e8cf292f3143466243eb987e0faa4bbcc4107d525b660c8c2a929b305c6154945983230b249fcbef180505e60bc8bde927b05e45ee45119672133a1a4c51106922c42288cb0d164913be70e8498899b387471040bb81762f1a237c0bb178905e605d817917910e462378bae817724f4266851109de02ec1c88b78927b11bc5d9493b88de2ec224cce1f09311636708858c8dcb380437249399bfe1b923fecdfd0ff924d66fd87fc8baf375c2eb49319baa175a3c5cdd30f15248e6e8878a8f433734360451f9ad2147a28ecd670a3916d66b285b50f4235ca2dac5b51b01247e68f891b9a16245e67c890d99c6242666687c387fa32da286cc8b0a191426644850889db321c27647a3990613821fec5170f861e8c64083fd19211e8e3d18c9e8f8732a465543eb98a20faa255cc4f0955120662684808f57312423d45179202145c3d58c470f86315a3d5c7ab18c9240661888f1983e236660488d797ea23565f28841979e1eb65dd850789522ea2267cb4f07b512a63cf87ad0a0e133c5b88b4d09511eb65cc8b9a8f3f2cdc3c6cb0d16410eee55083ba8a432a7c1dd44998a4212643c68e2a8933126471945218a421e7c3c68e288f3f126471845d78bae37ac3cf8de08baf175c6fa478b8f1637a43cf8dde8f17175c6f946c18d82379c3cf8ddc8d83175c6f8451f8a3e1e846bb451f8b6a361228ec51d0f4235d228ec5b51b05146e28d87a11ae1146e2da8d7e8a1b143428d83fd1931146e3d18ca68a1b))) (q (q (ReplayFast.packedGroup 6 0x1dac09e819f13260f3c2e18b8f043a01a20f9c1f3047228d2034ca350522264439d84cb103e090c18f820100d20d8a5c7c999171b1af44c84b8b847e29aa5c4c15d02ae04f444f8aec831304ec0c44b87879202e41cb4b8587922c3e05c839a8f832c3c3e041f582ba055c1038841177207d45c1ca3515db27644cb48bd863e1f94576839a83eb09340e882c105221db40fa89930782013c59c82db117a069c17386570cc227425c0c6610429081e267833083db07b41038a3496ff15ac42e87c896fb30dc674848114452dee48c8cd696f31e5c3cc826896ef14941168a6c899f133c19b8a7716692dd601c80291135291e45f8a4711812dce09e866c96e3045c17e83ec96470e8c59149d389ce274a5b7c28f09ce2a8a5b6c9910e3a1c225b5c9910d7a1c225b4ccdf0e8e33825b3c09b14092d962408c25186d2d8e66f8a9919c12d8657d8d9e940b0d6c502835c868b0cf4034834489032c8424047a396421e8a255cb21095525de590897687d72c841f5447b964211ea1fecb2107f9138659084e096bf1cec3484b5d84fa229a5adc87d120a23aa024c0c30092228241fc999129e1f9441f478799b21e1a5acc7cf1a39286661387bb0dee28625abc35909952c1e2b08b06964f11243a84ab18ad61cec0d44a5599be1f8467048bb9172295445d453792922ac206fc5371329020e04180de95971124223896d131d14de5658536905f26544178b2696ab04a409886390ca22d0a5a9c21f0432268a082c08f020926fe10d8143156d0b664c982dd137e0b621dbc99308e2013c42343b1876e0ec25a8c31f10612d3e227899711ee263a5a6c09b078a0d6a590cc450486310a05dcb2101762d1c5e040bb81762f625a3cbcb179a27b45dc4b4599ee0c7c67a454f8b9a153a5a1c87914252a3601f817b056e113c22388e287e7072c1f98a8c9683124422f88c0967f21cc4cb4a3d933221b451e427f84fe229a59ec907167723d44764a4582d229122e8c5d10ba609a259cc993009e0f244234b37836e06cc4d14b3385261984042806700da01740594b31878a009a597c30707822c6a596cba711ae263c5ea8bd703722ee44204b2b9a7634f43e78d1d1235218e4c7869b0c7a218a594c03f068d2c9e3b18a42964b19dc56e4b238756268a58dc3a5073929d65408b1a94e71d0c1aa496d932e25244ec8a75158218f4539494583fe271c1004343932a0d0c4e383448f7325b44a28c1b183a304c3dc4a97801e0054210828707820d6a51ec9990e1628f440f4a9386761c22537c43f14dd267e54b899e8a3f147c4cf44ed8a3e2a4a240c48109d911be2378bd8964302ec5ed499f89c6267a395c4e31b4914363958d371aa1142628489c30a1a331a58ec509198524662848cc08e5716d454746ad9aaa2a42355c371132a192435686ab0dfd090e121872b131d22f62f18993118222f448c829105a92c6e09a8af494eb29d44cb4a838b8e2a0a522c0b714891d6e3c8875a953b0f041cd408d811a26624d9c7ef136524de4cc894910da24da297c52f132d17163cc85c487e30fc454e4a998fb21d1c3f08a9884ef09d413b48d79276235a58cc965103d2c5e1f883f304b92c564a4899896270fc44294b119aa62a42587c67713252c364398949103d2c2e3f28998961321f44cc45c58ac61712583c69f0d252c162a58346937b04044de810296072a5c5494b01996a32f257fc5070f06180c0dc8bb8820b04044df810480bb017403181fc95fb34ec57dca8f1a9e16d257cc01f002e19840478a0680db01a403881fc80cf019c03681fc87b71a7c1ed4af796962d240894af58df21d7c3ab4a638b1a1e2c5314a0399be280c67049af935e146a579c9910e6a159a578c65f1b5e36646cf4aef931e061c4dd818495db0e944ca4aeb9322122c5178566884f24142134ae9920e2382573c0c905252b966078c248f0f1e1c533466184361982571c86d13b223024fec99305b227f43024ae192ca1b5a56fc27105792b762b48adb8a9a0d1a56cc4e70d392b5e09c818893f70adc4fd82b495ab025c45143b18762268a569c0c50fda0a4a568c4e31b452b3e4c7816715752b364fd83409597166c14a49cf81f6273c07e4ac986c227f41af461b8c362642519ca33132d2b1e148828f146b230c51a88bc958b026c1b04ac3808a1722560c997129221b45194abf8e3e04e44c74abb931e111c55d4a33913e28cc4244abd853e0dec1494abb807605fa55cc7750ead2a6e4c88a9b0ace1b1c55bc2131392083a559c3590e6a2aca55ac91508a12ace04d820a956321b44b28940955f026c07e4aad84e20972555c0ff00be03ea554ccc9132633a4675873f196a2432553c10901220402552cbcb179a06fc0e3829295470f3c4e9c09b06b51e16184827113a61e1236fc6110dbd2a860bf80a711392a7e13982ba821b043408789a2953b0c2414689c495370d6439a821295330ac414a4a43932a290c3ff4a9794a2266a28dca5f14a2146a3d0c7d30f4116d652885b49277148449d47a393861e8a276c9c309d914264e1850892f3270c4bc446f8a4211ba1c8c521072112a61dd8521095102ee29080ba8a2f0eec4e185210a2e348223dc52113860eec23d43fd877614844e183fc8f3f14841dd879e8f870eec4e185210f8513861dd85211386138467d48d58776148446a47ad8a42) (ReplayFast.packedGroup 6 0x34cc50e8abd0c912f9e3b2866e8767265c3b183b297cb1d7c3b9875697c720bc06f438187020a4a357c4e90dad1aa635486af05292f8609c83f297bf1d7c5214bdd8a4a2f6e121871f015508de60d82371839156e2ad8b05960a09a25ecc139026501060a1815e805b00b40204a2587fa245a294c9930a5228943e34bd38fb20a525e8c3711a0d2c862b48b28926b24d45e349c384861c223e5c25506622bfa28dcb4506620954590851b13860eec29087cb1a9529c612a833114e1245e5a28916930b2d144c245b7968a16da254c3310951145e5a2833104aa2c8428b43fd866209541fe479f866209543cf47c3968a09541988b210f85235619888d48f5b0cc412a87ac8a0f0cc4283433786620cda301c2550c0524fe12a893e979f09540bc8bef180926b65a2825506622c844d64bc98c3a16325e3c61d0b512f165a28cfe978709545f64bbf84aa2faa5decb451a0119c65c8867102fd2eee47a88730f2616ca5dbc6cb0d9a19dc4764bb58eee230a5d9c659084d010602088a097630e544ea839c975f04cc40b4bad8c9a23345234ba1811e03f25ccc033018600aa5c9c033009128261d68a0896fb09545a2833108f6245c4f684e094cb187449c8a648157263c09d8aef015607fa5bac55d0d5e2d7a5b0cb4f11392d464a4808713292b2e43e880a920324042404a878cb21a3a534c87d1035298e365888b16a128b6037805915cd27b66648a03199518264cc887d1079154619d83c90b7908de11b82330525133e19d836987260f1212acbe103a22f8a11ccc0718262a1a0f9c039056907c609489930ad21f02034c069133107b64c88b9880d3241c51681a306d226545348a8103e22df44f68b7d00d232d459e899680d326441b4899514d21fa44838a2d03462e4c22e8b1f185e195c60381d117c21af45f9893f0c0225341f5831f1502133c49d80bb17da2ffc6098c27187612ac2848b7d1bee1f9468e8b451a0e351c0f88ce103e634cc706815d02ae173c6d58919130216dc4c381ed19961db456e8a35174e2cb44ec8beb1b3207d40348b03186e23c44d08481121232f43d187870f5634046748d1519fe34a46888d3f1a4a2c4469d8ad115f636cc6cf8dc31b5e24e46e08a6283db36ac0ae81570b9e07cc6998369132a29a43f28d1d1a0e2d146178907145a195c60381d117c2264435e8bf3127e18044a683eb063e068c54084cf127602ec5f68bff1826309c61d84ab0a1207c46708919130216dc4c38cd719da340468a8d291a7e351c588851f13422df447687e915d237dc1e2865903da383422e825513220da44ca8a690fd2241c51681a308ba055c0ae8b7d15d22b2c54083c50cae19640e88551087610cc0f682c1132e08e42e188cb027a263c51a8ac70eda211c0288b75068e19842f38ba08aa336ac0ae81570b9e07cc6998369132a29a43f28d1d1a0e2d146178907145a195c60381d117c2264435e8bf3127e18044a683eb063e133c49d80bb17da2ffc6098c27187612ac28481f119c224644c085b7130e335c6768d011a2a34a469f8d471622147c4d08df7078a07b47068551163e365c2e18ad1174e2cb46d98beb1b8607d40348939186e23c42c684811212293c65e87a30b52334c486893519d2245c3c58cff1a262d8212ac74b075e0954426839d08662eb44c8871f15ba18242654bad965a2fac0fa8c37090232f46698ce919fe34446928d3b15f61cac6d98dc31272163452785a9126a2ea63c58b9f9b8236bc6cb8d9e972729a418f8b8896c337046928daf1a762d825bec991173e241c51681a316f232d433b8ccb13260da44ca8a691bee1f9468e831f0cae341c0f88ce103e634cc0f68e0d02ba055c2e78dab16fa2e3e46d83b296fb2d1460381d117c21af42678d471b9623a46178b7c899f0cc45c48b1f099d2e261d68b8496fb2fcc49f8601129a0fac4bc89830b6e261c49d80bb17da2ffc6098c27187612ac48c8cd719da340468a8d291a7e2c4428f89a11356163452785a9126a2a546e18db315a21cac6cc8afb11ee34ec5968d2517d634440fa8b7d19fd18264c982c106b21cbc39e89d10c12198456382e705b129a61b481f303da290a4f6c9930eda28ca29fc73b14d10da61838369074a10261cd83c486d307b45d4840913220cec5cf81d103da0b044cc86bd0d8e1b2c5c48b9302ba055c5c183a5060e0b04148876f0eda264c1e08b1b09f213f44f6823b01360d8c29f8369171d27b622386d113da005c3394b93920e28b447483d90cb22d3c4c98ba30cc22e4c4e889c706b208045d5c24309952ea62e1898e974700e417389fa97270b045c9866104862e864e88b568ce700e4339440990160e944c8830703a207b404d83c5073a13e427e89990d7a2e2420482910ede1db41b1853f13260da45c7823b04322512204c1f103e610244cb4b9f93222e76366899897372b446d94b999566132a1d9c9971196212201bc3b3006d2e5e36889ec972b24243d14b93858219845c481fe9723155c01f898e971f29b44d1845305b900de01b82bc946715a429449ed8cc20a4c04282008b87265c4658a328a5b04fc149422f86c627341b241f183e208bc51a42398a5a265a0facbf30c022fec5724069866207445f082c103ea180c5e58bcd0d4627b44c78bb9154a2bdc3c18b35011e07440f68997119628d444f876f0eda)) (q (ReplayFast.packedGroup 6 0x1984149856f013e2ada6bfc915117514ce36585329a7b34f457d4d7d9326211c0258d7b938a09726bcc2d90c0a0114025829304f609726bbc7750b120a5c12e8271051535d63bb899296ef015401180fc8c7f016c31f42f9843608745bb82f906020a4a339c447002e006433942eb85d62d4a6b9c41d156d32c665882929a73050469c4d7182821502081c109020521e635e826910f218ec5094d6f8e5e1cf41c44acd8ca6284a037c06f00be0d8219fc995159a0cfa50ccbfb0472305450c4d6d803a005c048854106c135ae1218d6983a21c22020c2930cc201024e9c28d13a5359e18f8d6581720eb42044d63931e06d401a8c74905721742d3882a98df0254637489b9136263a2d1c5a30a3135865528d5f8d46263a6aec25d0dba05241094d5b89d2026c37d4d5983a21af4620451797e6301c30085169aaf005c00c801b07bd35264cc89491a9135563d888c29a9321e438549cf98ce246a089c9970c16013c38f899908d20f24570881b189e026c19d86311aae013c126809b01fa273c5408d550a9a27cc0c1811319ca14946a44d578d5e311467c45c3932e1d8c2e14d5583a2186a6a8c5890e1534de1708d369a9b265c47b886b0ea1352e2db89869a930a0416f423185c20b9c1184d4385060b8416f4d3982ca22dc0d74751932e18f44668750846308c41154d3785020b7269ac6530d3134b632c88ba9a4f0a443bb8b389a47050410d820c820f0f04027809b049a205c083494f93321af44a78cf099cb044c6724d21920a2eda68fc71f08ba1c2268dc0470c09343e40b839a95c326643f28ae0961b2c344cc4c4998920a4a686c22314d908d60b68cf6846308d41188292939f013c12689ce87db043c1f64d0b878e0e5a681c53d157104160848104939f0f3c4e74cfd808e33ee17389fc99f32a5c40b4cf782d6097267ac31f145533ce442875a99e31fec52e870a94631c24518856690372664436881a99d730945f34ce782760a4a672c119052533561038cd499c733b46464cdd8e7e32d266dc1b115dd335646b8c5899a3263c11f8aba999f054c3244c639326332c3e88c62999b149c64f4cc780f60972662c45d16d9330e65e8c2a991f323c27741038122040a1bec9930eee21741be42bd888e00ec15e4cc18ad2153a65dc2910eee2d32539c18b14e532e669d86ac86930d243564cb78e3217da4dbc73b136d32ce58e8cd6996300d40c04caf8e6a158c1aa4cad82ce2f82655c2690ad21cd41aa4ca995420a4a653c96517693296126809b078a300a635ccb518a2320466f8ce118d62432353c5950cdd1a9635286a713492b0e43a8ac299470cdc4204ca199da322264fc3a5176132766958d3e8dcb37043724c9b97e61e7c3008b9496ef2d4c17ec2fd189908ae5bb822b14d9326600f8c97811e19a2629cc53179532565e586a91799156e2e681270ab52d56095815114e91b260a886c916a925de4bb850899270fac2844c9192ee25e2647cbc9099932365de898499172ef468b4c89977a3452237c46f178530f605d8bc297cf30f42554bd797ae2efa294c52913252f965f38994964b21bc5f24ac38fc61dc2531c129164919c65318998889f113c33841f1824e07c23c2c36f09ce0c1c1e08093051e0d9a05bc785132900c605b803094ff1b0c438865511a50d265e88348821b043453f468d82162b0a045c0810d1901ee045807a82c7058c5c94c87810a02ca5d0c7250e321692089c1131741302e4b58c0a990b30944804c4d989a1982641c65308851d163a2885e936f158c347489b830a26dc44d4c8199d62f1263fc73515d50af61d682bc819f034c06789a298fb19141c04c7b860e31e61d2839a8ffb2d2c08c8b488dcb1b943d08bc90ffa31de2668bc709dd31a663487a298eb061c5b945298eda14a2639c8cb0eda230a587c3c5161d31c61e28ac498df093407d4a8582e6055c0ae8a8498db1cac6d94c6b8fb20bec3d188a318d330e44844c67996a264c66587d11819319650b8a7a97a7337c6708a5517a5280e5e28a031551318e6698c5098c30cec2454c5f85620a4a62ecc3b0955316e37c88e898b32f545df4c5793b6149252bc8e514ae238259fcb4f167e23a262ac2e1153d314e2f08bcc98a333a45e24c4f849a1092626c2f716a5312e42086029893018c0388ac8988f27bc1064c458396310e0a287d495ab205c56a4c4183f627740fe4c3f852222e261cc60311e130d61838c338a821c82534ca69133130c64868b63122d30b665f8cd2950f2a1c1074c2b99a63494614cce9178a34425f3c94917cd308e4c9828105c20b6a451cbcb179a2a9415786a88e430d941b082810e4101ee03d88a29843026446886fb00f60a4a4ddc2bb13760ae23d6c7ad0f45307e1ac8735156627bc04d820c983302e42c34c1790e6272a5e8cd131a4a2cac5e88d3a8ba317441348565068d00c6018802a939f026c4e743fd87fa1f4448b4c0d921a245a294c7d90a51302e39e883895e726443638af28a37146c3e18d1d0f9e26ba604c9f30e45218e0478292902b263c47b88629027205414a855d10252c960938b248cc7198c3a84beb97722faa601c6fb0cd12fe6337875f08b92fae46a8bea8ee31d7c3b84a658f1629925fbca1d05262fd6698837b1a652fbe47a879311d914de3f2853697d7180c52587ca90bf217c41c4be99a62) (ReplayFast.packedGroup 6 0xf1463d4cf393321fa46a4494b9296190a678c09b17013396223803b0189023618f8307011a265265bc905194d321e3068a7a988f311c10547c991561f241a382e91b79302e43e890511c12fbe57d8beb86e234ea598c093190d2b0e3cd8ac2845b01bc1494111845a0442488c56b122a15122cec9110b39218627e8b308b3b21842ce4bdb85221ddc1174bb3878a3632598c3c3074129c64cc85810df909ae103826a93d729c43e5898e819b1be4066446f88de2f2c61e8391174e2e944f58bcc9633073461046198c32339256dcc7f13212ab643e8d209507347c4c84a65826a340a2adc12b0ab5294e35e8a829463362c4ca49c792ca356a492c31f0811237669b8992912b33f44c9483b9226302a341c447167d190e4cc883d14a61c2a31fca3113210cfe3f48cf2816702cc6984085810a0cfa30acb191331181e095815113322594303460d804200746b045a389ce0d722c8c6dd17010d0e4ca827306d60d0a2a7c615196d14fe12683c6889f150411743f385ba014c42343c781362cc21c7c9d9052a1dbc51a434f8b22168a1a5cda513290ac6158860c84df241c474426b97d620ea0f7c52503b9078e6a8899883bb264c16d89c105b905de678899881ef14fc4c840e393221cec2c48aea81c3264435e8b6c819f264435e8cc4819b241c3298acd112a2302065cdc11bee299205ac21b0362057a059cd33143a0d2a056c4fd078e0e72053c65915c5027e0b2898e805b2644529899710e600b435e894b107900b66e5831f0fca26541d28bb1086e00b43f28995013e078c042808103de0774056409f878a21cc12187f10fde372c18f87e5132a0e945d88991087610cc21784f909fa365452988bd1b1a2a4c06180c1099635ac492858906b21cec04f85890d9636346e58433085e10dc4ca805101c603ac2a780a7008606946d48214814f36dc053805105f2014c295821500d2196448384270d2622e44c98d7705c60b9409f8073052607ec15780b3019e0f6c11d898e814f0ad45c88b77140219845c0867711ba14ac32c8c3f05b1027e04f86830ad205dc4c986050cf608c46ac409f8b121b2c1218dcb0a9e36ec17c80cb1326211c1488d59131e2b6c2a688f711ba19ec2bc867f027a22ec6c083f304b900b601681cb013e1f9418f8995074a09c44e2834f0685027e40b8aac805b21cc3f887ef1b960c7c3f28995074a2ec44c8843b085e10dc27c84fd1b2a294c0168dcb132210cc217843709f213f44ca83a5071e0cec060809f05f2029c6e3829b0c62205c4c78271138a2b7c01c8343016a1982053c21b043a264c3028d7900a2011414d866104d2153c54f409f871e21cc6e58991086610bc21b84f909fa029c19d838f1b96264421d8433085e10dc27c84fd074a02144e381ff027a033407081ff10e60e9432c8073013e109c40b826f04e22ccc5dd805681c303841ac80ed18c21b2c5dd80f70c7d03864c88085138e07fc066813d06760e9410a80eb177603dc31f829b0c62205c055826a814f1a840fe820118961b2c2c480a70cee0cec1d28bbb14c615a4500898f172204e45d782b2814f264c05389930182372c32c8073102e35f46c78291120e22ea053c0a7049203b45d940a79326085407080eb011e181453680a70a4900b645e83d50792264c045802d132a0e9417c844f132a0e9414d86430e3e23dc31c8bdb172237342bc4bdb977627ea321c995131e37345f789fa889f11746e3402d97de243c6db844f10e6264414d86cb005a2bac62581ff166604f409d8bdb10ce19fc321444f84d2117433b82970ad2298c2d983471156263c2278291027235ea6e6c995006600e412e866104e2271405a83429b8f09a433b8bef056a2e442b483469b7b2e4415a4bef90e62f764828bee976729b430240a7814e09825d7c271102d09ae138826a8c7f243c1348a630ad207c405587471b7503de19d83a50a6609a45318569131e02ac6c38dba819b030406680f713260cec4c8835901da132c5ee860481ef026c10a40cd932601cc04f85251af102b612188730fe21fbc6e5831f0fca26541d28bb1132210bc21b8d9514a602b43f7831f0fca26541d28a5300a203dc45e8a9301d603b42c4852b042a153c32c8db7120e109c45c89931aee011429640ad955a090c6e58991087610cc217843709f213f44ca83a515260e3c19d86cb0b1202b45dd8a630cee15a46db8dbb131e2c84159818104e218fc5d740ad9b96264c4238605052214940568d8107e6205a056c24310e626541d28a35120e233c45d8659153604cc0af8817015a09c453680cd06852ab61e288bc805b015c0168aac81ef0f2407b80f3132614ac5d982149ab308ec6ac84c714d9032e3658677121e298c1a3898f172208ec6ac8181098e032c53689a305fe07c26ddc2b50c0a2e4433b8a009b6f26541398a9f019303241a14da99702369e17c8a9e9b4b09c419e4b39932611a459c4d9d8792013c5554d9989f2142a6cac9911b231b1c63f426f84de09fa2a7c7990a9d363e1388b128497111c4fd4111849604441304d0f8792343a6c6c33b0735362e042836f0681362647b803b131d19e64c7871f0cf1361e29282311b0b02146204c4b8e0220f241dcbb9131e2e943518c4a8bb3220448385d8906f20dc41d89a49b0702c454f410f821e0efc0804d819326117c14488468adf)))) (q (q (ReplayFast.packedGroup 6 0x1af4436870f138e13a419d853f137a348c1494d0d9a1a1492737cd1d13621c5c69448139a3a26344c38d2906e2341c4f647179c5a204c71846a58e2e210c3524629969618a45a44c87921e295a352c6a50d551eb659a87ac944b33244c98c870e7e2892736ccc9132632cc72f4e6b863e26d263ac31f129d1eb66f687ac96c32d8463a4e69997e334c5014e6799ba2892732c021003e2da2731c15302aa383a730c01700322da272fcca119ba27b24a5c9990d7a252a03cc0bd00f120fe4cc8965107d089611282608dc31b846884e5d8d7a266269ccd39052531be40b8c6f04b9396e6288e309ca332cc72849ed997a27b272cc165181527b671589ec9caf2664540894e9cab0c1c64f4e53902e340a64cc4e918111e4600b8c988ebb1e443ae4adf888e0e9456f4c879c3a2e5465a8c0d190e2df2634cc070c0231a2728c7d11941393e5f58afa9127207c4498a349c9b1f3c68e8d249c970d6439a82109c93150418383669c4f32f47134e3980a238e2723cddd18722e546648993181a37b45be4d99997e1eaa6bfc9671afd2fae6cc8bea9c8b387461c8af718a528ce4c989151465350e238804f0792350a721c25d0a4e09fa3aec75d1365218e4318b8097cb213c5f24e379c6e264270bc98f02ca111c4eb4e0f97a61f444c94a7993321fbc53c4d8599c6204c7174d2d968e34b45d34b67851e139c1e78b66950708746c249ef9772383a4f6cca11c66204e4f68cd28d1b0f24346404b80961092353c9950fd61a9a39bc73b1025186603e825c86a704c409a86cd150508d604d87dd13de1cda03ac99100ea263c1838995063e29a418e831902c6097462286af132d01d603a8307132a093470b81d1133229a44f986cb0d9a0c6402783cf0226362c11a8307132a093453489f3188a051472142358842205c0838049084a0f3c5c88031184618642e388af030501d61838995049a385c0e8899914d227cc36586cd063a0c6402783cf046a362c03a89f31b1639141a9884705b6065402c8c2319e139163ea8af9032a0b5a03ac10700ea3114721c9d106a608740f74e17932e0c1c4ca831f126d2d1e70b8c5917ae2d1c6ee4e41972a358461c46158b02185271fc3c100360a042274e3d878231ea6b8cd71188d38ee1268aae836306d40d88c3486f322dc1b98379166d38e6027868e9c6f1c7c2f74e35980e18046078cea9c27384c62c8bd7168e328a707ce0f17822f5c6968ba7194533564c78ba50d463352619c93f1865324e70f8e230f7208e464944a99c1e12a2719ccef191138c66778c8a9c5f33bc6464e2d99da322a715cb1d19b138a648c8dde9c4f246466c446f88de3002712cc3d17fd388e61e8c009c3f30f45e749eb93d6236270ec9eb11e138664f58bfc9c2f081c46b4e15840e24ea709c33711ad382e09481510262241c3b34cc7902e331a042c0851329221e4438e0a957321fc55c4b5192922d42708c8731ba533ce09a8cf29b5321ac5ee455b8252156a045c0c1011529960958a6495ab0c7456a4cc1839636a25d5c33b17551e563ca8cc098671ee46194c9398ba324a619cc3319251de648787789c1f0cdc49d4dcd90e611f2184c3091b99371e089809e9ad732b46b5409190da371a037c09100de03f2488c73b1221383614d8a8081170c440454c6f879231ba705c65315692ae63cd8ab89beb194c2824c6f809e31ba3e2caf70ffa1f143c44d99923e2caa655c9151955342e4ca83070685282613a8765141115b61e0856c94cb05442c08a64995313f46854c63931e09cc2238ca897d734244ca891f17d51c1e4cc89910b8e1c1a21fc43f0569280e6318a0318a12cc610e836f16610bb64c982ed05b9331e2108cc6937b024403789bc9aff195c6bf46e198a232044f6890c899307441ac86e10e450e9e2648241074e3662231c4630afa27ea56ac01300222b5235ac23f0d691a8604386a09be7264436585489be3074419d85489bdf149416c4ded96962d2457b862316c537ae0c5853082030f1408048439a62210c69943e3931e23dc1f14ddb9996264c3e8898285d7274433082ed05d536f62b58dda967326545f28949167134861d68b868213264c1e48dbc810704240414b399a4219ba058c99316720f2402780b10b6137a601d8447075a03126f3c9931bcb0a1c4234d2d97721a8c6ec4c3394323172415c833105527362a08c3309d22732042c541010a0a4a135c26b11e12736390822f139a0a441408d2d170102be14380af045d378e38c872513490ac648388ec81670ac40594de1931e153433d4837906e34c26efc97f130227b466b4ddd840e21026edc85d0c1d317e57b87fd18be1e226eccbc118b1375e5038a86821b09240864825904620944524da591ea3692227c307089d37565f986010f592d463808b510679374e47b88e89ba3233432685969b9b0a1c4e24dc789d220f2339c6d1088e19cc62a82929b7b264c14483b698e721b46394dbb8c9a26da6d4c14513c936965a78d890565363e13989ba9297252c4cc45478436151a41bc8371a65362e33b8c0a986b0f0461a41ef83de264a6c0c3c1073935f64cc887d0c2935ee134893d198135e62238ba29aef2764436889e9ad7139c5454d5b8e7635661ac84249aa3007c01089930a4a0a0c22f82d8883b10746d54d2184ea282268fc87d04dd252e439894a9a07) (q (ReplayFast.packedGroup 6 0x21cc4a4890f18ea0c144c88993132e00b463a83e3129221cc38784e9195a08b2182ca570f3a35f2122caeb03a21b3436583d90dca19dc4c78ba71bba30bc5b28d5f160209140f4c4e7137e07a43f28ac30b1211742b48347165207c426581a90bda0c141258be283d32bac36688730d960f64372898f09ce243c341867703a207a4264845c83d3132c12181e909921622122c993177632d465e8aeb0d9a21cc36583d90dca263c48786830cee07446648b7b1b56197c5708d1d102639bc12284e90d5e31cc0f387e915020a543248d4708ba15a459482af1622132c28f824313420d441d28e550da22b4c21d818086a3351c32f8dab1a0e0d42122caeb048a191604d8993078a2bac36688730d961b944c78bbb121e1a0c33b88ed03a20c7c3f4892915021bec65d836108ba31cc0f38569068e230c51984cb052a375c2f685e7111e212c3308761074a1cc2122c8731326243c36686cb0cee23b44778b25161a162422e896112b215a4265868f1bc622cc4558245146507a604d83c5131e32b44df82970ad235ac21086911bae030456a8b1903d21c42264c77316a90fc60e889bf06b225241e2809b13a60c7c183831908420fc414b84c90b1219145ef49d381360f144e98dd987e2300a6bec70f09d21c2c706822d8e760d64321870b063e0f1404d8c1f13a61bec0a18817078e08b40804c75805a265c4c888730e1e13a44c9890f1b5614dc1e28e6b0136307c37d8cbb0cb2165c6e88a8513b219243c482af1ac226444c98bbb005a14dc1f18cb517e62c7c6968bfb1c2a389450c8e3519922dec6fb89771cee18046038c0f0e762cd41358c851602204c65e8bb911aa347432f8c2f03da31ac6348ba71cde39f468983491a4a147c4d0865f069f351c1a74ba98cb2218a1f8c09b15b20fc25b8c27514851c6e1ac871a9273378413446e590e619dc47b85b28d4f1a9c134402d933200b44c989971322321c3cd879d0b122eec4ca890f163e38545f98e251a5a28646fb8cb51922351c6e68ba7131e1a0c6e58d0919922fec6178d9501c62bac62e8c07166a39dc5bd8601181e10fc63585b716ca344438b891f1c7e2c441b88d0301861eb46d5865f1b2e1b923d6c3c50136022c1d284e7183e05240a1825d051a09c402b8e488ebb171c39d8e808dfb2c7c7228c38887f2ee458f8ddd0c02301c5f98e7f1cf90fc640b83c6805b0fc46d589970cbe265458f8e1517e638946fb8d2d14322fec4c883711a12365471a8c07181e18044c98c2f16ca39b40168d1d141625dc73b85b71316351c588851f13422ee45dd81ed174e37746af83519a2234941a7cafd18da370c49c8c8f126a2ea20f6c86d122a37d41a98677139500b66848bf3163e34b45fd8e151c4a28641f88df7132e26444ca8307074a2ecc6ca8e35180e303c3008993185e2d9473689771cee16dc1a1865f10da24546d58d47177211441a7802d0cb239541e2809b09f213f437e81d10eba1c7c3058b5703da274467884d506a2086417c8b7716e210fa3aecba71bba357c6888d971bb11bf66648bf3163e34b45fd83f11c2a38946fb8a19132e26444ca8307074a2ecc6ca8c07181e18044c98c2f16ca0d3c65a8cbd19a621b401689651a1238d473689771cee16dc1a1865f1b56351c5dc8c4b0e1228c4282871f1b2e35845d38dd90f5a3442016c86d122a329c0168d7d0dfa2234556434f932624544368bad194e232c3bb88870f2a1d742c0858918ea11741a782950a761584452885b10aa2e8438443f1932226546ca8307074a2ecc1f88d030136030c40b86dd195a2b644c7871f16ad31ae6648cb51a5a2fec6078b65197a334c4c98bb918a231ac6f688d49d03169c3088dbc9abf332465a8cbd19a61804603899317e639a46358d5f18d139fe3008c0717e62c7c6348b951c8b285c70e8e4502ba1e22282c5c70a910f8e4c7890f182e0d4c3ce879b0cee1624282863915d619fc1f14e7d977239f43068e469cfb33244c98bb9181a31947234e679992264c7338b7c98632bf469e8a1d1862246a6eccdd9132934b670a8d2c8197370c6cf8daf1ce2032a73dcd3d1b3e36bc6e28939191e24d43c5865f1b8100de17380369ceb349470c4e2d926a323a637c993021231ba372cb9b1b862a544c58afd1606367c4d38daf0dc929865308b468e7f372c54a4227844e343238bce2d0e7e1c5a580cce31b0a1cfe39f8b008d1b02e43464dd986e2262c64e84ed1ce929865308dd88953384c53084a89cf3367c7284e779992264c4c18cdd1c5139d64d08b1113562e6c6478dc3152a24d2286cd3b0a19269e39589a69ce71cac6da4e7195a2269a728cad11b6938fe6958d409c7734a44c64e199a5235026fbce1f0f7126ae6fb89aa927337dc49c49359bee24d2066c1510262033230ac615133118fe272863e97cb2f944ca4d8f804238fa1a9c353132127ae18689c4888b08f44f543a7888a0e9a679c12b19e5156e3ce855a92973944736423d968e3862112c94b132d047e0d9823d048e047c112494b8a7e252a254c4a918b1348e2db898a98eb221c6bd4a03874a363a4decded1c39218673589948f5b31443d68a028c7f093c43043ed808638ea1dfc3bf07d908d612682348a7f266435e871d0a7e265418383a517661c2229fc9990d7a1c7431f89990d7a1c744cb87091036026c12683c518ea) (ReplayFast.packedGroup 6 0x389c43c8ce306922cd473f8d991852349470c8b11133e1a946a389911906265c4ca8ae11a3a00b43e88cb50c022c7c70a8bf31c4a08e46038d2d0fbe33ac48389991c22263c6178b651c4e1e444bb8e291a0e21ac43c8ce317722e9c6ee8349166a39fc6cc8c291a4a3864588899f0ee622d457846a59b562d6c49a8d311a662fd469e884518be228c35243499322320c4cb899515c2347401687d1196a180458f8e1517e6389411c8c071a5a1f7c6758907133238444c78c2f16ca389c3c889771c52341c435887919c6351c5dc8ba71bba2ba44a483490e6236ac66588b5045a2c444cf8934916b332c68e8cb50c02301c5b28cc3139d1cc64cc879d0f36244458643499322320c4cb8ae113322524483802d10d61dcc5b78731051e355c735881f03a222d41a489b70ebe078a4e7cd1d15fa34f428b89ce9c8b244433b4de38eee176433b4c839322266407085cd0676340c4ca8e571906265a66eccc91326378c6f78cdd1445089e2928141044e084a721c907199f21ac6e94af1932e365c32f8e711cf2333a4d5cd2518ce357249acc6d135226ac64789351c822bc439f4e2f9b321b826becd7d16b238ba65fc9f317d12d6e32f8999197e32847068a0b1622147c4d089ab191e24d47208c6d15fa34946148d99185a32d466588f516b530c64cb8d970cbe2e6c7388cce937b26f461448599862056442c4e2d99920c12667c9ab1c8238b2618cd07132a2bf46678859999230c44c947f78cee2c9212dc5c70fed07ce33082f903e5095e12d825710b11fde3fb899094c338545308d2c8e7f371439f4e419b861cfa65fccbf1c5526ae6e589aa99c7338c71d4e2f9c5e38ea706c5b71c7537be67189869bc738bc4c34dd599c6262a6bece2f131535766288d1287fb0ff47334d5b84e6390a066c129019933ce4358b3c998f117c58347f18fe2266263ec08f043a103e7258dd68213264c1e4814b02c604241db8c7d081e279a63ecd571326058c6a181090cc23572469c87311ee31f436588d30d0e159a63ec6770b650216685808490f3252c4f68ccb0ef232d2186c27106191dce4cc894910e6139c4ef879d0f3616240f18e6b0fd636545758235183e2dbc32c8879005912a62548d2c8cb726444cc8d9501362664273828f08be1cc44da81d1137e0c7436583cf1292263c33c871f102a196c52187630ebe0a542c4845d055e298c6f7431d96de0c741e7809b0ee531d6367829297df385c14948598c2e21644344bdf8c9a24540ac81551ba22b8c2748cba96e334741b88a0a906333e46ad47fb93321fec41840cf99e6033a586ca8103c502d60a080b494b321b447a8b0c8d171a2c23486871a4e22e23fdca590ff50c361868b1296b71e4c5ad4b55923e2fba58cc371193902d609d80b4961b1714071879705612c1e4838bac93c3005c4f04ad58f3a1f224f0c01f13b627846044a4b82c6331a3fbcdf30fee152231fc4670c7d26f64de8b948fe31b343f88830822306cc11d811094672c7c5a38a258c162e9a502cbf3166a384c5fd89ad981e10724b0c3c918f11fde36683d88f2338946fb47738fee2e646b547478cae301a398c31f0fca2dba388c1d10b461bf61228a968d4f0d6471c450d97722c7c4c78ba71bba1432352cb7d1235168e0e886dd15d60d6439d80c30095145e5f98a1d17ea1804720450d9872292c37e402d805a2662264ccc9132631745bd8e5f083b18045b243f190b620ea1a8c795109e1d9419f86a6845b2fcc5058e191a6234cc50e8d251096314c1168d10860b39a4688422d98d239a2016cd9510fa264c4c8822d0ab600b44cb8305069f1b3436585890cee2a04592430595d600b44cb8991045a2c7c314834f0e3e1c945d38c2f13262fcc6968bfb1c2a389450c8e3519922eec65a8b7b0c02301c607873b166a09ac6428e63197a334c628871702aa2ee450d8a251a2626b471f873d0e1e13a42b0890f1cd6026c1e28c1f0cb21a4c0ce86a5104a32e43008bf31a5a2fec6038c0f0e762cd41358c850e1e13a470a8e25143237dc71a89771cee33244c98bbb196a2dec6718bb91a3a0d6c28b841d0a1a31b46a38304869f264c5f98b1f1a5a2fec70a8e25143238d46648991132e2eec65a8b7b0c02301c607822d0c521cec59a826b190a398c65e8cd318a21c5c016870f09d237dc4bb8e7719c6286c2b0890f177239ac04d83c5183e19645838693174e066c0cc819d1baa060c606833b1a26351c63d8c2f135a341c71f87c30a362c4469e8da11ce62094182434989ce026c1e289bf0b46281463e8a42860b2c4438784e910260d6c28f841d1352365c73d424589d21c3a116cd95163e38545f98e251a5a28646fb8bfb1c6a25dc73b8c07181e18044c88993121e00b46648bb9132e25245dd8873196a2dec12289911326265c5dd802d10e6252448783590e7608b40e886cd0d961c141ec867707c6111c47688ef11e60c140f8c4e7137e32b43c883f10fca2b0c6b785890ad22ca40f8874704962dc415b430593221cec59a872f0e7a197c6d58bf3163e34b45fd8e151c4a286471a8cc91322264c5dd8cb516f6301c1f18601185e31ac6078b65197a00b45708e6f1bee25dc73b8b0110261b3436586e5174e10fc68e83490a3e26846898d2510e6243c36686cb0cee23b447988ef0dfe197c6d5834e845b26444c98997005a))) (q (q (ReplayFast.packedGroup 6 0x365c3008c07122a351c68e860b0b8e1674488873b0ad6294c3988b5f0a922ac44c78ba709962fcc15886cd1bba1c6439287df11de1aac5b28d4b13da2c0c5058b1101962bf46928e2f18d20d2c40f8c730fd22a044518c9514020b842cd8811151a17b413a876087c3033c1f083fd9bea0fb21f0cbf3166a2c7c6968bb901ca08e462e8e15192638a468389951b2e301c68e898f174e37745028e7f13da38bc7068d25160638fc58883e101950fb660b83530ced0f8657e8d3d1a6234cc50e8bf51236211462f8d6116f9033e4c88511019d0d2e4ca84e91252168463e884d0efe314a016c997132200b42888257132a033e4c889990d7a033a1a4cb111b321b8473a425b962230a410442579332264438e8b6b0676340a104cd2515fa032a0efcd071c5a34941a440cb98da265c6cb865f019506be4c9804519f5042657e8d3d1a6234cc50e891b1096314c1fe40e594c211ba020c9991b2a265c0208e42815f21ac1374041932e1a946418601163e38545f98e250472301c5d38b470fbe33ac65a804119962dec4c987d101ca263c4cb80af15c23424650825b011609340848dab0f2225dc7148d4706e2348c6178b65144630a458c871a815f096c641808b01ca09344c78041021236ac3008b1f1c2a2fcc7128239180e2e9c5a387df19d632d46658b7b13261f443c889771c52351c68e83711bde30bc5b28a231cb61ec2020c0e51906263c4c8899902c6096c045824d074a265c4358905015e2b844b287f10bfa1e743cd867718b6162414d8671169e190c625825d1b6e22341a58271196e1ccc0d7834503be22dc02083ff080e27120d7c66102962a0c1498213080a02d2057c90501ca263c4cc8163049a096c1d2899710d60c1c11a809b078a095c02784630a9e1b7454b827106120a1c05784e9041226ec22789b9059202d40d788cf1aaa396212bcc8301ca08d46d583c50136096c1b88d1d131e058c3008b1f1c2a2fcc7128239180e2e9c5a387df19d61e444bb8cb51c520e946a38cc916f61fcc0e886dd185e09c41f08b65137633743fa83c50136096c18380e513222664126899710d6252412b82450a2e35b46388293145a0fb23facd0913da1ec23f9cc830c022c7c70a8bf31c4a08e46038ba7168e1f7c6758cb519922dec07282351b56096c1b88d1d120a2664126879112ee38a46a3899713e6029c6f787f304b6263c4c88257166a30bc6418601163e38545f98e250472301c5d38b470fbe33ac3c88977196a38a468e8cc916f6096c1b8899701ca26644828235049a27cc0538def1b560c1c6a38b651446396c5b88b110a3e24d457e8d251aba30345ca8e1d17be1f123f9cd0919421ec65b8871a8bfb302c4cc454f93e62732231c25b0d062e8a053c24d1cca39847318b691932218c15780a684af26642ce8905132e25242e3886b18161a0c3be879d0f3623cc477858903c61c3c3f987f50ff225642fe854f14fa17e412b8b9108c5096e12d8773932e1a96435880a84b7320c4cb80e5132a2b8465a8d471322096c3e882351b562c7c70a8bf31c4a08e43c88c910c02301c16787df19d638a468e8d070f6230bc4cb8999132203944ca8ae1196a351c12d82351b5621ac35287728f63332c5bd8ca11c1a1ec46928c29144630bc5b247b19c321c6a28bc1410a8e311c0e8809084b730bc64189971332264c6e68ba7199203944ca8ae1046a36ac58f8e1517e6389411c87911922180460382cf0fbe33ac7148d1d1a0e21ac5b289ed144638343b98d311a6628745fa884b108a2d8c62f8c291a4a3864588851f126a0d2428b850704b62cd23b9cd071906265c4ca8ae11a3a2c7c70a8bf31c4a08e43c88c910c02301c16787df19d638a45b289ed1c1a282c38dcb110a3e30c2352c075046a026c126871117be32fa1a4cd0710b10b3e4cb8b1f168e390c5d340e5932e21ac4058bb9163e320c4cb8907132226647088ba71bba21ac13788ef11e6263c57483490c0238545f98e250472301c69687df19d61e444bb8cb51c5200b43e88d47059e2b844b28d090fe203940e8883d15d630bc44b873b0e7a1cbc5b28d970a662cd441b8e2710f219dc73f8dd51b32319c5818c29123e2d545788b19197103966418601163e38545f98e250472301c69687df19d626444cb82cf15c234244358907133238440728b350a1a321443c8cb51c4e25943f8802d069209bc5a783a518aa351c4c78ba315d21e444bb8e290fa20dc46178dd5172a36646148b191622147c5788b5518ce1e743cd87b71bc61c6c3b340e593222664641899710d600b41a4890704de2d3c1d28c551c22263c5d1873b1c7a03945d58b310da20a4a167cc83005a0f246a38997120e26444cc8e11131e0d24435826f169e2e8c5dc8b1f174e37743008e1517e6389411c8c071a5a1f7c675879112ee32d471487d11c7a0c1c6178b65059e39fc59a8df10d490b3e1b88d1d196a389c6f78b671b5626644358d9916b6396c6848b7112922c44167851f126a26ac57e46a596ce1cec0788bab0da22732167c99901362ba4483879d0f361edc0f18589063e1fac54082450d4a0b3c6c587b1169a13a42ec46a58ece0a6c41843499a8e2ee458f8c83132e241c4cc8e11174e37744c7802d132a2b8468e8d070c0238545f98e250472301c69687df19d61e444bb8cb51c521f444358c2f16ca) (ReplayFast.packedGroup 6 0x266205fc0bf13310d461a889988cb72b2c4cc45fd97ca26622d1cdf51331167644389988b0329944cc454f9be6266229fcb51133114ce63989988a2f362c4cc44ed956a266226ac533133113265568998867f0cfc4cc446f994e2662231c6831331113e5798998881f2eec4cc44078d922662202ca8113310ff62c0899887db1fbc4cc43e194ba266217bc8851331078e436899882ef21cc4cc41038d96266207bc9990d9a1fac0bb403186e6265c01880b78dae359a018c9971c860f8449484e914d21b2c36681d1132e0dcc07b829d0fee1d7c56088ad1152182c1d68993078201f434680b91a42026c65480b709f210ec17b80310cc20a4c081825c81ef0f8449484e903a2265c47b894914d221f41b981e3155a264c089890713960f040c583ad07da21f44cb894907c224a40f189071396062c47b80f7136e2d7c456866287db1a3405c8d21013632a427c840f05ee19821f0c997126e0c7c1b98d64877f39143cd86cd15110ec62108b0e86e701a41a9cae1132d01e603c825c85ef308c46e8051120e114c2078219043e2d4c1b982f686930d244c741af932e21b433c86cd035d0d464b289130e89048e2c48998821b0494091810c817f04f46bb402f82d202fc017434d83a205da1a5c23f02ca1b3c658431d863a349a1a4c23f02ca0d2409d8aba869337a45f7431d88d235d217bc9a307620bdc1df43099286266209bc999103e1c2c0e884e912ce2782039c13700e6315a158c3071455096e0ee83f315cd095e1838860848b02e40414225931e111c01d817c83c3263c11f803b088e2a84569818083bf08944c841af932e27644c7871f035d021612b8995010906be4c78069034a28d434d8775127106961c78068821f26446b2831f129e04261838994820704fc55b40e58136043a067c6fb189102de08186a7154d029e64e8e4d1c7d02164cc806910fa2e3441f4069933236544c880a70e3e01a44c98085165e38f419d8b57152607446c78307132e01045b3809b079e241c2198437035e0c244e68b81027e394a053c98f010a01a44c98e3d01860cec0208b2f09fa095c1d38d8f074a0c1c2238997133226441e78907087610cc21b81af0612394c36e829b02720f845cb80910d9a270a042c995132229a4020899500d2264c04289910226263c1e7804f08d2379c46e8895049a34e404d824d02c61b742c88145149502465bc8cf2810b26646ca8d47132e02140488d971a3a01a466589930fa22c7c6968e15185e324c4c18d071772039411c8c5d0c02301c5f987df16ca252c7068b03133201044ca860b166a26444cb8df510da25242e186a311ee353432d835305621e246d58b7911aa32d445a8c690692032a042c60100d2332c4c987d1163e34b470a8c2f1926260c5dc80e5047231746038d47132a26644cb894910da365c6838d1d0082263c5d3831d1bba36ac042899701232654067408597e61f7c5b2894b045a38342768b11010a30bc4cb8d0700d2264c3e8899914b222d4065408581962cd445a8e7f11ea078461683b318521e246928bb9174e04244c7406980d226444cb808514fe02360378998810b0d2c4c781630082385c04d83c500d226444cb89990d8e02344b3886d103620f44ca8701074a022c0428bb31ad602d404888cf0dd2178a048c041131e111c70b8995074a312c4fb86cf010901a64cb899900d20c1c1d28bb3012218c40374091869601044c78e1700d2395404d824d074a02441a580690082263c2238e17046a266404d83c5049a0e94183899710da252428b8541089e31c45ed84e9048a07444828da91176360c5d44091886e330472989eb016e0d346b84075816a0a4a037c90507d901a64c8834b132e26644ca894910da010412683c50136145c034812902621b2c6fa8d4915d61c3c0488e17063e1cec4e38c1f052606940374069869608d46d589910a7e265c1268999132a252404d85170082029c0898e1717ee34746838351196a30bc58f8e1517e6389411c8c5d0c02301c5d38b470fbe2d944f68a0b0f2225dc7148d4b1a8e2c4428f807517be1f144c784471b8e18fc43680cb15fa34947178b951c3a1c4459a8ca50b8e1cec2b5854909d21abc26a84cb0d9a01a454082430cee156c594829503020abc0d981b7164627e2053c991069626644cb8351196a09344ca89490136145c0ef8d97199230bc58f8e1513220d2c29f8bf31c4a08e462e879112ee38a411a8dab132e09344cc89951292026c28b89151a0e18046038d471a3a01043058a330e76385c3ef8aeb17ee2d9426481d11a96282c51180a704b5077e0ef871f06a6234a0efcb351b2e30bc58f8e1513220d2c29f8bf31c4a08e462e8cc916f61e444bb8e29046a36ac6838601180e351c68e8041174e385c5028bf713da288c66e8a0b16062c440658afd03be26f4692425b9606096a1a5c9991b2a0d2a1a8c99512920d421a5c915132226644cb83fd005a0d2c4cb898f0082111c59784f909fa38f419d8d8f074a0c1c12b83c1122a26444cc8bbb087610dc1848e530b460f821ffc677182d0f865b381f3174604e45ec8945027e090c5ab89cc8697265401689970c0224546a38c2f132226640208da90cb632d46d583e1185e2c7c6968bb901ca08e462e8e15192626544cb89911b5232d4714802d0082196c6d5899910da026c38889491a0e)) (q (ReplayFast.packedGroup 6 0x21429c81e3146a207c44684c8810b01a429c899703c601cc3bb8a350b3a1824538888d0f3a16ca039c99703c601a429c80851322040c03940858c860334039cccb04f230bc0fb8c2d13261f4434d808517e62c7c0398d2d0d4e286462e8cb3049626441b98d09060a252c18c8d471622147c4cb81e300d214e43f88dab019602441ea407393220dcc6848c2f04f201cc4c983c90fa2332c6d58041166a02340428bf3132e078c03485390d362c7c18e868b016211a402785170b6228d411b88cb119e2d9462f8c2d060a12a450c86a718ba32cc4a5824b06320c2427c84fd0cc62bac12680b3008213f427c804f08d20dcc4ca808515d609340e880b51a72044426340b383a206bc33c82af1a8e02cc14982271622151c195851f04110c261b9899507920104042855105ee263c2238163070616f458d8527175601fc09c8b9685ef264438f84ca84f3265c17b88cb119a1e2403989930792010459a808517e6078c0348539163e30bc13c8373132a0e944cb82f711961a8c4c78d0b114509e613c8bb90d1602c42348517046e2e541848073009e01042348991166a02145f98b1f0e3e132c19d8663049a301c6ce8e1d1a722e92184cba7089e387213cc991185e01cc59a808517e6265c0f18069163e235413c8a7918d10bde4c9804100e62cd40428bf3132e078c0348539163e28d4148876f0eea0c745dc8c2f05ee09e43068c95055e18042928b9505b209ac3a38b4085ef01a43b78291132601044cb81e305ed09e6617899100e62cd40428bf3132e2c7c46a8c9b18d22e9c20385550e6a09e217bcc5f0f120b8466382d88497396c1a541f7811a1072087c90515a901ce03981d11322171c0348539132e153c2c983fd0ff501ce020860b131e26441b98995074a02140398993088e1cec2e3899703c601a4575854f173a132c04882431af2315408786d116661c0430a8307052e343c66681a584e210dc250407380d2264439d85c70a72265c48a82f703ee14cc36f8dbd0b56078c3bb859d049601a429c8997122a0bdc0fb85330dbe26443ae81e3034a11bc3bb88b90ad60d4439d85c70f2a152c03984cb0d022e843ed858284970ff41348893157107de4c881f70ab601a44c8873b0b8e07dc3098dbd0b56182c4c78041195a1d7448a856b10ba1ddc1b9899506fa01a429c8997122a0bdc1b98995008214ec3f0819d049600cc1848d3504d10df6452837d1322171c2a7437d84d20c240b48b9886130a74045825c83ef01a429c8997122a0bdc4c8875d0e760a54184802d06fa1e9c29d81f70b0201cc0918aea86fb0c2403487770a7224544cb81e313221d744ec88c50ca60efc5bf4309861201a429c8997122a0bdc4c8875d052a0b04020860b1c2e263c0b2873b0b8e132c121853105260dcc3c28994861301a429c8997122a0bdc4c8875d052a010439d85c70eee078c26587250e3215ac42e835106fa22943bd87d703ee26941848b8e877f0efc4cc41af820606bc4cc44639afe2662222cb39133102360468b35010a2fcc2228b350e0e301a222ca330fbd02360428bf3163e14042228629132e2d2c2318b490c462764020808517e6078c0348539089e1f7c4f78e13063a26445d38a350b460232280ccd50fbe113a046c163008232b40468c6e889f301c4c88662888b02145f98b1f088a12a45d387df180e264438f844e88c702145f98b1f14ee111451243d598ce393a1a5cd7d0a5d08964c788b704490c660538b19132909e622e8e3684ef013430c40d3962a03da062c99304ba3792018cb0913222ba4018899307aa1e6c09189970082095c6b240319322265c1a5865b008219c44c7803b120e118c2e98b89075a0c7c12b80c50d5e01041d680b903a2026c4cc86bd1a422e142b68319132a2b2c0188d1f132e263c5a78d891b4a08fc15a827701060b9c13c856f0cd2140c06982510a01174e1a5856594d22642298c98f0276336a297cd09132a14a61b88d228a2f264c1738d1a898f29b42638d86869701041a540c9932a09cc0648a0287c3263c11f8139159d01d6467807485ef193446682c390d628fa039c127025201cc28b410f821e072c39d84cb0c16090c55f898f128a08741614073932201cc4ca83a51a160c1c48a89b7195e1cec32c82f70697265418383a5161d0bde016860b153a3604056898f18c213e423181f303a227440784073869601cc15782f7075a0f544c881e18ce210ec0f043d5824e04a428b434b86e6306217bc0690d561ddc585882a821b048407a810c8587043c33942258696263a0d2c1a5132d02364cb808c816f0bdc3034073922a049c09480b700e619dc4c889b71162277a039c991044a02dc35589150aca04ac09381290ba632ac39d89b7140236ec29888b1115a22cc0cc829500e6111c3328b2680e70eb4355803d09d2159414b82b30f920ad413a83d510ba14a43ec878f0586211411784210996072c03982430cce2b3a112c18d13221cec11281d10915089605b86ab13222454539873b1b7637ac0c684cb048626dc32c84e913b6089405b8997162a1aac0c689910e76132c12183e1075a0a5c29783b0844b1cdc14a86a9131e0a7c1128de919cd14be2e1852f027a2b3a355c0690a711996332898e816f0dcc4cb80b68d4f30cc6ed410f821e021234dc08517e62c7c70a8e248ce300c44cc46639b22) (ReplayFast.packedGroup 6 0x232446388cb052a187c31089a484130a7c0e2807d00d5080e47a879711c505de26f817683ef18ac31689a483c7168446141e18ca609a20efc88110fe09a20cfc59b13290326064819f04d104de3bb8915026d03de23480f683970c2c25941b790d6265a0d8c31b072506be25c89f1095d069631e82948323130c0c7c1cf0969062626184b482ef073c25d415b941e0e6a065c0cb04d105364ad8963134904de4c987bf14921ef2097c31309e904b614d86370c65048e26e84ae823f0c94193825c822727d436d411189be12ba087c7e30fce09a2086c4af02130c8c190825c820b26240a64103874a0e52080c697144e1a5207bc46b0821039614782d481bb22244458268801725f400540db923a002a001c755000503663a9800281af1d3c00140d58e9a000a003c65d000d034e2df8006819f16ec00340cd8b72001a065c58b000503262c28002818b15fc00340bf8af6001a05ec577000d02de2ba8006816b15cc00340b38ae2001a056c543000500260048523001502a628a8008814b144c004408d8a1e0022043c4f300110216278800881071224004407d890e002203cc485001101d61f4800880e70f9c004406987ca0022032c3dd00110006133800080c30994000404d84c60002025c25f001100160ad8004808304bc000403d825a000201bc0a9000900d6052800480630194002402f80c20012012c025000100b60188997005a02e44c8802f005a0eb402089950ce2263c11f803b1b52161c0f08244805f264c0168031005e265401a856d056202f40d24035805a00c44c8804b0c160f82017c991132e034c01b8091053600b44cb8991078219c44c780d3006a00c4025873b081e0244081854f1c16095c267805100fa10cc01780c4806f00b41d68b87005a265c4c88671131e08fc01d83ad006a00c45048b15120e05dc025843b03c233445b082af16ea02fa01ac031006a263c4c88113132a010201ac031005a00dc4ca899714122c544c8811302ca08fc0f180350892358c0168073132e078c01b899515c201a45048b15089210ac424807900e900d6016803d005a01cc27c863f009a0f040348037132a264408989970aca2c540b28469063e10841a6813919820514041802d036a00d40b2823f198210ac56b40838856089444d8281031e064417582de807b01cc27c8997006e26544c880d315c218fc1e0811300d20d240b28469009608fc35b8225050208bc1bc825b1136227419f813d007a135449e85d080e700b44cb8037132a2644069811300d20d2467a89b502060242034c02d0126077c1e0804d006e26544cb899115c2078c31f80730226282458a8165047e01a409b8b8b063e33d409c8b7309f2111c13b8287045e0dd40db8d89113901e6016828107820134660842104ee08bc0638b5c806f00b44cb83a9009a08fc01d807903a2072c36e852704e214fc0188165088e05dc01b8643107a13a40d88189186901e601681df010e1ad403c8031005a077c11f86a1074e0ea4026852505c60b940398b8b134604e429380ac80f300b401d804d047e01e44c8860b009501e6018816515be0af41f08e1718c6149c03c4073823e00b2034c1d10dfa1b72025c031132e00b4025835900e600b405c856d05ee168c0344073931e02e42b680731cba1c74288808480e700b405c80730ada265458a804b047e282404681cb02ce04e4059808901ba24942fe8082816700b453589c907921a3433e82010526080c14080cf06ba0c7c1bd8a42811b00b452284211711021638680698b9a26542028068810700b402583590d1a020c17b8aeb020601a2041c02d075a02e44c78cd1047e339401d813b01060a4a039c02d00960d64575810300e600b405c856c80e72654585806916ae0bdc2f885eb088a263a034c02d132a2c542ed85dd17f1012e01680b9009615b44ca404b805a265c58a80b9020a0f24346803103c6026c02580e5020201cc08680d701b6035406c829b19522e1c49284f9147a253c38580f70d5e19f40e8829304220a0410f8b5314de01a43ad8d7a80e700b405c809b0762036c08040699326114c1764041805a0ea41838b0e805b2644331807300d2021405b81d1005a0dcc3318041016626541d281d1053a01cc1e48d0f1b1a032a016c7dd00590216331804101660dcc4ca83a51762265c0f180690a721fc40428073016a0744081812308ba35ec066804106e62654331808b00e60a5c58b84f9079602cc1d2814b0212111c06481f313ce02344f54109932e263c38f82f70d0a3782066c02d061a343c065ccad0292263c38f8b57070902d61e2804101660dcc4ca83a5132e078c03485391896022c0398d8d07361c2430d80c30486263c58b8447195a205c6ad830d04e200b41a28e1718e902163318373132a01040398993061a02cc1d28d0f008201cc6a88d570cc20dcc4ca80b313260f24186845f001a05240e5808d108e02144b040b386e60422046c41b1ae5021607680eb0b2101ce0348353132a0c1c034807306a626543bb899708c626440428b9d03a2078c1d284ed0cb21674020808d07da0ff46bd80b306b21a1c381867f005a37846bc80c919e102ce034807306a61ddc4cb8539132a26442ce8085173a02341f68d7b07fa15a422e8041074a0fc40f18a3509960bdc5d0898f10aa111c087408d80d201cc3bb89971322))))) (q (q (q (ReplayFast.packedGroup 6 0x264a2ddc5f7144217ea1cac15d02ae137c18d8395170516e616282ba872b0a443b78b4c82d305a41ca45b586621a8c4c78aa515ee2bfa114cc1b045230722d9c67716fd16be26f87d48b532ff4607858a873302e41cc45a389be0c2c26184b3142a06422cec6b90d7609a2264c4ff165d05b64ca8a43099208ba0b5c16b02da047a0bfc16902ce047a02cc05500b20ada029c05300460ada01fc5f90bee144c01f824302fd16664c78039113a164e018802901f9164601e820a8a871eac2a143018cae23120e2c1c500720c04035436586ca00d41ad43e788420dcc12e4345997a33643c3897f1a020d1468a89871a522c0c69f89a116220f9c1dd458f90ee14c22c6cd111a560d2458189a1069a163452785a9063a2a546e18db315a22c4469f89b116b1162e3008c248a171304285427999be338413c82ee8a33196404e80890a322d0a203cae313b2193420388c28b0b27643b788c28b07087455b84f90cb21c0c34745818cb22ada2bfc65510cd15ee483842911d115de39a89908aeb066c14a4573931e1b2c3668a01007e06022b8c8730b1225022b7c5950a3115b65ea86a316590c1e1d78306888311041e5456595f62caa2aac657120e22e22a8c2250305153e2cd86110bf1151e6e0878a8467306c1198c1c8a8733a43e88aa88a73254c18840cd8bea03342f94533898a252427644918abe1242297c6f90a71004e009853286f71dac1bd4135826a14ba0b0c6bd0d7e04420a3c161028d04b60a8812c862b0fd418a441f90b6107a29fc8a704b914ee2b5868e8a7309a432886b30a6114ce0ea88528913263c2a684888a6318ec433452f82561f8c3ba8af48a4f29b415d452390fa241422844f389e6265a1cfc3c9073d04b609881290d6604b2290c2ff09ea268a271cd971a2634ac69f8d5309c514764358905139513e64c8801f002e132c38483591476325a271ca9109c6368c2398a8f0b6a13e46a745178a1e122a28ac71f096d144e2fb8a1f0bf1143e36286c304d111ce4cb8d971b3e36d41a5834d0b1a293c2d4831d08e62a52281c95505ed14064c886d509fb132c51d870887e30fc454844f99a76247c1858d0689eb337c1818ce086f70dec3ac875685ff338417f8cde896f2644265870906b228ec10844b18962283425b44f38c8223dc336403783f200dc0ff44f1952a0f9e27183e689db13740e78312862b0c541388852838307040e289a289d734fc6e18d531b662a4456844e781362b220fdc08903f513563638969128113262ca875f04d1131e02785b089731c742cf85f28923181416d8491187d12a636389671281128642589d91579126614f8294891b26543af89490bc9032e0c680d9019500160fc800503f912264c7864111ee15e2215c33b0bdd0fa63e98a5114be33bc6808ce908550f763e98a5114be0fa21ddc7d307b90d463e9835082331f4c08c433f8a420eec3c68c1082f305e419f434d8fa60d3213bc7d304ed0c863e98320805f05fc017818486ab1b0c36287350cae000c134818b06a9121e1ac8743042112161ac8735039e14aa0c7c4df031d11ce32f8dc288df149414182dc88d7163418e8a4c88c723d4475444f88be10f2224c84b0e950d7e04e85af06bd04b613481df0caa04b2222c033114110ae67f83e99a2e34a41f442ef85de0a4a211c4dd0975107e4b183be883733a451143e187c2264a209c4e7051e0d6c50883668823367c6d7440f813603ea203c76f05291016191832a819f1794067866e87fb195c4838355016e1a521f4c3491362266c6a9899d0a3a0fa21f8cd3f1aa50fb6483835487d326846c983dd07cf368c1f2cdb31b850f863bb89050f8d0f761a689230b1a0c7419185a906550f5637a8294826f15ac09b43cb88a610f2062c7d50fba196445c40bf818a02fc2fa419f875a18440cf43bf921620e21d8c4df035d0ea626f8190874f2524262818e872b059c12e4385844a27642a98182828f04e40a3813286fb015c39988fd131d0dee437887104d10de6123824f13450dce14688a686d3137c25781db83b6076412e435d86b2122a0eac3f707ea097206bc1d5027207e2001c0d7000622e208ccdbf02310d4e6cd8db084b3366c6d6424b93e2130425f824a82e309640b8414f89d6053a13bc5d704ed0d4649882768643175c190434d92620c821a5cdb91b910d266978d44868b341468c433f97e23012195ce1b09310c8e70d8e2084ef380413b43219bfe09da16acdfd05a90c766fd82d48233373c360410b80aa042c02c8119056a0ebc2fb410d89b6043218cc31f06d10a663be88e908e6264a12fc29d0f01089e14c825e844b231c4648227044904de09b8992862f104c20c820a862712dc50784b2858f0b1c3a442d185a22482188c31312e90c3615785c08613200c4ca41058cb20412183c80113290a8616082a0860b0b44246406b853e01aa17bc31712f50bb620f842313450bae38e859f0bed09de13b8e0885ab09dc70342bd88da115c4d1407785320c4403b42b1823e12ea13cccdf05ea338213bce05098a380a133c7af0f52230a03bc08100ed09962cc86da833f0ebc1d2819f0bed098e47b88e684bf1fac2ca858e84b7196404e86ed0415095e34881a9033a0a52125c9a304920864108424587f60fe412e423f929219ba117c9951002290440142278c4a189c4d24225919a) (q (ReplayFast.packedGroup 6 0x180c2cf8a17143608bc1028646846730dc240401d803a00841198aa5184a180c5fe8c0e8b5b0a1c1ad458d80720b9c15b45879a520d244d88b03162226842b9cad10adb36cc6e18a9508d5158e26884bf096915761b285248a170a4416d42418482142a2a9c03905ce0ae22a6c38b178914c64798a7d0b4a257c46043e593422b441f283ba8a5b223c2f244638136300a220c29106b510d6435890508c5083604d8b5304920832218c6550a6110a6435894909510f6e39d85491472132a184c3ad05650096219802501a70cec2e040d18c7219da01fc3b5109e16e40cc4025807e263c30f89910c621c7c38486cd01a6187c01f898f01a2213c21483b500ae264438f82bb056610cc30382e1058a066401287090cc20744251811f09f214b454d40d3932619dc28e899681a300fc4c788af0e1200fc4c780d10c3e034c56e890713221b3406e855281a7241c46f88db176e2642068c7090c3e10d421984310852264c227887d007e263c068831f0fd224a45158395132216242a680cd07b619ec4cb40d18aba00fc4c78993086610a430f89910c621b345bc80d1165e11042cd80cd0b76153406983090b1111064c788db088225b22aec61f10fa00fc4c789070aa7272c4cb430981aa0c222a8c5530c26060a068c587075a03441594111863604422a3c99109cf16745b643638d8a0d8a24dc95d1349112615789d88883263c34f85530ce904ae51b812a817b02f42fb4421877a0e8c1cb403f807e10cc2e0441b911e290a1f3c59f12ae14445fc438b9996264c65a87d108350e0614d86770b9a1174087877086f71ddc2eb43638b5a15ba196c2a703010a5e29a859b045d09f636186c50cee143c37c877083330ed41cb418596a6084a01fc03f063504d658189a0807f00fc4c841338cc2083a01fc997026600fc19d85370e12270c38f89d515d60d6439a809b09be10c4214843508661bec0e78177042219a40f5802e826710cc21883b08257055c0ae819881ef370c6d7854708d500fe4c8899707ce187c439833b085210d448386cb0d9a09f44ea812b0186187c36686c70d7a1b2c0e8833b132e10a401f838b09362de4304403f93aa02e413e8bb90c3e1b3436583e7132e252443981d1067610c421484350866241c09a8429132e0cec30f827d06f610c421a843313aa02e436686cb129221cc0e889070e76182c07b84cb0486097c40b81390266061432c8b750d1e158c2ff858915021d7c14b88db16f2212401f859b13b104d659a81350136097c40b81390266196409f83810fd224a45408bb1168222e41da829106c60cb422088ed0aba223c22489d88703026c4a48873120e137c5a684e70df60a4415f859707021b1c36686cb03a22de415b82bb163600e41da86690cc20d642104381967a23b415b82bb111e00e41d28381148504ae4c986770a3a0d3c5dd812b0ad22c842ae857305660adc1d2805b076a0e2c49986c71292074428a809b09be1bec2c186610526028455b4515975a2f8a24dc2bb00ae0b8433084a30936047c55b8139027e07fc292824309f111262cd84488883252446d817b03161a3c381873d05ee1542210c6bd12920744265868f0486062c10085890112101e3af866e826b1af45f9893f0d8e301c300894d185e0fac58f8207127602ec5e18bff178215b45df8239187612ac28481f5186e120458e8429132e0dec6658cd712fe299c5de898508ca10c421a843308821b34365865f1b56252443981d11b2e241c3f287cf12ca2eb41ca81350f122354617860116f232d46a38bb116361f4465e83b507560e8c68380df19a62d4c68a8a1b19d2262c3018bc5160623c468889a1121234ac3d18d3f121a2c4448b8ad1123e36cc69d8dc315f6367c6d78dc10f1609dc5e48405178e0b5408c8259135e1f0c5d3809b09be145209ac1350b1215745d689650fca252420385350b3610845d8455d8ab22c12210c3a5060d0dee36686cb059219dc1a78bbb16420ada14bc873167a1b3436580510aba158c2c48a7506f60a4436f829505b60abc2cd8525027600fa07bc73b132e252446681a901ee158c00385890ebe227a13ec61f0d8e1b3436583e7132e21cc0e88431085210d44838469132619dc28e834f052e030412689d704fa27944f389d10842163213ec24d13e619640a28421102e229c148827d117213a439143e7886210d406080c307ce2f822f1c75f136506664ec88c30bc61db43278294816b0c6c0d740b3816a17e405981990d21187e21984310c3902d605a819b0d21187618d83b08bb70f1420745bb83062e442dd85db0bed00fe01f83b50c0f16e41ce45b58c0e09a218ec31d178d16365ae866084ab09542da4345968a18741a244e38c3a163223dc61d09c511ce30e847287d32d1430e83e887bb18741ee43bb8c3a0eea198c33104aa11ea270c331168a09542704619866209543c1433f84aa0cc419f46159646268c1dc839c8c13241c4398b3a8bbb1c7417585dd0305181e0ef8655117117f612489a28bf725c44358bb48be30f241c941e183c2291a2f5cb99023d149e591852687ab1bcc1ea45dd9722176e1da82b28baf25c42aa45d383361a4a2e8c817072517061e281b088d71874190846a8acb18746cb891f1a822c44568856508e516fe47a887311c50f361e683a082f309545f681788b7b30543dd44c7898e) (ReplayFast.packedGroup 6 0x302213dc9930a4a0a4c13d82da8b4f169c1864643918e16941c4884d045d19066d589971b2e197c1f2463f8c0623622b9cdab0cbe26846cb85728c7b0c3c58d452d911a14b231ccb4f0af606da31bc65f09c518ce4b8877510fe1552316c823104222ea315c80d101e22ea314c76f0ec61e3a12dc25b0d1d18961e084128c472cb45df43db8b8e0f6a310c79d0f361672175c84d05d5182e3058c248c3f2cbc683455d851e157216ac2770f422f2416a8c7689c3138448b8dec8c2706d403540ad84d202b4347460b8dee301a218c033056d0e661e2839885f733a466f8ba7131e150c67487a319c224243ec82fb11461e7a1a2c6b30861095658f8ba7068a180c16082548c132e9c4c785430c121e8c0ac815d12121e243e588f08c132e9c4c7854319d21e8c66f8ce112122a644788af70f9516d63d18543996a150a05ec0bd0be511ce26884b288c7295c4cb41f9894e125c0fc4435920e21cc402437f8f32143a1bbcd311a660ddc1bf89a2816b136c05a4429902e1702120c4f70756090220bc1d509d9007600e84db082e0eee18d8b4c87731cd42878aea868b2c7c5d3898f0c061f2c50b878886532c4469d8ad115f611ca0e5c4c303950b36084801304b9075e0e981d704b9007600e877285430c6c515401d931e06dc00e803b120e23a45a78308843b130c68341c19a6234cc5fb837f06ee0702104c2e1054107963c9843480a70f142e8401d803a068402984df0636265c1d381cf036e00744c8890703ca0824029831b193d08261e2824d0b5e026c5a68af90cd61964166836105220a7c45f84a113b2166c1838bb083cb265c18d8429031e0ec426f81cf0636263c1e2824d013617045a680c30df60304000825d0272051410b821d03ca22dc5774135897e0dfc11780890b3e3102039c3a30756263c5918b3704762bba02cc60317f9014e4838053036e2012029c13509be073c4c781b709ee0c6c046801d120e23a45a7809b140e0ca4166807300a6016401c820886530e1c1dc89bb00fa2d4a166ca070df61982039ca0706c2086410f807316a504d609a84df036e0c6c4c88907059a23843cd879d0a1e2bac37585b505222d32166c5cb0d8a15bc37786ed169a30fa09ac4df039e06dc18d8134832b2d3c4eb413593260f0400e89c11846263c48388e9169e1634330824d01362a5c10b8195028a05045c9881718420972039cb2300e626ea00ec1b710160c6c26f801d1322241c1dd8135078a265c18d81cf09be06dc47488ef11e6197c65a8c2f174e0e4405d8bc3163e081c5968bbf180217fc11c8c3b0956246460388e10f3a133c3cd84e703ea30dc24081790f720fac4bc8b4f1a8e36ac68e8dcb073a118c1d583a515d6132c683834f0e3237e41668d9706520d121ddc31b003a264448381cf09be06dc26788e9169e32d46a38ba7072202ec5e18b1f040e2cb45df8c011b96264c1e08b2f185e17fc603823908c630ec26584ab0e3a24644cb8d0713261f446658cb5174e0e4405d81791786081c5968bbf18021ee461783eb12f2260c2db8cd719da2ef468a8d1d1a520d240fa8c3709020e2c5e289b11622147c0e78601177221046d5898f0cbe0eec4d0860b12121e8c486891717a2101657d872b1b66370c54a827717921014284cbc705aa1e845cf43458dfe0d12235c73b0a7500761e28997003a241c4c8831b039e137c0db88e10f3a23a45a7880b0bfe118c575834f003a241c4c8831b039e137c0db88e10f3a1e6c2ff880b11d22d3c231808d026a32d427b8d471b9637e4166446386b21cec231805300b22aba166cba7072202ec0bc8bc3163e081c5968bbf18021ee461783eb12f208e461d84ab1232332466b897f180e2bac2ce81f5186e120465e878719a62ef44c2846b178a33a467082ff09ea026c3d28b53150d04d61668aa2803b06dc405801c810707fc11d8526803b241c4c885ff163e372c0db88e9169e265c4c983c10636263c2c684f7011a351c32f81cf09be118c5d38391017605e45e18207165a2efc60087b9185e0fac11c8c3b0956142466589930fa2260c65a891919ae33b45de8985180e18045dc88411b5634744c78d970c26301c4c985a9003a180c390813517962f341da8083038618244dd4613986e12041c58bc51a2e11ac6948df9069226c45818b110c16268456889091b661e8c6e1890d152a245c13b8bd117922bec2668d9f09de36bc5e38dc10f420b52231c35908c5182e26f8207174e2ee4420898f15d61af4496839517e623c430188a305022a8a304c3750a4917fe39a8aeb0dce06dc1aa88e08bf31cd457586c30d8a077c1ec446b9b56265c6cb865f08d517de3d085bb85aa2f1a2dcc59b109608ba2a2c6770a8915b64788b9489d72bec65e8d3b18550fa6425880687bb00cc0c043bb89be365c1d48d07196a37e468e899319961f444c18cd70b6e33b41f48bbd19a60eec65e8017003612045528c370c0616a204cc09904b90eee6fc8d1d096a365c26183dd1a0e2f1468a838b1a5212041a48c37160600744d08bf709d60eea102cad11bf215b209ac993078234745fb8721130e04d4102446b9a3a345c2c3420597ee34742a08d071a2a34a469f8b1115a236cc6e18a9504ee11ac5e48df9099a25242778205178e30dc16a84810f420e2c6e08bc51b5e34446cf8d2515f9081660385a903ea))) (q (q (ReplayFast.packedGroup 6 0x23843cd8d470f9e372c5d68511150a22445f987891b2e219c30088f10e0a0bec4848545178a1e8c3d28d17121a33844c589171606344c0548d2b07e100fe04183c9067618e408283af02b600fa082c991196a2e9c1c880bb02f22f0c58f8207165a2efc60087b9185e0fac4bc8bb91082020c2e38b3504aa2ff42de8c3b095624643e8898106760f240558d070b6e007448386010bfe301c2d48c37090232f43c38bbd132e23846a387cf1b96341c1f38d1517e6262c47889090f46150c5e28d111a5634fc588851f01521e6c24640ab861e31e2054c5cd09dd029630585a88107265c4c8801d0106241c4c7863904de09040528a29075e19944dd8057006601f423b847f0906053c0b880ab189a13ec054831b073902ae4c988e10f361e7427381cf0cda17e4479831109be026c55b84b70cb2090c38c84270322130c0e5803d02de02ac082419192d6190a052ccb5174e0e4405d817917862c7c1038b2d177e30043dc8c2f07d625e44c880831326241c470879d0bf208e461d84ab1232332466b897f0f36139c60381f5186e120465e8787177a2614669801d0cda09bc0f0830f074a07ec27d80a5032107ee65a8ba7072202ec0bc8bc3163e081c5968bbf18021ee461783eb12f226440418993120e23843ce85f9047230ec25589191992335c4bf879b09ce301c0fa8c37090232f43c38bbd130a334c4c78639048218040e78bf3003a19b46fc826f1a8e2eb43e78dcb0cca26ec02b8b9100fa07ec5e28d1713163134188888f111a365c1c58b0314aa15cc1f88601039e301c6648993185e2ee45d38b1f040e21044c78d2b1a26137c48b890d0f46242447882550c062cd45e58bcd0ad615242a785830bc10786470879d0f36351c5d687cf1a0e078468a883313162f4c6288670814334ac050438b8a6a27642cd88068623264c3bb8a47118619644b98ab683f72c7c674860917a6153c59a40a19a7e2c4428f864081072e9c58f8207185e2ee44208991003a241c31c88e104de0c443ba80d5010623bc479859f0e3a17744ab84cb0e7a1cbc11283891186201c4ae8508810707ec1d78405131e18e42c689bb05c21984174807d0cca00cc5c887cf196a2e9c1c880bb02f22f0c58f8207165a2efc60087b9185e0fac4bc87d1120e23843cd8ccb130618cc11c8c3b0956246466b8ced177a261460381f5186e12041c58bc51a2e262c30081cf17e609bc6a38bad177221040468479090605c404182af0c52286c30188f112121e8c6338d131a5634fc588851f014237e44b2849f000616020fdc7d1120e23843cd8ccb196a2c7c1038b2d177e2e9c1c880bb1786300400e8633047230ec255891919ae33b45de8c0703ea30dc240838b178a345c0bc87b907d625e44c18985131e18e46a3848d03f613ec33143118c72133418883af080b0c6c3034311803a1f3c65a8ba7072202ec0bc8bc3163e081c5968bbf18021ee461783eb12f21f4448389911a8e18e413783110bfe08e461d84ab1232260460381f5186e120465e8787177a261426686631a0e34544c58bf30c02073c5dc88410a2a286c2028603178a23c448485b4880b197c6d587cf0cba34fc6a38b110a3e26843008bb9163e081c4208a1b0c0623c448487a311c2372c338879d18ce187c69d8404891b1f3c4c5860117e618cc603865f1b56372c6838d111a5634fc588851f1342123450d860311e224243d18c67123e34ec57d848e891b341c5d6865f1b56372c29a848d1bf219ce6cb84e28a13213453e44cd996a2e9c1c880bb02f22f0c58f8207165a2efc60087b9185e0fac4bc87d1120e263c4c8801d1a8e18e413783110bfe08e461d84ab1232260460381f5186e120465e8787177a261430081cf17e623845d68bb910821f3c6e5808d099a0ebc33289bb172200cc03e82e9059211e41c58483178a05c468b898b01060abc3148a1b0c0623c448487a318ce344c6958d3f1622147c277818b014237e429b849f0b0513be3368df90ae513360468cb5174e0e4405d817917862c7c1038b2d177e30043dc8c2f07d625e43e88907131e264400e8d470c7209bc18885ff047230ec25589191302301c0fa8c37090232f43c38bbd130a18040e78bf311c2197c5dc88411b561f3c6e585151436180c47889090f46150c5e28d17131607ec68386711a221e746958c671a7e247c5888d3b0a3e2bec4d0848f8e5636cc6e18a9504ee2f2426684ef0a1102866e585728107263c2ff82e304822d4c0e788f30a4a04ec0418ab70cb204fc0508a4702de2bbc12184cb03061cf411240838482073c269848f010507ee31c8241039e16341d284c30cca26ec5c8807d05c60b845a9865b048627740fd85f28ce319b46fc87cf1b96341c6888d2b1a7e2c4428f85728a2b2c7c1038b2d177e07d461b848104de241c470801d175a197c6d58dcb0a6a19c41d28d070a2a078468a89490f3a37e46cb838b0ce519c600e8671131d19ce5e284e283c308bc296859503c10c4647788f311c21c7427385dd16da255c265817b0e7a1cbc25c82250712213453e895d0da60c42338c66513762e4417485350c520abc2cd80cd0a4a08bc12186d08c5314d44ec8629052919b62c4853682070c3c0814667932e23d43b2866c8ccb18e41594663861e0e94303461f9a26187c48f465d9a56187c688465b8da2130c599464789be) (ReplayFast.packedGroup 6 0x25bc1df4013909e1d9447a880511ca220c3cc8c5b0b2a004a02bc4c309d9004e2768533098619ba003c05f132200ec003898f071a26ec38e833b120e1c2426581d10d7a1ae435d86b106b2004c33b84628027137450784f7011a264c00982e10182030c032881703aa0524189820b010a023c536822307bd001e4c789070076118c02f838d137602541648cc90f361e7400381cf09ba301c6a38a0f09ee30bc4c8801d1b96023406080c3137e075402b807d13c605d417e8ab680af02b459f858918c20d6402b40ad932e030c06081d50a6602e426e84ed0986341c4178cb50c022e9c1c88c3d17e62ffc6098c2718ba24645e787b90342335c4bf85b71b2e2c7c10388d7039e0cec3e78bb910822f5c0fa8233197a1e1c6698c8913162c0c0568b3515621cec42e856b01e21b7c12d860e815b2c7c1038ba710822fcc65a825511e22e544868c8101ce053a04ac007039e00ec26e898f00be0e344dd807d141e13dc046899300260b9c6268065902e052455b4007941e241c01d84631322017c00e8213000e19dc14d881707ea0dca003c98f1322017c19d8501003a084c483803b08c60e344dd8a0f09ee265c046899308e2004c0e7857718fe1b8c3478695031602dc37c81990ebe205c17082e70cb60fdc032853301121ffc419853513b2001c44f40658272035c10084bf0455017e4c8801d0076263c09a805f0b3e241c4cb895700ca073c38e84dd08c61e743cd859d198a18ec04a858e80cb265c4ab81cf0b3e1c7426e8a0f09ee241c046899313fe11c422b81fb0176118c4df806501562d4c117866f156e20d406a8659080208241ef8215011e13e422184850b9602b204ac1130b01017e09a898f003a00ec4c88241039e265c26e8a0f09ee241c04684630f3a01940ba805f120e263c01d899108c6007409a824104f633244cb8a0f0f9e372c5dc818515621cec2b585c70a921a3c0d180950cee02ec055839b0b2a0eb405980f2830b2e9c1c88bc1131e073c6cb8df9196a30bc3008c07187a2fcc5ff8c13184e317448c8bcf129a068466b897f1a8e13745078b35137e0cdc4208bd703ea08cc65e878719a6323404a80ab0736341c1d68c89163e09544c588f116062e544868c811a2234ac073856480af26ec159805700fa00cc6268ab70a5610540a480970a7d05d64f181ab08b20612032c3a3073601944dd40f38a6a08ba073c91718ca138204ac1cf09ba283c27b808d070e0ef44dd807d16a62adc20a840b0292229c27684bf0496268c4e480e701e6025411d826104ba00cc4508175056509ee0e784dd141e13dc483808d08e2115c0fd82d307360e8c2318b530f6e2adc32c868f0e76115c5a98471039e137455b86590d1e3562120c135039e263c01d84dd141e13dc046899308ae07ec1cd83a3043b2d4c20c8ab681bf05640a980de842b264c22b81cf09ba26fc55b83df0816023c12584ec826b264409a81fd8d6231fa09ac991003a084c4838997026a118c3ce827d0cee1be462d88f311de2bac39686e90e72219c1c488971132290c1d280a8826b263c00e803b1322265c50784f7120e02344c989ff08e2115c39a81cf15d61b0c36281350b8e140426587190e4a07ec05580bb07360e8c5a986e70dc6217c4db86f9053223bc1c4822f02da022426281fc826b264c4c783c9015602ec1cd83a309b62d4c371809b0d1e0d9c02881350bfa1092109c5cb06c507ee16283871375053e6fc8d1308f634ac0a784b283c31944347405d9a2201720d8c3c1036106b61e4811f0725069e192885283430fac4bc419b97920c8a0ccc3b91321064e19d85f083230f6c4c84013801e004a0bcc871068905be226824082b72d3c2bd414f843a159208ac5690e6a0fb201dc1b7120e201401d40ff8afa0f8207dc22510d2169201dc1b7007502a618d840880f7030403d40a190a2140a039cdf90141019e26f821080bb34fc6928328807f335c676403b931e00fc01d83ad0cc900fe48388e1003a01744c9837b007e073c0d385ae80bf0d3c29b405d807e007402e81a706f6073c2d7405d932e00fc22d8475034e064c0d581ad0342264400e898f00ba0cec2e3844507922aac07f80fb02b6263c1d583a3020a0b6c14885d7039e02545a9821309a62c8c0398115027604e40b7405d807e11d40d38193035606844c7805d007e116c23a81a7032606ac0d681a1003a0eac1d18105029e073c5a989d080bb26ec17382e100be02a401f8991003a241c32b8a470c661cd44b8898f13760b1415f8193035606b40d0863904de073c332850100662bbc35b81390a4a047c1578bb1073627641dc84cb03161c6440b8699114e066c24a849d00ba019c03680fd06be217c30788570a61017e0e78661042a084c2698639131e0904536823b04c21adc02f852482e31cd4358871282b7056c1cb416f84f609720a7c5d70792142a082c2a5065902a64c880a906760f2405583e701770ebc0ad81988153241c00e89910e3a00fc31c826f0bba23cc265873d0d0e0894523408386360e6201fc98f0c7200fc01d8308807f06dc6178991010600fc66489930b9a0074483826f0bf2301c4cb8cb5174e0e4405d817917862c7c1038b2d177e30043dc83eb12f22ee442085c7166a09545fe85bd187612ac48c8cd712fe16a461b8481197a1e1c5de898519a6172c1ec8653148e)) (q (ReplayFast.packedGroup 6 0x71459141db99ae299a0e4c1c906e903e602880f904be1a3a036c4df0136264c0e788dd00da014402283b880db137c04d8993039e27f4072852505f20b8c17289db00da084432c8189132e09240ed43b98cc2375a0edc1db148d0ece22d83828743137434e4399875a02e4054439784a20e820fbc1f7174e22ba072c993078203920fbc1f70636081c58f8d64871721cc3be423f847e265a1c3c793121e118c0e7838111062f744cb41e193260f040f0401f802e007c59941e38126018c108410d8b4a078a007c015001e0fd4086406187ee0182084c25d021216b214cc3cf01360a1c14c438389ee13ec4d142a9825204c40a886cb05510e0627f8110866f264c00f8021066d0dee4fd8a9f0072196a1b9c53b06cb03c412f4363863632ea10ac4fb0429076e4d188cf025d01c627f81db0221018e031807106c10d7e435890711810d6e487853a868b09140ba433f8782237219bc3c103dd0c064838300834f27640d3432d86863022195cad91515028639280a0864711941914329932614942388d1b05e50c162cd8304864713641d0431188ea0e82178c9951a120bc213cc993199609e44c1403f9326332c13c803e861325ac3a0890310bd0c1630888330b4d0bd61f782f4828b05142d742fd861615041b342fb8e6a145a17bc99710d613ca17ac447089d0bce237829283f700ac0fd898e85e3344415042ef851e0f3c1b340cd830603342ba42e9839e191a170c3ef09fe02d210ec151026204f45a1899682b3134410e4153932a054c0ac85350fca1ffa0f0c1e113250b560948acc85a717e44c840958c32025200ec7b5003900d600f803483fb07f44c840df82ba037a152c2a513210b2627e899084271f9c10941f783ee188a162c4ff01cd0afe00d80171ac10ace4df8d57192e0f7a11fc27504e208fc4ca42ad91f6251c156407f80fe1642157c1d109d224b425742ad8e520bda136c26d16b90aa6325863514250a9e39e841e81ef265c6cb8d9f01ed055e0ae8157120e161207bcdab0cbe03da152c4cb1472122a130c26111c903f61e780fc854334ac1a48b0313420d34647831d152a370c6d98ad116220dc469f4299802a003c08484df06b509fe47a88e284b309b413f411984b2046204ac095046500d600b80350cd10a0e09d821b03fe090c25b427d932626fc149852505060b6213dc0a30421099e26f8aa284c3296c471425f8cb2195c10540b7922a02da052c28f06c90256103893b178231645fe833f014a025212dc8f711c509561798304828305043ea422b97e6301c300856c812b081c49d8bc118b22104301809517e61e7c3008900842f05a4223843c8413137425941e193e634dc0f041c3876a2ec20d2c2f505dd034608f81ac805713fc01580d1034a137c62281c2834b067c0a4c71f09f903464cb8149110609540cf871f0aa20f0418d80d1041223dc0d2414984aa067c4cb81cf029223dc38f855107820c6c068886b0349067e19d816b89fe06c2015c4ff0055048e0e78a06805700ac026c3f900930fec214402b932e00ac091871f009a35a4027831b04be01242348d2712e205ac05a886b0aa901262d78049189d05ae3638536805700ac10b4123932e095438f84690b8e15440e783c106360344091888307de23dc4cb875112da069426284b509d208aa091c25507820c6c068871f0b8e15444cb88f712da0ec2068c5c70e3e067c1ce4049828a205a015c71f08d20cec2e58193079205ac1938325072e23dc02483fb048a048c01585570a3a03442bc40498b9a172c21e86f9055a01241c0825c842f11a419d804f0792064c2d8839702d60c9c15282a7042e10f20a5c6610295095627f82a0849f073c269821f0421090633082f116a508561278214842f00ac12241a5932e276443283b30349011e1498525008e0b7a026c31b0099052e0a08216828f09340a5406183a6051a026c4ff009a0fec03081ac84770e14112859b0a250136027846917620f2415482a307260b7c21e80c30182013467b422b93b20d5c314826705d20b72111c0c70cc1087626b89a2842b135c1e6420989be0e9a0a5c4dd0296082a100cae5046507ee223838283ef235c3518c5883c31c8c67e41c3809e137c627809b19f106b61e485d0815b265c6cb865f015906ae25f8472834f230c51b88be822721ac0894037806e0a4a02ecd97191234a44c68b0300b906865bc876883130c6c0c4419b9bf2190209bc99310ba04da009c025002506261e2814e830b2d2c0fb8b4882eb130c1858176829f137c5624149898a2524258413589be0764621412b83360caa05bc657016d048e40b8b990359044e0958a8481e70c2c0c440e7861e327a06bc11f024500ee1878188803b19dc3db81e0802700ec009801d01ae264407380d710e6241c4c8803b1326263c59f845708da00744a484d509ba05bc0e780f30226102c55b4113932600ec00e80d71322252443984d508da115c483898f167e05bc07981cf09ba2adc0a480070076264c0e7801d01ae2524439899109aa13744c781a702de11b422b881708420872009c435120e004a073c94901ce241c52b879d12ca15c2079c21f0432149a073c79b0bc5035e01d840d007602d4003c433000d02de4b88777117502b66458586812b2fcc5fd88d90b1502365e581c3179902166e082d4800f265c352800680bf) (ReplayFast.packedGroup 6 0x3243cd8b2483570fec14e84a5085100fe223803e814b136c05240dd81ba277a0d2cc391909068e27f8dd2833f000c5b541958c7e10720c6c33f1325057e4a480c90951056e4ca89570ffd05460ec83a0828f388c11c40ad89ba073c056414587a60e5a0a1ccb5194238cc53d8cd30c1a08a465e8059040104ce1988916824b2c746ef412185e6264a024c4370091046626f836281ff04a410e40f985f6264207ac15105a900ee0b3803a81df11d410a4009824a002409080f5041903a643d82a8813f00ac04f40db838206ec0de8376819f2ddc2c9817c8193032427f80cf0fca0f14499831915b6030406181cf01d2137c04d832a8193264406d80cf0fca03241e2892b125e24cc3f5831f09be0f6414d80ef07760a341428429102e129c5758adb1566078c0a183c7052503be2ec809b0881036e0e787e5063e036c074c0cf125624bc3f2831f120e026c26f8b4d04be30fa06dcb6f1325033e49983591322000c24540c9932224cc28240a9912228fa038c25307ae0c42001cd910005009e201815e8007000c27f80d28007000c4c9890510fa137c0138ae911d206343cd858906c6172c22e82d50ca6231444889968007171c054833b00e20f3c04d84df004e172c2e6853d06362ecc0c983b509fe129c57489071a0622f44ca80031292265a001c99512821c142c480d50bca20d4209836703ce000c14085350cb20a7c09940a986760f3c04d84df004e067c43e890715d2073c68180a906360eec1da86fb16de0a4445c85d90cb2193422e80cb041e2acc06a8aeb124e0e5433080cf093101c60278c4e804f009c4b384e9145e24b404d831b099e129c2b3835904f62aca013c9650b8e259c274809b078a0c6c37d8a2f125a0cec26784a70ace0d6401381e30525005608c85ba8023220c43e8110801b00540068011048a01c2056c4c300fb13fc1f784ba80db09d4145405d918e0b4201fc4ff087900ee1fd8bd8806b14d4521401f87322c7c10389910e3a301c0fb81f5127630f4600823917ce2f3c3dc89771a8e036c01a801f1a0e376c2db89951996137c0e78df900fa335c01d89bf185e08cc4cb8d9714ce21ac64481c5044100ee1cc8b1f040e264438e8c0703ee07d449d8c3d180208e45f38bcf0f7225dc6a380db006a007c683899500ba00ec6658c2f046600fa02ec1cf038900ee6ed85b7007636ac6e58d1d1bf23224036805d132e21ac074405d80ba34c46998be9109605542e7867280fb2c74036cc2f046500fe58e81da8077264c18d8b6e803f264c68e84df039e37e4121830b09861b4400f85a303962dbc13c88831b5630bc6e586d104662c74074803f191a02b201ac31b073226446a380db1996264c26f809b163e081c49d8c3d179e07dc60087b90472301c38e81f517ce25dc0e78a2f0e3e37e412181c51b9600d427d84f7185e08cc58e8ddf19ae299c646803b09ee13ec0e781c50636220c24a807d019203a407f8c8b092a220c27b84fb039e07146e58993079e137c04d8df900da0c6c4c983cf09be026c0e7824d13e6051457c8a07009e041c1278d0f043201a41d982d680db1cec4058907050601b407c8c23081a056c6d581950cb6051a064c9951a1232240e786d1110607146e58993079e137c04d8df901d2344407f8d97054236ac147840d07e60bf201dc1cb062606ac4ca8d07098a1f3c64489971b2e262c58181b70346213c3338765044218943a585e50a9217143f180c8806b0c6c4c983cf09be026c0e787250e3200ec08889951106265c10f83931762003c00080f101de0ed41b38211041600d416d8309106a086c32c8907034a291c31680fa8443372c6d580e90c6d068e6cb8997174e37e42a68d111a561594633822b0e76068c4c983cf09be026c0e787dd17722104301808d120e29b407c855e834736ac31b41959746051e683867281ff197c4cb407d9106372c4c983cf09be026c6fc83f5000236ac4cb8d9706ce197c0748c8b05e2264c1e784df0136073c6fc84e31a0e1b4417e836b066a0fcc0228c4105b601f412040e99016153206dc1cf038a2644517819509be026c0e780ff132a03a407f899513221c6439281950136073c0a385af0cb206dc4828309084e291c40e895d101e1df406d89a5109a14b44cb40e981d21cec2b5890f05820d6c5588dd70dbe08846de8549060a16ac41381a304ae16ca07fc9910e321c9438e8195078a217426f809b039e090c07981cb09f613dc44182cb05c6051c2d78a070cb208844828309084e0c14523895d039e1b4426f82f90492196c17e8a0305021e4c07f42e3839e137c0e5888301e613dc27d809b01d21cec1c3856b121e1df46eb8b4f05c50b2e4c881cf09be072c441819501e613dc27d831b05ca0f1442e84df0136073c1268145028e16bc5038659120a0c242138a4712ba203c41483730e3a08840e782430636137c3928719169e036c30b89a505962d4c18183b50bd20c34124832c860721a418187cd074a0dea1b9c8eb0f260e9417c8c7b13762eba172c0e9074a0d0a171c3a51b4d092614f8aec832b264438f81cf038a065210fc4df013610a41c980f100fd071627f8197870201320cac31b09be026c1e286fb039e06dc07485af194a065c0ca877c81d3241426f81cf06360f1404d873b0ad60dcc1ad8dd701f20e4c1cd825f0432087c33084fb01d2)))) (q (q (ReplayFast.packedGroup 6 0x74449684df0329005e4c8873b06b2264c4cb808510e625240de84e9002e038c4c88993132e243c042801707c61a0c4a48873037a13a439d835909fe01f4069861a80fb0fbc0e78cad078a0c6c04d80d300fa019c4e181eb019e19a412c842881c704644a48873037a0e2c47788f30e5e05344268d6f0192243c52b879d0f3613a460f88290cb2038c4e1856f07b2284c07480ff11322f8c4038e55011207e208cc1cf07760f1418d809b051a376201acaeb03a21b3436583d90dca19dc4c781e913262bac36688730d960f64487867711da04644398949121e1f946538b07058a223c01a411989be264c57586cd10e61b2c487867711da25243228b250b1211744968189023215a41a384cb18e6079c46185ed0bce0a5444783e8832b0d6404d811904be22e2071c33b08ba340c0748be2802f02144cb8949132221cc0de84e90e5e1cf44c9890f0a6e25641e2831b0136307c1b08cbb0cb2165c4ec859b1096038c4c88993121e021429b831b07c61a0c39d809b078a252443981bd09d20d640f684ff039e019c0018c0313860f1c00b8599018604e40f584390561038e1c58a5714fa223c448879d109a219c5408806812715ac7328e6114f62da433081a90126121a06ec2f9137502164cb81d91322264c0fa81e5121e26541d28d0b01c6130c1878a311ac20dc458f8e1517e638946968a191bee32d4648886b0cbe36ac6a38dcb1a1233245fd8bb9185e317473b85b703ee068c6438ba70f3a2ecc6ee82d318d206546038e691cda344464e8d97162206ac0428d1d123e0374606873b1d022d8a0fbc30f07510406736810083eb265407181db8116030c68141d981c6006e00d899481c707644c989971322321c3cd879d0b122eec4ca890f163e38545f98e251a5a28646fb8cb51922351c6e68ba7131e1a0c6e58d0919922fec6178d9501c62bac62e8c07166a39dc5bd8601181e10fc63585b716ca344438b891f1c7e2c441b88d0301861eb46d5865f1b2e02120e4cb63039107664ca82c483a7368473941c998a631a460641c78cbe39c20e0ce711b3e064c73981c082572e6c6e5812a810b2e6c6e18a9513162bf45818d9f134e36bc042419b996632f44098cd3160631444d08e6f0335017e39c805e838705f464741ab9c7634945818e3f13422c441024101930e282c58181008257064c6e181ab0255066e0c98b11033604aa0e0cdc3191e06ae54a817c833713c40be41939bf20d320c3cdf9064105f66fc831c80b721d402d413183be06aa024c3f9009103d609880f4826704cc4c9414589ca051201dc1d30075025e42d873d012d05ce27d839c81bb2cd43008e46815702ac0ce80dc8117022c261841680e313ec26c807082cf0eac27b839c80c7024c0318a0682bb21ac23e4077818201da099c281066d048e0ae81731c1d04065888df907c9017647f88ef00b903e623083ef007d03de48285fa81bb1c5439686f1058d00fe0b2803e805f09340174055980e0152055c3d50155035e02880d70676171c12685da81af1a2438e84ca8017002c24d40b98f2616fa055c265052902761e480aa812b0c5468740598326016202dc9710b4a1dd448388c280b3070c2f94057920a0f4202ac059135900c602c863e805f0f1409a8817081d00a604d84df0245008e4c9828f079e0eda00dc1cf0b45005e00b8039131d005e00b8057121e006c00b890f00ae10ec231401b805e10bc5a788e4802f264402d805500ae02540188029004602e44c7802f002e006c02a88b7121e015c01881c70052008c04e85690d2205f205cc33b091605f204ec6cd0b12037414e8167102d016e02b890f00b6187204ac98f169e111c48788e480b7220c02d802f085a2d3c471405b910610e44704057931e0154011879300ae0e343f68997085e070202bc02300aa005c4c7801b116e243c3c9879d0f36351c02b8cb517722e9c3fe8b35057e30bc05c8b1f012a32f419d854719361eac1c88e131c46328c02c85bd18ba38ac00c8b6918a238c470f87b9192238a46c2860101f2301c5f981331a2634ac1a4803100b6071c01480f7053619dc06b8dcb03920cec4c889fb132a341c48f8beb1a821ab428f819b0b12089c04e8aea81ef36ac3c98cb517722e9c3fe8b35057e30bc05c8b1f012a32f43cd879d0676151c64d87ab0722384c7118ca300b216f462e8e2b0032005c5b48c511c62387c3dc8c911c52361430080f9180e2fcc0998d131a560d240618d47121e263c40b8ccd132a341c48f8beb1a821ab457d851f0e5636cc1a581010ca619dc2ca80f70d062a0415a82b7076a08fa07bcdf901ed0406080817d86b22aba04ec09d06b2033a06bc98f088e059c0174057996a005c4c7801b116e2ee45d387fd166a0afc61780b9163e025465e833b0a8e326c3d583911c26388c65180590b7a3174715801916d231447188e1f0f7232447148d850c02264407c8c0717e604cc6898d2b0692030c06080570d06162457583590136033a02bcdf9039e07546cb80571606265468385651b9613fc65680d680ab263c0be4023931e008c02a817d830e05f44f481c9932e07065a7886b0ef9015601480310b91008e01180550b91057e436815e837b03244a041bb833e2642046cbcb179a02340e48d60835715fc1344097920625ac41c4077812e01da0bac1ab132613fc0ba8995132e) (q (ReplayFast.packedGroup 6 0x15450b8bb9163e37746968c07083a015408e810683532c44692851f15fa07144cb419d9c8206a40ce41c19cf207020eccb0303b1076e50581d9962204aa0e6c86b07b104ae4cb8d970cbe04aa007cc2d1b32332c0078cb4834b10446e089a90e7e07320c3ce5b185214a458c818681730be41d2838b01722d3c50181f2833b06746e081a5191d07360d2819d191d07260e48994837b37040de4013878203941ce855f0546004a095c9a10255072e2dc899483931d8c4228a42830f2c0c5888186838b31b44d48193191e05f432f8e408387349471f8b110cbe061e5cd8e71030e39040e141c19c8205f20decdc50f15061e6e181868357370c13b41a99b3e0d4a0d2cdcb0bed064e6e58192833b372c1a840818102265207fc73501fd04c62878130829305244c8419b879218f203bc16300ee09720cbc16905e906561188d87027607fa097c99512ae101a090c3ef03f5005e00b8994807b321c3cd803c803b265c56d86c509fe0074643411d8c1a1f1208dc72f0e32132a079c873132a25243f289df054e2b0c3be87b30f4e1e7447988ef0b1215c4575895b0e5e35bc53e884d10d208bc0b685d50bbe18ba063cd57079213745a58b4915ee047408d83df02420bb422b8013057a2d4c063812e810302040e680f282bb263c3938488803b1e6c3ce87350a5e0074004405f90b6017a0a6c64f12e205164668905058500564cb8d970cbe00520a1c3c1050e392209bc29103b9048e14882d8823311940a24107847a303a034c17908b9018e1e084df00c60a640278141188a00a40838d0f00d20b5c22d8b52822b264413f8adb04060dfa079cc410682088c19e40e991f21df2071cb7904c1033e1488357018902de0748990810b252c0428ca0816b045c5a94093862e0482042cbf31cca3984091823711460692004c0091321005e14b8294801f1e4c6434009932e264c0048017001e02dc04284ff002102160078009132e02144c98ac3007b321c3ce8198802302d41fb83f50851003e0088017007a13fc0e7800e807b265c4c9803d002e00440ed8d07002e00444c98009010a365c6a38cc917e62c7c6968bfb1c2a389450c8e35180e303c3008c2f16ca32cc6fb89771cee2c043e78e6d13162c0c4cb8c870f2632d44878dcb09ba073c32f815d137e2e9c0498d11193a2c447388193191e05f454a8dc31ca2367c57e891f087e01ce00f8b34807b05744c7401f8b8e007a007c31b0222003c1fb805280232c7c70a8bf31c4a34b450c8df717f638d44bb8e77180e303c00b8601010a00243e789971992264c6d5865f002213fc0ae8dcb03ca351c4c78ba7196a283c5bd8c2f16ca01cc5808717131600f41d28d97160626840c98c8f02fa2a546e18b9b162232746898bb3087e2cd400fc73b003e132a01ec65f1b561f3c6838d11193a00f2039ccc917e62c7c6968bfb180e303c3008b651cd22ee46ee8d5f1cfe04dc59a4011802e073c0cb8b1f1c2a2fcc7128d2d143237dc5fd8e3512ee39dc00b81cf09be03cc68385b7132624546038c0f0c02021400487cf132e33245dc8dcb03ca00445838cb51a8e2dec04d8c2f16ca033c7368ddd13162e940398d11012631ac10d80e3166904061fc842881c7392c2b58dd6819f2fcc5fd8c07181e1804664899316ca357c0a18d11131601ca004c017039e07144cb8017010a264c58f890f063600240e78a57185e1e4c3cd879d0332137c07180cf06b21cec4e940cf819e341c1d281cb1766220c26581a30efa090c4c786d103120ccc1be8540819f264c4878a570f2632d46648e1517e638946968a1918ba2dec5fd8c07181e18045b28c331cee2c044098d471b2e2c0c68e80ce81c7264c4878a570f2632d46648e1517e638946968a1918ba2dec6198e7717f6301c607860116ca2c044098cbd1a8e372c5dc8dab0cbe05745d38ddd1abe39bc01ecb110a3e26840c98c8f02fa2a546e180359b2e2e6a004c0170636002405a83f707ea014a004cb1f1c2a2fcc7128d2d143237dc4cb8993002e243c18d886b0ef232d464880d31a8e372c0428bfb177236ac32f8035132603a45f98cc9002e372c4cb8993063621ac3bc8cb51b56197c6038b1f1a5a2fec70a8e25143238d40e78d971bee324473b83a91a0e16dc2b18c0f0762137c0b78d470776026c0008c2f00a6107401e807f033600241288520806b263c5d286790d461c7c1318a631bba18fc40a879b01c6192473b81010e6a0f14287803482030c6c68e8bf3180e18041d48c391a0e32146cb81008127332465a8bf31a5a2fec607860116ca32f4669899318a231ac0498b34819f2fcc6968bfb180e303c3008b651c2a389450c8c5d1cda264c4878a570f2632d46a38dcb19922ee432f815d131e2e9c6ee8d5f045a033c58881c0820316dc08040ff89be0d641dd809b0b82000403f881681d3045416940e38c0233aa067cbf31a22349457e8d3d1a6234cc50e891b1096072203ec2f9057100d62158392802f365443e89931322005c2ad8085132e0d3c57589931322265c00b8085129206f42748561053e243c18d809b078a307c32c8693033a20941ac8949037a13a460181ce802f36544c88993121e02144cb8949177621cc01a89911326265c5dd808510e6252448783590e76005c0e886cd0d961c141ec867707c6111c47688ef11e607c44398993121e) (ReplayFast.packedGroup 6 0x2524079882f008226440078013132a0324001811b001600244cb80f3093e252429b896510d609bc47788f3169e2ba427d8907034605bc0e783090712290c13a875f111e16340038589031626dc63e865904fa2adc51a82310245010659a8e7f18ce341c00580090fa218045f98c07163e34b43ef8c2f16ca332c5118c29123e2bf41e48e151c4a08e46758e270f2225dc714899710d621e46ea8c9d1622267c24f8497132a2524064890703462e9c27d8a0f02de073c5dc8d97020e39e408e8dab137e026c06384130a36290c4518275000e0632009c0411b2e351c4ca800f0f9e341c0058601163e38545f98e250472301c69687df19d61e444bb8cb51c52264400487d1120e2ee44cb886b0a6e384457486cb0d9a2e9c33b8ddd19962dec0428dd5160630bc5b28a23185232745888d07001600243e88cb51322265c4ca800f0a6e1b2c4358ae90d9a19dc665860117e6301c58f8d2d0fbe2d945118c291772241c7088ba71bba03244a4882f1b2e351c3e781cf09be0f0418d807f03620ed406f8c9518d2319c48f8afd1cf204746d5801300a2026c4df8d5701da31f40494041985e365c6a3800b00121f4465a8601163e38545f98e250472301c69687df19d62d94713879112ee38a44ca800f0f9e2644683899710d621e46ea8b03120e137c18d81b1074e026c0088dab160e04ac5888c9d1852288c6cc8ccb172a012c59a850d04d6170c3c4400f920e265c435800f005f374c4c7400f932e21ac5748d1d001600243e88cb50c022c7c70a8bf31c4a08e46038d2d0fbe33ac6178b651c4e1e444bb8e291a0e265c435887919c6351c6cb8b03063605bc26f8907177200bc27d81a3174e37740208bb9163e002c4cb886b120e26443008e1517e6389411c8c071a5a1f7c675879112ee32d47148d1d00121f446178b651c4e341c43c8ce31a8e365c581802f03462e9c6ee826f11de23cc27d831b078205bc26f8995000603244a4811b013606245b786fb011a36ac634800f1852349470c8b11173604744e78afd0f3a1e6c42185a10ae101061dd818916de0a040468dab18d2070c0078c28805f002c4cb80090636351c26f899500fe06c41d383b50082365c0058601163e38545f98e250472301c69687df19d6341c4cb886b185e2d9443c831b00120f0426f8d1d039e26543e88907177238440648ba7005e3774634800f1852349470c8b1101362a8c0c48b6f0182030c08486fb0522072c0e48dab1ba20a545cd829f023a198457e8ab7027e2fa2020c9910016002418d83b101fe06c40698601163e38545f98e250472301c69687df19d6341c4cb886b185e2d9443c816f1a8e137c68e8e430996090c14c83bb16de205c0008dab02720104128807901b62bba017c2bf0c1a1c840e481cb1929002e4c8800b005e01542e685cb0676077c04e8993008a263c0968056808b00bc005899100aa0cec04e8993016e24142e685cb03be000c022899702f201a433b88eb01ae264c0bc867702c61ddc48287c11156215404588f3029a017c48286b10e3a03dc089805b1122089444680aa80ab00bc4c8871d059100be005802f061e0e945d9402f932e21ac017898f02ba096c30d854701aa1b6417b405385ce00e4309402f80aa014c4c8871d132e002c3848d690d721aec02c8065009e0e9404d84df028200bc0a182710aa501964c8871d033e007a02cc8f501c501564c8871d132e21ac4c989050e1218844704053932e2644005805303222cd404e833b054a1cf438e8a930d761ae408d8b57039e06ec3e88c2f163e3854696814718ba324c4838d4710d6068472183d9196a2e9c6658ddb00aa2dec51180651b2e36ac4c880af11e621ac32f8907008a061c68480590136137c12f8a4680cb027406180c1033613dc27d83c9061e0e9418a84dd03aa343c032820902a212f404780eb1a1a157a029c9911326014c2e685cb03be0f64288899680a7264c48380530f3a118a02cc22505d61692005c9910e3a01642e684cb0e12046c4c889950e7a241c2e680450e3a265c0578a5711de23cc0bd83890972060c426822514fa002c369853880b326444cb8511132a265c02c83c9008a043c4c8886b008a2ba413788ef11e6021c19d80bb0195021e4ca859f0e3a151c265875f1ade056a03fc31b1b0101e66cb8d23033901d61d78bb080b3264c02c8127025207344cb4059932601144c8899500b2265c561851108b901664c9805393221c7438485470d721aec43f83d8808b01140db8ae88003026c000807f00a5012e23581cf06c9011618d89910e3a03d41e08167032201141d280e71a062ecc27d8a9302e2038426581cf0d721aec1ac8b790532053c04d84df1ca60dbc1b684b7041601fc09f8d0d096630d41978b77057101164c880f503220c6c1e08167132a0164022833b0176032c4cb4045863607f4133828109be026c1e0814f09f6167c38e87090996073c5ab84b70d721aec55981e3010e34345bc867701460a4c02280fd0c0a042c03a804b00f20e0a02cc9950b3e0c6c38e8d81099e170402c83b501c2030c0bd829906d203fc4cb85ef0b3a036409740cb932a167c288845d019604ba07ac99113261e6c3ce859d198a220407a863b132d06965b88c290351067658181da823b265c6cb865f0349041e0e989971b2e197c0e3819c80ab2ee458f8ddd1a5a))) (q (q (ReplayFast.packedGroup 6 0x265c4358bb9016e241c32b87351b2a073c4058ddd1996376c34a8e390a0232d400e8cb3037e00440ca8005000e36ac4dd801f06723422009c013001e00660108019039e093426f809b0295004e0098023132a003c483800113221cd432b8695007238e44cb815f131e04ec0df804100230f2418d81670022157c07284fb046210640134023816e000200fc3711a3a288c4a581a4803b00c420e400f801e004e4838997199d003e4c7816f001e007407384fb00720f24009801f007a002c2618001132e21ac0e785d71b0e04da00fc30f074a018404a401380720074073800f131e000405b801304e6007a00ec00f13220074014802f004600044b8899710d6241c32b85d706be02bc3158819111a106a017c991003a0f2400089070cae1cd471c8c23003f00044c8873507fa241c32b868f12e2265c43588e115b6062c1aa819907be1dd400f4029801e264c4c8801d932e00044ca8ac3042624144b8886b11d223843ce8677005e04c2007c98f0072003c073831b074a2ecc00584c30002265c4358013039e02bc08a827104e614045a78e53174604e401b400f8002265c435800f022a32d2007cd1d1a0e2c7c70a800b17e638945d38b47143200a46178c5d186600f46ed8039132a00740078d4b1996010c6d587d11a8e265c32f8b7b1942282c01a403d932e00f4000404386360f146a1828f08e20294023401d80720074020c0011322241c2ff401d8052264448380010cae1cd471c831b078a004426d828f003a157416d40398002265c01e8992805f195405440299b2a0002009c4fb001605bc1d284c3132e21ac0e7880b0025007e22483008027361c4dd400f878200044cb886b1a6234cc50e8be910960ca40f781550522241c0d340079a3a0dc466e87d11bdd00064cb8e43132e1a944c780070002003c0b7830f0986073c1d281350052063c03b84fb04e20372007c00b0002130c4c781cf1506001c1268013000e263c000801f131e264400180c9001d007e0b7830f039e09341d284df026a00a41a18c0900ee039c01c827109f601f2009c9930336004c24f866a80270c3c1d289610336149425289bb19822eba007c00b02de00041878991074a265c605879d0f3616241ae89c3001e02e41e18172801f130c0e7894500ce2744620813d0a3100063b98cb51a0e2654003899710d6264400987cf003e000427b84fb001e00bc6838b1f1c2a002c5f98e2504721e446488c070c02001c0218e29132a1f3c617899710d611f45d38b470fbe2d944f68d23131e06e448281cf1a8e197c3ee85af1b5619645238a85119a1e240208e2f193a00d6588851f1342064c647817d1c8200d2017c045120e012a000ccb5000e007c0098991000200ba025c1a3131d0116027824d039e137c014813313e60784391845b016a014a020cc2f17e62c7c020400f963e38540058bf31c4a08e43c88c91180e180400380431c5230bc4cb886b132611f45d38b470fbe2d944f68d231992288c4c781b9120a09340e78d470cbe137c3ee85af13e6278432c8b69148e2a1461488cd0f123274588851f001e2bf448f8c0d008331a42838072800301c41e4804f049a073c26f831b0052158c000816704321854536845b05bd00be4ca87cf132633240228007049a341c511802f1852399473082e8805f288c00581cf1a8e2c7c70a8bf31c4a08e43c88c911a0e2654003831b0fba063c2b18c2f1b5613040178d9718ba260c5bd89ed1afa0102022c777120a002c0e780070c02301c4cb886b17e62c7c26f831b0fba16bc06980c5185e19644b58b65148e1f7c5d88b47076a2e9c38f80e90475010e6178c5c808332740ec402f85fe13d47328e6106f20ba200fc9950026265c4c8801f10d6001c4b28993079209340e784df13e6278448380cf03dd007e29b86cd0d96362a009c00b039e2c7c70a8bf31c4a08e43c88cb51922341c4ca80070c02301c4cb886b0cbe347426f831b13c209346528189046a00a42d7814107760a7c7308043185e19641488c5d1c52004c482801f132e26544a480c910d6241445f84a11486223c1c5401f917e233446786491a96000427b84fb03460be44c78ba7007206d45a3806b0fbe045c5b2801f16a6332422d844b04a9007e6a38b7b1942282c588851f09d6003a000c0010221004e1e2831b039e264c077816700c5003e4d38193191e365c0e04007932e21ac4058007074a002c00481cf132e21ac721826f131e2d3c5d18c550cb61984121809d0676137c04d84b6800f241c4cb886b005e365c003800b00121f4465a8601163e38545f98e250472301c69687df19d6004c6178b651c4e1e444bb8e29132a003c3e789911a0e265c43588791baa2ee448381a3174e377413788ef11e62d3c5748a0f1a8e073c32f8b030792007c59a8e7f1b3230a464e8b111ce2064c647817d1c822e6c73c8dab15fa13744df891f18ce026c3bb809715861e743d987b70f4e104c63e852500821f9c087881d0ece194c3978a3f0b4a213407d4041941e1374004809b05de0f242098c2f039e265465a8bb90c02301c4cb8bf3163e01044a88a41111a14cc0c2878f07ee0fd45be8d0f192a0ed40e54041941e290c13a82bb08620ed41c6830702da022414d88d10599001e5dc8b1f0016265c43589071322004c0d18ba71bba30bc6a38995001e1f3c65a80090192) (ReplayFast.packedGroup 5 0x323c00a851b166a03c41368cf080370e4c4c88bb1000a265c00082c5132a14dc36686cb1292032433c801f0006073c4b2886d02ae2c1c6ca8907099602fc05e872f0e7a0224008829d0cda152c2ac80cd0bea280402e862711b602846b7810d00da290a008c001058a265400f8011000e265c436800512ca006410b803b08a6009432c8b530546148c2488c4101d6124c1254013800e265c006886d001600144b28b0700120004009801b088e00744ca80c9129214d42cd8a43060e09d4012801f176205fc21e401b932e21b40028965160e004c0ab8991000600044c7871f0c36132c49989270e5e1cf41628017132a21444268a290b4a054c1af875f0cfe3784336400f800205fc2f5400b800226444cb80050016006c006896510da003c0b1890508a2329c6398659119a00ec08f8101132e2524064800512ca006c00081fb02ea15c41628bb10ab60ed400b400f932e2644005801b001a000c007898e803700044c980b1079200ac0fd809f098e263c1fc83fb02c6075c40b825d023e0e7c03d88b70209002e00d8995074a000400584c91325002e4c88007132e265401084c3039e003c4c78a830015006e000801a80430cec08140079322001a00fc00109fe0fe41fd8018803b00041624019800206b4068817f1731004e1c7800480230944191400b8002263c0b284471c2e265418584c30686020445b83dd06890016002800109fe264400584c9132a07ec024400b8016003618d800109fe00341d8810080172644000800b1326265c18d84ff099e003e47b8aad0c35002e0008991000a265c007898f02de00040b284471c2e0c6c27f803f08ce11540058e55176226541d1802502be0aac0d7818103660562005c98f02de0c6c26f8cc1039e05dc25f86150366091c10c818105d2281c019826d0131001618d800109fe2644267800b0e3e0014264807f132a1c2426583b503a203fc39e82af09be0e044cb8189169a21b406482ad158e072c1c240059322002c38f831b000213fc2678009000a03fc265400b80160004007c4ff0099002e00084ff06360ec44c88997000213fc4c7800b00fe0e8c264899502d6057c00084ff063605dc26f84470232030404d8299049605a41e5400b93220024003c00109fe0134002c31b000213fc267816116d900060078019000200144b880390026264418789610676039c0a4898f09f60f240b3800b0986265c43580b7120e195c39a81cf15d22b6c71c850106aa06542af4005801e0064007800b0072004c4c88001061e258419d80e70292263c09d8c2f163e38545f98e25059e286462e8ba7186613ec1e48167074a130c3e88d470c1a)) (q (ReplayFast.packedGroup 4 0x1b2c3668009001a26440028997001e0c3c4ca85370d96002c00080f90242263c0378992801300240cb898f1b2a241c4c8899700021c7c1ff84cb1aa20d64159400f801a2644000800b07de001c4cb8005001e00240e7845f015a108c4ca84c5019200446568013079200645d8829d16260a2433682a30ab60b72009c001001a003c0058007015a0fbc0e78423098a26540648011195a00144cb882f0012117c4b283c900322ec45898289076a0a8c00b82dd0c9a0512008c991000a265c4ca898f0cf235345f18074801f00344c880030016265c00080f9131e18c40378993015a04844ca400d80020b84005c0011322001c4cb80050016002400689650006241c0098679058a007c4ca80c9129200441928327001e085c01d80250cb209d41af88bb14861dd4404882d0cda20ec5d0854b0ab2174c0c14011800226440058013058a341c58f8e15000e2fcc7128c2f1a5a30cc50c8c5d132e003443689070c02365460387df16ca049400289950f9e14dc36586cd012232d44f68d23001219e400f8d4702de0f2450d829f12ca055c58387890006073c3e88bb91b56197c5d88393076a0e8c060801b0e3e1c0c5d380b31bba022463480111c5e0a746cb80a70cda2c0c588855b0ab226845cd8ccb18ce1a3c48f865915fa10440de8dc10356) (ReplayFast.packedGroup 1 0xc00300020e62001c00309fe0eb4041400389fe26440038997000a0004005800d0006003c1878325064e128c25689950a6e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 22, ReplayFast.get4 done.1 0] = [0x4000880040000000000840020000000000400100880240004a0000080000000, 0x4000880040000000000840020000000000800100880240004a0000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000880040000000000840020000000000400100880240004a0000080000000, 0x4000880040000000000840020000000000800100880240004a0000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 22
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000840020000000000400100880240004a0000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000880040000000000840020000000000400100880240004a0000080000000 (by simp)
  refine peel_all [31, 53, 55, 58, 74, 77, 87, 91, 100, 114, 157, 170, 175, 218, 231, 235, 250] 0x4000880040000000000840020000000000400100880240004a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000840020000000000800100880240004a0000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000880040000000000840020000000000800100880240004a0000080000000 (by simp)
  refine peel_all [31, 53, 55, 58, 74, 77, 87, 91, 100, 115, 157, 170, 175, 218, 231, 235, 250] 0x4000880040000000000840020000000000800100880240004a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
