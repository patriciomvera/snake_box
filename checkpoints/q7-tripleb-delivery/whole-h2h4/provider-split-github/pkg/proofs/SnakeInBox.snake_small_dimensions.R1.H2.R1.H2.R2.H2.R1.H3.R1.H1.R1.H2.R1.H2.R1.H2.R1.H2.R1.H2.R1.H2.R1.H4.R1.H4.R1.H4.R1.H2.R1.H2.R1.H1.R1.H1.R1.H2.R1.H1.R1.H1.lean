import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x146685508)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa15422815) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x102131) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x15687c)) (leaf 0x1722d454839)) (.fork (leaf 0xd219c32829) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1606b9296)) (leaf 0x1121b1)) (.fork (leaf 0x10915f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6985b)) (.fork (leaf 0x11718d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a632c61883)) (.fork (leaf 0x1021c437831) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4781f) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15269d28e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b616c2581b) (leaf 0x5b036))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b235c69897)) (.fork (leaf 0x20220438861) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2d45683d)) (.fork (leaf 0x1da1c43684d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14f8ee)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xea19431845) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 42 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 50 3 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c69128a)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x63e)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e26c4581b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1656c3584)) (leaf 0x16e2cc51833)) (.fork (leaf 0xe619431843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x159eac556)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13623445883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1de1bc35867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2844f88f) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1528f4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(finish h)⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 48 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14968b288)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1b21842c855) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x18ff1862e)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1d21a432829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1626bd578)) (leaf 0x1762d459833)) (.fork (leaf 0xd619c32863) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1181c5)) (.fork (leaf 0x1e61dc39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1566a5290)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21bc35867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x173ee02a0)) (leaf 0x16e2cc53837)) (.fork (leaf 0x390360680ca18822024) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ea1d432835) (leaf 0x12589a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 47 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1696cb29a)) (leaf 0x1722d459835)) (.fork (leaf 0xe61ac31823) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a232462889)) (.fork (leaf 0xf21d439855) (leaf 0x123816))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15d6b3564)) (leaf 0x1e22c457831)) (.fork (leaf 0xc217c2d81f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2444688b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023045c8b1)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1548f8)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x112a23)) (.fork (leaf 0x1762bc568ab) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x148689288)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x15787e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xf21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1616bb574)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1021842f851) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1546a128e)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x72064))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1da1b43284d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x150870)) (leaf 0x1722dc59897)) (.fork (leaf 0xea19422825) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1d432835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 43 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14d69328a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1686c929a)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xd619c31823) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x16228448889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x19231c62889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14a864)) (leaf 0x1822c457891)) (.fork (leaf 0xba1542681d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23646b859)) (.fork (leaf 0x19623c45883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1538f6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xee19c31847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x101177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 44 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 52 5 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1458da)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1b21642a819) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2b9)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d61bc35863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x17627c4d893) (leaf 0x118629450))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1646c1580)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe61ac32863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61ec39833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x149862)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15226444809) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1a433847) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x109151) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15069928c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1b616c2984b) (leaf 0x85))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16bed029c)) (leaf 0x1ea2d459835)) (.fork (leaf 0xd219431845) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16626c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15e6b5568)) (leaf 0x1822c456891)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2744888d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19631461883)) (.fork (leaf 0x10a16f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c4768e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1558fa)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644a889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43a839) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1448d8)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1887092ac)) (leaf 0x1722d44c839)) (.fork (leaf 0xe21a432849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x160eba572)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10c15f) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x120810))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x15369f28e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6704e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3646b897)) (.fork (leaf 0x20220430841) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1b43282d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2744681d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xea1a432825) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21d432835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 50 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14ce9228a)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1b61742d853) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3646a855)) (.fork (leaf 0x104a07) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x165ec4586)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe61ac33863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15aeae292)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623c45883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f81f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xde19c31827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x149e8c288)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xf21642a819) (leaf 0x3f43f87e0fb1e43685d07a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2b5)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1d61b435863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x14c8e8)) (leaf 0x16a2cc51833)) (.fork (leaf 0xce19431843) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x121892))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4e891) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1576a7290)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15224444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1131ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1518f2)) (leaf 0x16e29c4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1d639c71863)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(start h 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14f69752c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x20238460881))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xda1ac3282d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x14e86c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x107163) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1d439865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15629c51883) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15deb4566)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10716f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x114a27)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x181efc2a8)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c234467891)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x148e8a288)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x18bf102ae)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d21e434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1111e9)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x161ebc576)) (leaf 0x1762d459893)) (.fork (leaf 0x1021842c851) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1131c5)) (.fork (leaf 0x1e61d439853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1488e0)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee35c63897)) (.fork (leaf 0x14624c41803) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1da1f43684d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x172ede2a0)) (leaf 0x17e2dc59897)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x20238440861))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1942a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1141f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14685c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf617c2d853) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b23544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x168eca29a)) (leaf 0x1722d4598a5)) (.fork (leaf 0xe619c31823) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b232463889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15ceb2294)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742681d) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x118a2f)) (.fork (leaf 0xde19c2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17e6f52a6)) (leaf 0x1722dc5a839)) (.fork (leaf 0xce18c23827) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x108177) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14be9028a)) (leaf 0x1da2c45688d)) (.fork (leaf 0x102159) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2bd)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x118e2a452))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x164ec2582)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xd619431823) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61cc31833) (leaf 0xced96242))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1596ab292)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1ac3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f897) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ce1bc34867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 44 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(start h 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 48 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14785e)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b616c2981b) (leaf 0x87))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043e841) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21b43284d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16ced229c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xea1b432863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc32835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15eeb656a)) (leaf 0x1622b448831)) (.fork (leaf 0xfe17c2781f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19631c61883)) (.fork (leaf 0x1021c437869) (leaf 0xc758723e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1857032aa)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21a433865) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e434839) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x144858)) (leaf 0x1762bc558a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1568fc)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d21a433865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d893) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x160eba296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x10aa13) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c6589b)) (.fork (leaf 0x13e2444788b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c632c61883)) (.fork (leaf 0x1021c436851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x152e9e28e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x6604c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438841) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x16f6d729e)) (leaf 0x1ea2d452835)) (.fork (leaf 0xca18c22825) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21d432855) (leaf 0x124898))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14c691520)) (leaf 0x1da2f4568a5)) (.fork (leaf 0xba16c2981b) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x165ec4298)) (leaf 0x1e62dc59893)) (.fork (leaf 0xe619431823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23746a89d)) (.fork (leaf 0x14224446889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122894))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15a6ad292)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x19623445883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4781f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14968b514)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1b21642a849) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2b3)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14c868)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe619c32863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x121812))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x156ea6290)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x151872)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21dc39867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(start h 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14f69728c)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x17a2ec5689d)) (.fork (leaf 0xda1ac3284d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1696cb594)) (leaf 0x17a2d459835)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b232462889)) (.fork (leaf 0xf21d439835) (leaf 0x123896))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16629451883) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x15deb4294)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x15a2444688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x202304588a1)) (.fork (leaf 0x10416f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ce1dc37867) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43b859) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x148689510)) (leaf 0x1762bc5582b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1578fe)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf21a432829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2744d81b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x161ebc296)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842e851) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xea1cc31853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x148860)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x79072))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c63897)) (.fork (leaf 0x18622c41803) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1508f0)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a2744c895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1111f5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 43 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(pinD h 47 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14d693524)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1b61742d81b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021f43683d) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe21b435865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1686c9590)) (leaf 0x1141b3)) (.fork (leaf 0xe619c31843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1121dd)) (.fork (leaf 0x1a228448889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1a232463889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14a8e4)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742a84d) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e27c4d897) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17def42a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 44 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 52 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14b68f28a)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2bb)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b627c4d893) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x164ec2298)) (leaf 0x1762dc59893)) (.fork (leaf 0xd619431843) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61cc31853) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1498e2)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19226444809) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfe1bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xde1a433827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 44 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x150e9a28c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1822f45689d)) (.fork (leaf 0xda1ac2682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x16c6d129c)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xd219431825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc32855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15eeb6294)) (leaf 0x1e22c456891)) (.fork (leaf 0x1be17c2d81f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15a2744680d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a631461883)) (.fork (leaf 0x1021c43786d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x184f022aa)) (leaf 0x1f22e45b839)) (.fork (leaf 0xe21a433865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x147e88288)) (leaf 0x1762bc5588b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x188f0a2ac)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1d21c434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4e89b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1616bb296)) (leaf 0x16e2d459893)) (.fork (leaf 0x1021842f859) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e2444788b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1d439863) (leaf 0x120890))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x153ea028e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x6a054))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda1942682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1706d929e)) (leaf 0x1722dc598a7)) (.fork (leaf 0xd219422825) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1d432855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 43 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14ce92522)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1b61742d84b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43d875) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x14d86a)) (leaf 0x1e62ec59893)) (.fork (leaf 0xd619c31843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224446889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ce35c63847)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15b6af292)) (leaf 0x1622bc54831)) (.fork (leaf 0xfa1742a84d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15623c45883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x153876)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149e8c516)) (leaf 0x1622b45288d)) (.fork (leaf 0x1b21e42c855) (leaf 0x1161fb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2b7)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d61b43582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62744d81b) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1646c1298)) (leaf 0x1e62d459893)) (.fork (leaf 0xce19431823) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xcd593242))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x157ea8290)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19224444809) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x176ee62a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x115195) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21dc33837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 43 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x14fe9828c)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb614c2581b) (leaf 0x5))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1b43584d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744681d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14e8ec)) (leaf 0x16a2cc52835)) (.fork (leaf 0xda1a432863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b234464889)) (.fork (leaf 0xfa1d439855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16629c51883) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15e6b5294)) (leaf 0x1622b454831)) (.fork (leaf 0x1be17c2d84f) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b23544c859)) (.fork (leaf 0x13a2344580d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18e31461883)) (.fork (leaf 0x108a0f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15587a)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ce1dc33847) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644a889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c234467851)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2b45582b) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 45 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x148e8a512)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xc21642a819) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18c7112ae)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d21a432849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1626bd296)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1151c5)) (.fork (leaf 0xee1cc31853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x155ea4290)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1da1b42682d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1736df2a0)) (leaf 0x17e2dc59837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ea1d432855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1161f5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 43 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 47 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1468dc)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe16c2981b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x168eca592)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xe61ac31843) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d232463889)) (.fork (leaf 0xf21d439865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15d6b3294)) (leaf 0x1622bc48831)) (.fork (leaf 0xc217c2d84f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b235c4c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023045e8b1)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x154878)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce19c31847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10c153) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14be9051e)) (leaf 0x1622b44682d)) (.fork (leaf 0xf617c2e85b) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2bf)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1656c3298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1c61ac32863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16224447889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x159eac292)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11e23445883) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4b81f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x152874)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1a433847) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 44 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(start h 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1478de)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5602c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043c841) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21b42682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744a88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14f86e)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xda19431825) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ea1d439865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14b866)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63746d85b)) (.fork (leaf 0x11518d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c631c61883)) (.fork (leaf 0x1021c437851) (leaf 0xc758730c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x185703604)) (leaf 0x1822e45a899)) (.fork (leaf 0xd219c32849) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x293a167d0ef02ce43c2163c7d515d90aa607f810110510a9645388a502650a8e11f8ba6850b285c142429f980230aa14ec78519e61e1a144c8a3113e04ca143cacf03850a1650a81328507212c67e884c84d71d34679874a84cf25241224265987e20ac67e8828847b08f46234263943a228c38786be84c3311412e8cbd0755097e30d8b630c42312c5678b4684bb0ebc622425b82ce18020a2c1451891096617a82be823b293c08e8a5484af053c44987bf0f7105460a8827284ab1f44425424584060afa121c9a3149d09065008a4e84731fbc11c423f95ae2b64099423b94be08ea11ec229147208ee531814684731f4456c87b8846f215467c884e846727fc5018132845f09cc64c826e845b11ec52f8a588457279c6224229988e28d40918a38844f0ed41dd8134844b444489041b183623d1a111c1b11e8908860d88f42843f06c47a0421b83623cfa0b7c16f1cb108560b78e56842705bc72a420f82de394a104c16f1ca105ee0bd8e4a840305ec72441ff82f6391a0fac17b1c89078e0bd8e42830b061471641e1830a38aa0efc1851c5107760c28e2683b7061471241d7801638720eac19d1b95074e0ce8dc883a306746e341cf833a37120e6c1771b5105fe0bf8d98839705fc6cb41838306362a0d1c1831b1105ce6bd81a302e635b20e4c1a31ad1025e61b8096808b30dc02241c7866e31220e1c9a515d906fe42a8ce510a506f63e58852836b21643e0883083673d6c4d38f5c83633cec0008f3c835f2b6c56e8132835b302c59f402798860e14013838c835730fc4188cdf105d06a66d08da3031f1b4c62341859c42053c711417b9c7e1f5c72041799c5e324c71841759cb639740b8c18f0fee30fa0b7ce4d02c2393a0b5ce0f1c1a322c6f240f981f237e2005c00b1c1237e40b6800b03360674704816b1b76372c6ee800b033a05dc704816b1c1637c46f98de51bb237240d48db882db373c6438dd082d737e46d88c7b1b65002e0d5816f033a37340cd8dbf030a36bc0bf8d9f02f605b40b8817502f205ac005911f223a34ba005c00b1a7905ae0b58d4a82f305e46aa417582ea358a0b8c1711ae505b60b68d8282f705ec6c8416f833a066c0bb817f030637846f18dd11b9636ec6de8db31b5636646c581ad02e605bc6b58d6d1ace356c05e8d58835b35ec3b48d76835706740cd81771bea37dc6f281a51bba372c6de81a99b52368463a8da2834b37946e78c811ba1068e0d18d57029235620d1c16f1ab506766e0815f1b85066e0bb81851b5905de0cd819d02ee05cc0b78d7d1afe35dc6b58d6d1ace356c05d8d58833b060c6c6419b82fe366a0c2c185030605ec6c7418582fe36720c1cd850006361a0bfcd93029636520bdc16d02ee36020b6c17102da35c20b8c17502e235820bac17902ea354a0bcc17902f6447488d8d2c82f7002c69d417982d635220bbc16d02e635ba0b6c17102da357a0b8c17502e235420bac17502ee446c88c8d2a82ef002c69c417582d6351a0b9c16d02de35720b6c17102da353a0b8c17102e6446488b8d2882e7002c69b417182d635120b7c16d1a9a05bc0b89115222634920b8c00b1a6505be0b58d4082db05b40b79117222a349a0b7c00b1a6905b66a1816b987634fa005cc371a6100260048cdd001505a60048cdb0015059e0048cd9001505960048cd70015058e0048ccd0015001e0048cb5001500160028c67000d05860028c65000d057e0028c63000d000e0028c61000d00060008c5f0005053e0008c5d0005052e0008c5b000505260008c590005051e61e8c3918a504d661d8c3718a104ce61c8c3d189d04c661b8c3b189904b65fa800a825726ec00341299372001a093c9b7000d04964da8006824726cc00341219362001a08fc9af000d04764d68006823726ac00341159352001a089c97d000504464bc800282171fa400341098fca001a082c7e1000d040e3ef800682031f6c00340ff8fb2001a07ec7b7000503ee37f800681ef1bf400340f58df6001a079c6f7000d03c637a800681df1bbc00340ed8d6e000a075c6ad000d03a6355800681ab1aa400340d18d4e001a067c6a5000d0336350800681971a7c00340c38d3a001a060c663000502f633080028177197c00140b9800e197400240b7800e196c00240b5800e196400240b3800e195c00240b1800e195400240af800e194c00240ad8006194400040ab8006193c00040a98006193400040a78006192c000409f80061924000409b8006191c00040998c6e002204ac5f50011024e2f98008812315fc004408f8afa0022046c489001102261a78004810f0d2c00240838692001203fc347000901ee1a2800480f30c7c00040778632000203ac317000101ce18a800080e30c2c004406f82f60012036c179000901ae0bb800480d305d4002406782e60012032c16d0009018e0b5800480c304940004059817a001202bc0b90009014605b8004809f02d4002404d81660012024c0af000901060568004807301e4000403780ee0002019c075000100be0398000805701bc000402980d60012013c0670009009603280048047018c002402180c2001200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf3e42c83ce894b053c24b8139025d128e230834487a730fc42e83d2894305241d14383987e00f41c1432180020ca424a832082b3053c0c98159025d0a7e004829e861f0024187449982960bea133c93304cd098e0a5826289272d345ac8b44836b06d461f448f89e613d41344239859609120f3c14f047105f63a78ce90ea9054e15b8c9f057504fe0b0850102a6079c09f817c84af2b6412b40bf82be02fa003c00712e912364198c3e891700044c24489800a26f2243c9e1188905a60b4862c8907057c38044819476311a23dca37188d11de000832088db28e4623416382c62b32235c9eb188911a64f18c4488cf2794622445d899a312222dc14f025d11660b1848e80fb052c03e4385870a310a016c1490059114e26a8c4888a3132c624444d89a23122225c4cf189111062698c48887f05840be416582ca16120dcc1b9187d07060e08c3e8873053c3dc438d871a310a1c5c38b18850e1e1c38c42886f20c461f4433905630fa213c169184d0ec61d88c44874f0e9c62244259756312a20ecbaf1895106e0048c2a880f2e9c62541df9762312a0e8cbad1895060e5d48c4a82db002431d40c983be032470b8e0d0f36383a064c40703a237e40b681d11bf2101c06481831bd6374c0e783dd0352072c0d183e9039235946358d6682db37946f4816d030503266e780c91ba11066101841785de0b020ddc1bb187d036e625889d06f9035e06d80d70261105643e823a882726941204097831e025a208ce8f10c23a42207c49d026106f642c81bc881b08dc080885d028d102e5388a7518ad0fa61f48d7883a30744700434986924392204c34921c5101e0e88e02835306a46d243dd87ba36d2202cb59168d00a6621803d00520e1a1b1c27b04f2310c09a832f06c60e32201c24d192a0942200d0bf16ca4302037c14100de093a1ffcfb1077a3eca1fecee111da3b8a1fdd00314ca4012041cc43070a020c1c343f990de07ec0a3800502690fde79082f31e3d0fd67778ef11dc23b8c76a8cb11d990fce2228c7f089d0e261c48c4287e315a45b88c4487d7310c1c683ad98d20e22029cc4508ea014a0ebcb6b06c22cfa0e9ca6114ba315a0e6cc49065e13fc26841a5975a2804623419d84ee09c20cdc18d05920af20c2c7fb100204ca0bdc7d5109505e60c682b682ef0eb4622416f829219ba07cc80d100a04ca005c17907d605bc0bd817f1c7a06140e981cd001605dc0cd819d1c3a383470f8dcf034a03e46e88e0f0e5a368a07ccda91b7a03e46e88e0f0eb236ca07ccdcb1b7237246ef8df101f238120e6c1cd1bb2075c0b58dec83a7075c0b581d31be2381c0058e1e87d705d473341799cf639e41f58e6902f239aa1f5c17f1c72080410a81e182ea39920bfc1e107d60744703817f03a637ca1f5ce1b03a238046fc8e191c1e323470641d182fe37bc6f681a5030705cc6ea417f82e607346ed417383a20fac1f8817f03060fa40b943f18352369a1f5c3dd1b6d0fa66bb86971ae90f9e79680071e5d0f967b480051ed50f8e81e8ac5207d0f8662490b5069a42da1a4c34918950f7e88081692205075688480092215074e0e68ddf03aa0f740cd8dba839b074c1ef81a903990f7e1ee8db885333b8414c8ee287bb36c43758db287b73eac7df8fc11f623ecc7d28cc51f350f660a383d782be04d21e9c67910650f3e3e58850875f2fe45a78b4087572d1c68a8b4087532c1c57b434588c60d143a843a5a126141c84a43a38e0a19d433743a18fae1bac46a8268873b1c0c38281328737095409940eb909e040407581468723311c1c88d1b14750e465198c468203212c080884e871f0f541e58134870707ec0dc437d98962e9c68d8bae80a73114113813500a609821bbcc4b159e2e9a1b9c82d187d0dc63c4835906df1e540a3436d81ba11d42244363988609dc13c827d026a0f1c1b18c54840f0814103813086d7310c1c6802718921354266808900d204d21b4c0dd0c3611221b3c46108c61d4a1b2c217033e186c17782b486c7310c29683c907190d864e089c702650d7e6248535093613321aec4ff0a0204d21adcc45158a0ec21acc78901de1e121abc227070d09be51a8c4680cb09a4137806506ab09ec09a435394e629dc0a3435190d2315a1a7c24b18e6093a1a6c5491885018e031813486971f440994349a1be43845df8c468657214c670885085d330fc3f787d10e9e0ba43c9832a862f256c18b4347850a2e9a1a2c6cd188d0cee1d58c44861f2af418743399d2a3aaa19bcee104fe3b8a19ac7ef04a90cce50a833193460cb652c8cef14a503d651e8c4681e703d4079874a86572bd4576811f028d0c3e4b4830e864f1f445764325a1920594865432399560ada18fd093212a2c1c584814685f3269417c431d9572295218dcbab1a1a2ec218ccfd51fd50c46825816320990aa68758310821304241548af2862f24cc3838c0d0ffe0a944934315988a159c1d54313941e286422242cf859e43d2188c2cf21e5095e3f787d104ad0c3e6018c2a86170c2c3c5430d857232a415a430b99c21e32183cacf0f9a2bb2182cc3f105a04144154109821230fa181c7ff181a2d1a154c2a9187d0bee38186be8213042c084882885f30a1452742e9987e21643dd883285c7216c42942dd968a348c5a142d790b6217c62b42d5a126140c84a42d3934a)) (q (ReplayFast.packedGroup 6 0x2ec3c245f3989616822f8cce70e9d17be3cb879918ad17b662381c70da209ba2f5cce901e917a6093812108f5179e6228b6b0d2a03e407d45e58abe14a22f1c6e30931177e0cc85dd85ea0c322edc34d189117666228b6b0d2a121a2cec13301f21f0c2ce45d5954e311a074c0350059034607480d10e95174e374829c8ba3047c576406d80da04d22cbc2ed0b2d173e42c81468b9b216c42745cb8dd2293a2e3d08d0a86162c2e1d09f21420b5483f9086835304cc4c3848a82e7104474c416b82e605ac0d445c19f7616fe7c78fa48b7b3a3c43b8e9083df3a3c0f78e908b77164c1b945b984760cb452a899d0dbe051a2dbc6e5026516760d7859c82171f2c57a810b10a516d66228695158203ec2d9ca630dbe29522d8d073210d16be0f0821483e705ec3ea81f28b5b3a3c4378e908b573adc75f45a3830a168a1a9d00306a640122d4c143088108665b3829e842f085c10c8130841b082c106813088cf31142338d0f0455169e74788671d2116967a481c71e95162627e85888b471eec21c45a183a2348c212459f8faa2d8c0bd81f38196214a0b2c1f302c9167609987bd0871166e0a3823b1332296a2cccffb2021165e0cc82b486830d0423b45958b2a08ec52a408f811e31522cac6e10b05164e5a68b4f18ad16465b1817a8b1f41dc2c6d08b213d162e26083e3059e13140f082a90429162627d8c548b0f0bdc62a45858fde1fcc0994581958216022c1c23b028e266452c45818dd21a543c2457f856a327415d457d8f1e33bc3c4457b8f261b7c3c545798aa614a22b9c9330ae515de2e88c488aeb1f5c576434588c21e4c1a245738fe2249a0c4c189026115ae33c817c8ad30bb416040fb890e119c08d80ea81ef03dc07d80068ac3125c24a81308ab320245b58b3e8aaf0e1c65c838a8aab1b343c987508a9f1ffc493454d8596034c10182c0894f1b64253440f8936103a0abc15708b5152e54f8c46838f071c6214549a0de4222265d06f2105087e82f9033043d12fe804901c897b3f7c7fc44b79fbe3fca25acfb71f9912ce7c58fa087cf3e2c7d343e587ce0f92258cee71df512be7738f0087bf0f7c76844ad9d763b42255cebb1dad08261048eaa82eb05d4743449f9cde3a1a23fc1751d010fde7378e808437086c25f8ff48437086c25e8fe0843707d425b8fce83eb072c25a8fb8839706cc1fb8fa2836706cc0e581f504363d420d9c1b31f19072e1fc81cb09663c4a1fcc3f909623bf21fcc3e1095e3ba21f0c3df095a3b4a1efc3df09563af21efc209093e3ab2104c1e304123a5a0f1c17503c63a0a0bac1db02ea39c21eccac508fd0f561ea89f313f60f2c1ec430990ce07dc1fc42fb942e1b140a588970dca0bea04ec3090139012e184804a869318942b9417382e6132a0d4c1731bfa06a41f08e1483b705cc0ed83df1bfd0c961928348898f0c9426344c18982131a2a1d0912149150684790a48a7f42448514539a11e428a29bd06720f914b6833907a8a4f40a41114523a002405a28ecfff202d145680090148a173ffc80a45099faa3fb2283cfad1f85140e7d78fc289ff3ebc7e244f984263e5a0d8cf070361139678481b089bb3b7c77944d59dba3bca269cedf1de913467598ec6899f3ad4764400b80163a8a266c00b1d41132e6fe81da82e7132c0b98dd68997374c6f541d5a1f2075210ad0f703a9080687c90fc83c343dc87e40c981923a2a0e4c0c91d11002e064800b1d1905fe0e48e728193132c0f08215040203240bf8e3a8997072473b44c9839239d20ead0fb03a90b3e87682ce869343741a444c7a1b60d22204d0d90811131686b8408864b42cc19244c1a1620c921f4d0af07d10f8e85683e887bb42a41ee4223a076088a110d03904410c4681b831107c64112188c31120a512fe7ee84bd9f9612de7da84b59f3e0fde0d98f8884273d5c109420f9eaa083a0ffcf5303fd0f967a781f48367086c1fb83e51e9a06cc7af43e587ca3db21fbcf771ef506c678d81b083bb3c5c0ee41cf9e2a073a1f3cf110395086e259821b07ce3c3c1fb8f2287cf0f9c79844b39df212c677284af9d9e12b675c84ab9d52127e74982099cfe078e0ba8e6c83b7384c0d4417587c205d410481e31c6638440ed417582ea397a1f0cdfb07bf374c6f341a39ace068a112cd650345075611281d507be441a0eac1d5221d089611283e107be44121f0c1d522190c9619290c707c242f2192c32521a10fa61f490c507c242ea1f4c325219d0f761ee90c307c242e21eec3252199088e11183e32091088e1889056844308841f1904684430c4482a421f843e0f8c821421f86224142109c213043e06cc7b3421f87ca3dd2109cf771f05083e107821303663d92109c3e51ee5083e7bb8f8083ff07fc10781b31ec5083e1f28f7083ff3ddc7bf41f583ea07fc0d98f6083ff0f947b741f59eee3df20d8c1b103ea0fdc79541f587ce3ce20eec22303ba0fdc79441dd87ce3cda0e7c221039e0fdc79341cf87ce3cd20e5c21f03960fdc79241cb87ce3cca0e4c1c90426032471b81fe839305d473141a98352083c0fa81dd1c6906a60ba8e608347073c1ee81a90396068c0e483e88747127c6244351830a0d840998691074506965308a5d06a208ea0cac5d1034904be0a7819502ae04ba254c2c90286093a1d4c99b0751129e0a586c30d7d) (q (ReplayFast.packedGroup 6 0x17c29646818476051c4ce8a588beb177c44e8211214e1484292842f056e0b2461f88a3030a0a2444e8211214e1484292830d05e617d485385968beb1a3c2c845df913a084445190a70a421494624849b093a1b0c18682b705e60b2461f8681158a1bfc14481850bbe1a3c2e945dfa14e177c23a85f50b211bfe5628a151346172a340d0a71892126c24e86c30dfe429c624849b093a1b0c2908c4707460c4c2228c0b03be228c05389a30d02289c19644a1814e1282380c3610ce51bfe14490a70a4a148444e821111460adc22282c909a51bf622f8c548df70b2c06982b68df30504228417b92c205ea37bc6cd0f261d4a37acac10ba51bce06e85de8943061425045f98086310a2d2c9cb139a0a22296c9a7074d137615b8c830579134e61f81850cea27342fc447989ba134c7708ee31db23b3465840f18e9e03c43a6415982760562111c22308f107fe111852c839f073c0ff41c983923a7229bc0c91d3d11e623c8536862311e483c421386224024811420f841e16941098f988de3083c7ca460d841e3e4a188c3110c19088681382208d87037c36142df85be252461f466f814e026c4e686848cc302b456d8361038e122a326c7070c99190630d82cb01a606642b4429f96d20a7a2f5c0b10c8117a6347866e8b8f27cc1c789fb0b8d08662888660824f2afc10c41218242311c09385eb0bd1155e2ab8c428dcf08440b8891b056905ce0b9849f844a127a131c6c70dce098a377c9cd139604ca376cac5089d1b8e5de81d08dbb223c0c146db92aa22742b946d9a04a088236bc36118891b560cb86d380b600b2367c2cd05863152365cc4b1a2e27340d784068be7312c5008bbd111217ca364ca0114a91b0e07081308d8319ec1c246bf9402312a266c4cd0d7b2b3c62546778c8e19dc1c246478d1e191a35dc5d1028d1ae6312838c8bcf31142f385d88b43168462546b798ae17bc55181628bcf267c2f346b590ba2142359c2ef045d1ac64ce859f028d01f606f807c87cb0f94296420983c6082419c81ef1cf909361fd8c4680930104024824c8d5f4034356c60d20420c4202cc05100b20932355c0770261015e026805704991aa600d801305de0192353c75119be1d4a2e7c85d0b9d10567478e910b7a105225fcfb1198a3eca10fc4bf043d1a9684386a3a0d641ca350cabb0d3f2a7454a469d900a2d8c5698b468d371c5c6e8816b1bf218c40628de503b5070e5b081c28d33061c0c581308d0b2d8c07c8b3e809f0924027824e8d073b54775458f87c611e42c743db87b618620f5c1eb03891a060d789cb09150a7e4b4829e86ab09e41aa463381a618ca33fc8590f92214a33ec2bd18fa0ad210ec21d080d036606c802c8ce71a4c3f9867502dd19be3f984a08cdb08fc5d9425b94ca096a1abcc430a660d5a330c50f026a2c1c3304029810600a409a466b88f241da2bac57508b519a63668146875b310c6248533044e0eb41b5406383820094031466780ba0c52332caf719f22bc2331c88f177a2eca1abcc4306ad198600181468cbf268c245465d84e231e4136465b85b6092232cc3c518a9195e5b781c28cab3e6c7de8f87096517364a985cc8a5714ac2bc41f79d1e3a440fb81fb02690dbe3c9836e80bf017c34c8c448c1f0bcc177878a8c170cbc22845ed806a062c0dd42a398960a8a2e3c161028d162e6238bbd0bd9149e62385eb08f5100662484010b8d1326200858a87cb182c293421f8c1e182c10f43dd88020f72188c60b0621089611284c8836716941f241a3844a16940d181b31f4d07fe2d281fe841f169410744f98b4a13e20e4c225039105fe112817e82eb068c11281748193089406441cb844a16940d181ca87bf08940d183de87c308940d183e08437068c2d28225043507d60d182250b4a07d47e6447f8346089423f43f9844a068c1fc4209844a068c10441e3844a068c0f141db844a068c0ed416b844a068c0b544d180161342267c00b099d130620084c0864b100419244c78802131a1f4c40107d10f8e20083e28a6f183c29b452d8c1e14b2110c60b0441088e305902b04451836307906288f3183c83242ff8bc2156c23c82ff0c1a05b2329c70d0e2206ba328c15b08b5193e17782388c9b24c431f4025837600940e0464b8326065c0984649857a322415f46478e0a20340b7419f833e06840984645901e075a321c3371ddd1906059868906e11166312845918a918fe4ad8809124d18f65048a0b026518ee622869516de121a1a1c34314b118e63108c0d02a518de625889d080d18d63708a528c670b2c0a94559981a1562318ce0f0f363832317cdcf0e163742316c1990c570bb415e462985de031415d4627834608940f18411067118961db83b918a9188e55a8a948c3b089c19e83b084a3022c13d82508c333e746228fbf1f82185e1ff8fa50c2b3e147c746139f763ef41ff8f8509651816200908d0b86150c26383e30c070b3c26282a90c091336310837c8017089426686151cfa184c301800a8c2b0724005461383de39a2307d05915aa416a112ce2f028a38c20d1c60f034619ec112460f987e310c11280430345182e81785d52059181687f81d48c0705fc0644601831a17fe2ae85288bfb10447354031987e00c429a8143037517ee09980f90bf31c7c2fbc68f02dd17462e88af48beb1a4c62240bd817a) (ReplayFast.packedGroup 6 0x153c2f38b3316720d8407e818285b3312c302851b03360bcc28985190286147c5b187db16722cec16282ed05b216d4211839485b32d8c302851b03360bcc62585130a32050c3ed8b39167617dc6058acf01320b24069870b0a3e0bb42da810b0f7214bc1b78783031e0b64124439598860e3401383b506aa12a42e285c907291e0e62187830baa18be3d7844e8bef15742af85b4872b310c29785630c5e1f7a02fc00108ee1c4407c839500be17da400c2df02f90b1616282e505791ff657f8b0518ad08ae622822b19c611aa3fbc2c505ce0af23f9c9f3028d1fbe4d287ee898b0fa426384c50b5f0b3c15485ae8fdf2b043f6c6e900ad1cc683f90870e611fae26282a88d27310c34987df8dfa0e32349c0910dfa3154046844e8c5f158c31246278aee1172302cc4b14021f7a200d0e908010826349862f041114de874860489931a4c3178626896b43a426443f587ea12d20d1c6930c5e14dc0d1450987ea142218cc3f5063105d6317817487bf18bc34983de87c318bc34983e084370fd4349862f0a6e086a23fc62f08fd0fe6317869307f105ae317816a86731a4c19c44d18d261342005c69300163acc76442cfa1d20b3a154d0e905511fa61fa8fd08fcf1a4c75847e58d263aba3f1c3f51fa51f861c6802701120d521b1c27718861bf4013836285b3310c2e485c50fc217142e483b705b218923f0c38d08aa1bf416cc71705b2100a3efcc4b181a050c28c85130fb51f7656085e68fb72b3c0ef857708b91f666228ac10d22121a3e9c42307091f36347854e8f93111c642844e8f8f11d406e84448d731bf435c47c38baa0e123dfc13908b507d656085d8811f1134047809588ba025422641cb8d260fd431781cb096a133c0fa4603a1d2131c30140fb8d2a0d6407d47bd8d2a2dac42744af895e073a3ddcc3f007e30fc09c86678a8e06ea267cf9b097e3e721facc471f8e28147e442978d263ac426742939db60fd2060c667188902ee14b82930269017e06080bb1886017c2a383888d273a941088ea68c873b3476c864288cf027c622869308cd1ee63d88c4a8f6f0ca43dac453192a11323d9c35508051ec66238a0102551ebe1cb838c8f5320e441e85d08f4b18840ef458fa022163a0c8c66b211506260c881888ce712c40d94357988604d401d8356808719ec0218c3e8ccb1c4c4e286728237046c09486648d073adc19b8ebf0d051b5e17780dd0afd09460a182db04a104ae4ce866502560cb2063c475018e1122233c6d708cd04be09d812e83c718bc6fc863103c51e8e1aa827283b718bc0ed47a19d823b5439d4125822a0494332479f8c1a3ea22c7c6d90b1d16a662485350b510a36113828d0c49076e31881da8f3b1ba452d4791968e345c5a2478b85e62454186445788de115c224411998920cbc0e68c9508a5043e08781190d4d1e0e3a987510d4e010c16f81ba8dfb115437e438f9f620e3c7d9477f839e3bac77f45c79f62171c7d9477d8d5a41ca122c2c904891d8e3b184068ef70bbc3b9c2030c911db661f82c91892050c25480250382013c035876586ba182c09a44a5988e1b443b2415b82b612920e7c537039d06ce29b81b283bb14dc0ee44e58a6e13920d8c5370361072e29b81ca83eb14dc0fa4765988e2ef413747639a0e077a350c7090d411d86404895b109d1d7e20785330a511006188840120d641ca3aec2ed056904163e18439020a215a3adc0dd0e161602296c2c90a591d666258bbd140210921edcfab07b51d3e6258c0f141e101a35ac0ad01521a542a745ab98920504280844087fb3bbc1fa83fd0b551a3634686b48e8b3a3c43e8e908e87266452f8a588e831a544ad81008e7f3ec44fd8fb28e770cdc775458192c2160239bc68d13f611a2398d09d20d6132a0f6d093212a2c240f643f190aa214c34b83f1074d1cb617982ef0bd615ec2c1472b8b66160a394c68d10ba213a334c669188d1c8e11d86810dc22952390c279049d092e127824b05be1c7e0c7874c80d301a4229471d8dca1e12334c66904791c6e347817a8d53028c354471784fa09dc62a471584f2055432e47119126225c099470d988a15b402e83a68dff312c50c8406869b0d3462445f98dee337c2aa45f58f4a1eac18f45379e1a0b7c78540c98a6e032410c8e848193032474e42199d1e3a446528e7c83db424c10c909483d30b2406e818d083102fe622805d08ea0e9a02cc1ed03d2315202bca4f1a322942024c05700b2012405f45df969233fc59f41ef9cd6127c61f8e991d3607bc73e83f68af3034c16882b886470bcc34a884e85730c8c15c456988da118e2318c428a5f14bc2bc454f81f2212a296c2030ad1148660689570e0e153a269c707124d0c1e1fd900c807300e44d1830687472d8c2e787f510ad0c4e5b18282860f0c1c853849118910c1e85383a301e10c1655c8ac5089103c63ea8b6315d9017e2fc816e8073227402f8c3f0592429c29285df051205241088521056e00e42078c4880bf0a240a485df214e017c01c840f1891017e2fa90a70a420c4c1448705051217d44518185113a429c2908525061a0bcc10882b705be0b2416586751892124402f8c4702fa1e5411d80f111460a2444e90a70a4a084429082b70592134a078c4490baa03c40a3899d0659017e853851907461f3418281c316462c4c0b783070216)))) (q (q (ReplayFast.packedGroup 6 0x269420987370b0603bc0be43a9814604d2116cc3f05ae16ea0d4c13b08b5067617780dd0569060e67083ce824b1ea42e741218cf21e540be40f5914a03d2082c89d0a4103d615280e782920d42025c2031896280402f8c3f0a32144c28f851b16c6012c16f893319be131415e84dd05e61fd406b85ff159e04ac20686fb0ded035e3fa82f31402311407286a10d2a2b0456e81050e59012e5b185130a32017c0258c4b159e023c61f87f51402113423885770c4e05141e980d7134a0ea407340d780be30fc3fa85130a32312c02584710c4e05141e98b63189205042bb8acf011e2804622812b08ee051c0af83ac811f200c226404b824a017c61f87f5011e312c50085190a262d8c2ae8c4501fe113426b8183009615dc5da8bb90c4e05141e980d70b2a2ac46878abf05ae039c07a8b8b113e228c0618361035103d60d58b1b16421bfa06bc5130a32113426d84d70cba06743f0404b80be312c61f87f51402012c2198b1b1642077a025cb6300be30fc62587f5024a1574622808f01fe144c28c844d09ae060c50080d70b4208ec2898519089a135c6258a010aba3114242805f0a3e146c5b1804b0cd203d43638999024208b44c38467051206741b443a1913e0dae3e7843881af017c5b1851b0a3e144c28c8c4b0aba03fc11d844d09ae280406b804b0cd203d42d086c70242261c44f84670265060e5008ac106c61a5442e868d0f2a0c8c1d0878c81ff30fc3fa85130a3e146c5b1855d188a30fc42c87410d2a0c8c1868851084603fc246412580be30fc6258a010a32144c28f851b16c617942b38c45050e1f2c24c40e7988608ec0a38a5302be03bc251836a811f023c02f8c3f0ac61fd46258a010a3e146c5b182df1266337c4a382bd056e137417980e700be30fc3fa8c4b1402157462280e51582049c3de8695029e060c3c4885f176a17ba073cacf0256103437b857b01ce2ae4376408f96c6023c6258acf0a26146428d805f089a200c61f87f5140204942388627028a0f4c24c8c43140218bc2308477825617e40a3447196c6312c56785130a32017c2268803187e1fd450087b103be2c842198668889b1ed462441258a26017c6258c49187e1fd45008519181612143ed8c45028a32540a083d308a6049455c8a94811f017c61f87f51896280428c8513011e0f4c219814516362c8431381de811f158c625855d188a2804242808f06c72b04395419d9892156c2a885190a2632542298c4309fa136c22f83630cb9035e624855b0aa2117422680950b92136c1b1865c811f1574622855b0aa2017c61f87f51896280428c85130a3e146c42c808f0c4e05140d58b1b16420df42c087f50f7a03743c5408f987e21642ad85510aba1fd428c85130a3e146c5b185a10b02188c624814501fe117422688530b92135c26d84d905e6116c23b80d7088a0c342388955033a023a311c1ab16362c840ef4581987e31143fa8b630b021a843a0862305e60af42eb82c3059a1a4a311cc3f10b21fd45b186950e820c8c42882bd0fae0b0c166827104fa1a4a2b1cc4b1402017c61f85190a26147c28d8b63159e17942b384c5188a0a1c4d28af7020612621f9cac515720fca206c1bd028e1a242064499988a2b042d98498898b0b7c499862c893331144d28ac10d0219e43ca868b02fa11a44fd83ea890b302c4e1862287b3428426240e5853a158c36384988187026c380408d933a0cb2025cc3f0fea11b411e8a5d14c219e4219874d0eae2d345a787ab0186315c179895d0cf9007e2ea87c30f92113c072801f011a0f64022804b090918d6531863490071f2c5848af4891b1b042464433987e217433c8372824b310c61f851316662c8c21984370cf621641c4823b077a089c0af8147024a2674244cb0709111de673e87788fbf11c422a84488b833e746228c431f0e0ffc2e047c38baa2a7422347b9953a1d323d7c9a501e1017e02f8c488ef311fc3bc478f8baa2a74224478587d2180a14ec29d188912663728a0309311e0e101862c8b5f0c9420485ae8ef30ce42fe82088c273e746228f911f4a184a2f1cac3083509de13b827284a71b1c2f1422b88b6094c127411f823e08aa37ec86710de051a350cc450ac603f435a467792b6158a16cc70b01a6242c16c8c4281773b8405d8ee28c0b0dbc2f586890bef33bc3c745b58dde15d655c8a948ac7311456086950f0a03b414ec361053903561b787508187030c06a884e80bf017c101454f82be051a0aac155087d14be0a18626872b302c4e186a080bf017c302851f0a360b2415b435988aa023a16cc17d008604e214ecc450d2a2b041ac85e682731f0c3a8405f9896280462582d9177a017c10885a080bf312c16c8bbd16c6017c14e81390d8600042978b39072914be62582d9177a2b3c0ef4395988a26942d087d90e210a7602f8c4518962b3c16c8bbd0a32144c28f8b630fb62b044d28b390b42104c3ec84870ef21c4414e839480bf312c16c8bbd00be04e428d851f0c0a0b1428c85130ac617fc2978c4b05b2153a02fc6c3000214642898acf0e160bec2d081df0e222ce433b842300bd153e5678bbd0a32144c28f8b630fb62ce42d083950e2219dc62180950df90e5600089a30aea1b0a16cc2031896280416c429d8a32147c32881838aba311406e855f0d2a1c2c5b186c300022b0414e857b0dca) (ReplayFast.packedGroup 6 0x5ac1fb44979f7e19821e6c1810c550c767fe84bd06390f1e34a89610de90a3675b8ebf09561542145cffd202107e674781f91d21082e38b83cd078d028e146828b0c4901960518064830f135c7474137830e04da082c9330209056624b820b02b1083e272820e836306c410744f989ca13e2167c1b109f10806167820083c30b3c0f045098fc61422349c7e31fd119863f18fe6839307243f340c981921f9a0eecf0503b90fc674d87e4837f06fc1f845e78bce312a08fc11f188917ee37785fa8b3b1c442ce45ed8bda312a09bc205026d0e5650383948187027c06141f583ea31120f4c61b03d1128604d84a08c8302ac33043df840619020d9c3df0365163e7fd858e863b4044806831c8d1b1ff484a468ba0223fbc7fd452d830214b215ac2b5212519f657f90948cef0d54138435988be0d62334ceeb095d199e3e88286878f0f1c1aa46639fde3fda149c95b052519763e886ee8c0b02cc302465585921dca038cc45134a01c2327cfe51fde3fda317cfef1ff503be08580ee89071b7c241462d84061b5a2fbc86d03490dc61b785f706e10b6629c82d88c4725a42f144b194c6120219cc3390955039605a80e487bf0f7c19b84b08c272b1422245ed97f22ee40ef45e78e221d622d7c3e307ba16ba2e0cc4506c217022daca9d0e1216d22f2c9a315a203c22eec6e50615170662289a503e907be0f787e48b770f9c26245959f7a1fa220bc699082d163661f82d1030e1eea21cc5c1087115364b0854c8ae315c40d943d7a126425418f85110a1e0f5a08fc99b023e2bda2c1cde51cd630fc6fc863104111606188908a879727cc1e581b307ea15c620484b08acb3e1c6218c451f3a0ffc07f45639f623ecc39f87f2897f1fa425f86548ab73e94262424585de09122a2cc49028615142e4845c8aa30cdc775454d8f9e1ad2094cc3f007e199a08fc129023d148656d828904a606ba1f0cc3f0a8e0f8228dcf0303b91466621803f01ad13f674c87e489b7151c62444d9830e056a09bc1370ca1135e1848e90898b3eec3f4449998960a241be43c7878e1c5a246c3f7067112167f18ff6818b031432742b5856a425223bc3391d8111c610184a888130ce425642a988120aa21cdc0f90735119e256867288cb3eec21cc7e91fc5108e30987e887f307cc19143f59d1e3a440fb815f0df90f862f68c3e87b33fdc35741cf9dfe073a1e9cc4b159e302c2d2837c86930d246214397872e312a1d6c39702f90e7e2e48c54872f17bc5da81de84fb080c2e2827d09510e2e62186b886d317043f44349871a31b41c5433587f206ca191c10b0d750c760ff82210a7219ac16cc58d09690ad6287851102690a7606e85dc852f0ffc7c24293988a0a7434a8ac10e3905a6232816882e72b3c606866281ff12cc1fa40ef8d6203c2072c0af04761b7c18e40d7988611841c240998a5e3122048cc4b177a1b72047c4490ad101c61b087d880bf261c2934045856a01c415b401f9896007c3838044808f06bc1be4045803e1c2c28f851b061a017c61f80450abe1fd42ae8c4516c60c8c42e8859008d012e622869519e62b0402587030bcd012e36f8786808f15746228a0106c5011610180450a36007c38587070b2d011628d851f00be007c5b18c3f159e1fd438587030e0e1c1410182b505e62804095840d0b66298c3b78333066a04ca00fcc4b159e0114101801f05be017c61f80450abe2d8c2ae80e51896147c28d84dd01ae0af200fc51300be30fc02585d50d82147c54e80e50a361bec0be855f0aba311434a855b004e0e341c28b63003e2b0407f836f13e62664234404581ca146c04782df0f06012c7c380e51dee017c734817f01921f9c61f808f127a3adc76187491bca076c0b987e51d7e0a4c78181dd0c1a0a5c23c81b109f21ce470782df0a2617541c68091153a40646218027070a1b0428f851b16c639f420883f7067212ac022851f0ef501166fc820307c20af415b8eed0132038477f8045039e011c7c7834907b63eac2b887e309fe0e7c1da83ff0a123e742e080bb0fd212c47f481b309660fd47f28ffd0a463e1c61f84111c1e39f475b8de51cd20f8425881b309660fd483f8fef07f63fdc808900d0db21ab411183112116150c86980ef043e12dc7ec40f584360fec10f40efa0fe41d4398908707b1023e6258a01011e144c02f8c3f18962d8c077408f80962a7428985d5071a017c61f86c11896146428d8b630c5e0e5c50c878f01a605f4047812b06dd03966258acf00be30fc4998c4b181a03942ae8c4505b2282c50480f50c7d0b660728c4b181a017c61f855f0db6156c2ae89330096144c2ea838d01222a746218027070a1b0428d801f01fe0b64101855f0aba31142ad8c3f0ffe147c28d8b6301ba0da43ef8419158a0b3436787170bae1acc32e86eb0fae1a3411d8a5485b318fc452867681cb017c61f8c4b0096144c2ea838d153a009c1c286c10a3603942b2856705b2286400f42d980be30fc625893301ca159c2898b6301df311414389a50932040c57b40e580be30fc4998c4b181a039402f8c3f12661ffc6258c0d00962a7428985d5071a33a428d8b630c5e0e5c50c878f0c7e256c16c81bd06de04aa072c0ef0c7e256c45280e481df31140258a9d0a2617541c6805f187e1b0462585190a3e146c5b1836905de2804562854d011e)) (q (ReplayFast.packedGroup 6 0x117404c814503560a7c16b40838e4e034c35387970f32311c5da87f5053e020a049caff15e9020e2c987908013038406f80090ac23122004cb6301a6037453e80750e4e37e406f80e10d36312c5478a8b088610ac004840f1891002635383c90aee41fc6f282250c6205d4064800b15aa270c6228c4307fe3e747c389cb139a429c2138b4d20d6101c10885a50e220a947668eb71dee0cdc76184d51db20b3c77785070a3618347d48fbf0a1204b476690d320d631245a78b4d069a1e4c3ca831f0c622b546228c430cf6207441386c101060e1c7488e69038e130c25c8c471fb212041dd83b9076e13f4264839706aa1a0c0a48009049e073c2b284230d9e3f9412d831d0126400a096c74d103620947488e6909fa1324187812c884f2b543fa879087932b540ef428d8776155a096c6a70f2a1e4c18f89c31f0e272c4e6840703be169438882a5051a3bdc0ee8149039e18342b284231f1e3f941ed8509025a2ee4623412da1a617bc1cb812d1fb61b4a1a0c77907910c9e113825d988a097463883b080eb01d44e18c45188e1b1c624843d0dde310c0a786c306520c841a0832680eb037c0708075081e3122174c947084d01d636289c301a610ac3938c470d8e1bbc0a786c30d8e1bbc56a8c45031e2a3c53e8a8b03be01d46218ad50aee312424a869d16c6080c1a6838d004e1b041da835508e2100c16f812105d11b1636289cb139a04cc12b8c4a8da7401418e46b985be24cc15d464d981a1932333cb6b0ccd1a8e84d90d30f091a3630d86b8827f09e409f406d804a01b21b5c7cf06d6205442941398922186c09c45a38f8a168a038cc4516c201c2222cacf0889196e098864b00b60792315c9a713aa0e9a301c6eb045d14de86983110d4614da190c33f06411236606863e888b302c5b089c30bbd0ff66228ac506b631c412e41938406064c09d815687a313f420881ee879339f461f8e6908221232193cad316c60c9a1dfca550c06294a105c27904f6082c1e483d102690bf61df871684eb057417e827486bf31240a1835e86ff04c432586d282ab3afc3218edb07f900de09a835502a900ce019803708890d661bf83588c531a34849460795821b7c52d4573810a196a18ec6610a2a0c720fbc1f7082230fa2a1cc4b113a101a29dc89d080d134e6258c0b141e0dda018cc3f05b600c2233c6c3042e1d72120c2ef042e15fa102c2cb040618a20a4ceb71d9a0cdc23341398a6a180206dc013002a005c02940d9958a11d42bd40c1831214ec294402d989600b42698a01029101ee0a08501089500b601683df189215cc6688c4315aa312c50084d303be3f64835871d114e229438389330242181c7c380db066e3b34248849d093637940ed8eb721a60bb430d862b1cd21bfc341807b134a070c1b18b6102062bda03dcde503b608940648ec31db23bbc268847909f20ffc0ee860d0a060c64500856719a216d424d849d0d86186c0cc83fb1fde124483f81210c623e747d48fbf0cc23fec2a1900d1fee3f8c26e8f8f095e12b42648df900ba11d41b68205018201ec1a2832d06f60234514813901b205843cd840f048204322a1c3fb0a2a40440ff85428e3b134c2b98ad506f9181e62183d7063e0d1401345739892159c62185330e5514c61a780488767015423783b285c3256c2b941698a62181c17081688cb7050c32d4659989608fc1be457593fa15d2034c06908b901ee060807b074d19064d389dd074d184e18c850a8b0f1b1c35343c389ee41fa173c3b907d5028e1da83bb01450a661aa83c30e2d0a3e7708ee3053202ec14783c30cb10a46173858681470a440514603934e0d6a269cc0d189508164d389a5017d023611d808d028d0526625888f177a0742024c355009204d2097c205025d042649984d28123312c44e81d0805b1c746258a010c062b5404883370c6e3b341ef8de503b608940648eb71d863b647778c4909220df445388a50016135483584b9212641fc24e8c431fb20ca41ff83fb1fde434c318861b0d8614b473485b50dfe406434181dd041e184c62183df0e3a31246258a010c062b54248837d0332186c194849d0d8614b438389330242071c0a4805b005a0a9433d865f13460ccc5918b2b021208ea309c641134a184a320cf9d0a0e0c6428583e50c82186c23a836d06ea0302320cdf9099212b425786f11f523efc3308ffb2022150c8068ff71fc613747c38f8e8c07310c6248cb90ace1caa2a1c2210cd6422c2a1909f0c060fa484d85b5210e40643be46138c820d42120c241006e00cc309472b8332186c294471d981a312a371c5bd0e8a1a02120c6eb01420904113813500aa1c02175c055067509de1758276852b312c44786e285030a043124291852a0a4409a443f8cea05f2024c08b009107c60f8843e8e03269c4d281768dff127c20884fc8dfb08fc32f434f84f20d3a33ec67d21250d3e0a0834e8def303462546f59dd60772376c1a30989156e7df850889bb31147ce83ff0ab50b765a482dd101a06ba100c2c9041a13720b4c5c902d1075610081d48c7729546878a528c0b31144d28ac10c7502c605886048dbb403411046bb85da195235cc18d0af11ad63788fa889631b3425842158faa17420f0c1e1042918ae361852c87973e1c62184c50b2a3ec47d983cb09651546431886518ad1396687863489af) (q (ReplayFast.packedGroup 6 0xb664a9896918ad0ace3a284268553303448d88a7114a0aba0e0ceb7066e0cd2060c0d3018101ae2088c3e80cf019c03581c0840b081462540799f3a1bc47d484ff0c320c643308ffb0a460f9429c90110db219ac845909f07c60c940f082a907ba426c84390730d5a403403c8ff6853701846244279981a312a066c0cd08d5077662282270ada0bac1c040b78d9a02da0bac56f02d9054662588a50e9d027662588a709a501e67c78078812f257c5af85e280f313747f1406180c2312a037c27902a1018606f82a10e4a0aac159806f01c2034c06e831300c228046234061881e158460683771236229445382af1f3a31146f281db044a03240058df90c6205d41e88ec508f22b542a18643040a3b3434181dd041e12d42bb890b2032434c83f90a718863e1c30683ff1f52141c7df850900c20d1418b8c471fb20fec330906b0a2a0f9416c866b0db218bc8084061881e30341bb891b114a229c1578ad5040a12d403c8ac5089e018203cc561081e303456a8205096a15dc1bb89150af60c5c6f281db044a03246fc863102ea0f4476285430c863b3434181dd1f0e1834621800b08f2083c80c90d320fe429c6228f9d07fe3ea42838fbf0a123fbc62383fb20d6142c1f282d90cd61b648088ffb0cc23f62030c57700f204c40308249009e0a6c04b809d07dd0c5e84981ed0976013a189c06f01c2103c6068ad50e9e229445386ef03250abe1b0834083f7050c01241eb82821c820d4cc45064d04a661f81430251064e404815796c62cfa0a6c1af167d04ee1a68533168d01be0378c4681c714cc00f8528816f1e4c5318482816702dc05980b9011901be0698de503b6089425180dd1bf218c40ba83d101923b14625806f187e04143218e6904123b343d081dd03de0cdc75b84ad095e1bc420880e101be038c5b18c4b01a601bc61f89330e4a1ffc6068001062e19d40be87970f32280425a862317722ed411640e38262064c73e83351f220f6c4ad81eb055e0aac0d487d706261a54211869312661c9409087ff06b20d4c0058479041e3eac27f85090a2a311409d8b63159e406486982b318861594317864f2022403436c86ad04461004853875f003e174415782ab0542034c1b780e3065e0ca465c86c308b6055c3eb814d10122d8c3448853028e057c3668227026a0e0c499848083d7034c6f281db044a128c06e8df90c6205d41e880c91d8a312c0378c3f020a190c73482091d9a1e840ee81ef066e3adc25684af0de224cc392848d114a229c0058479041e303406f80e120320acc15782ab08861b0c0008351188a3e746218f8707fe3ea42838f8f1fde3f6430c84dd07f60c64330862f1fc6142c8088ff70db2403411186ad0a6e429c3af85130bfd01be0378c42838b1c7c124403d807a07aa037c5471896050c06f80e1055e0aac15084c30aee2ef4313804f08820cbc194806f00da04c409a87ff0f7e055c01e87d7038a256c0fd84b08987312c5008c0d096b312c56781de8947312c0698725140e303c25144b196c6214a251ca9d1572030454a448189460c3c2ab4443827619421afcc4906520d7a21bc68910ba08da215ca01188d109e2de854f03ed0fb63fa8acf16c62d1a12fc7f504bd0f2656287ec872f062c2bc43858262103c3df426d8dd61ba413643818c3a04d21accb63037905be343816e868f173c21b4341959e2d8459f420583be341c20340bd8dd202f2062c2051942031218ec6e114c6280427286c8863717d4314430f8eaa010e0218c428617312c1428376860f076c1a042098992082461f407b989216ac65c807a85c315a40e38384832b065462542d785be24c415b41c983923a3c064817f1cd639a46518e908537311c50283ec851b0e041ac4075995601d2115c9fd0b69088605485a2843b02ac37e41ef911e1932038c09b00e101ee03d8c4883a31c1c17041ab8962311a0b9ca0102e5053e18d8c4a825f12740974149958a190209bc9650bc504b605380ad18960d1a00bc017002607da076c01d003207da036c44100da0702011c3b100460e9a060cc4313962734623812d1896002461f8a8f14fa2a2c2218c490286053c07690a7166608ac0e8814b0356030410882a5003e066c0e386c304de15dc03a40ed9886002461f8c490a8e27346258a8f151608748358c491fb20024735817f0192002c6f281db03de3b1423c812d1d6e05547c384f913863e746218c4507fe141c18c89cb139a311c8698c4b187e2a1421e84430e4e06ac15285a501da3bdc76680dd0a361a0c2c1860d039e05247d486190846159418586611fc612f418387950f263ff48098221063e148c0ff866b0a7e12d484f908b20fe0c8409b86c2843b06bc10e81d0829f312c3638133035e053c361822b8a8e0876194809903bd07464e689cb0266053c36141ab8856002461f89c3188a31240a28c430a8e2a3c54581d10aee14bc197835508e10516621803d051904b60968c4b151e2a2c44b8376825b312c54589cd13961c4436540658e2a036c03280528127312c14482a2810714ec625400998962b3c5458a8f0012077a03ac29b054e08aa004c57718922a2c53e8a8f00ea00245b189c3188a310c54284430e4e034c06f821d0d4e1e640418b23167a14cc6238bb9176a04b419486c3033e04ec2ff845b053e11043eb80930bdd04b65da8bb90aee) (ReplayFast.packedGroup 6 0x18be10186d68623185c188862e867316ac19c85fd04111a7e10f824c8d3b3e1c0e540fb81f631120ebc7f1114a229c686891f03ae030c0d7451d88f23fdc1f284d10db2183426081d502320f8c84f851d20e61abc1264595896e0f94357821f0a8241cc39885948bbb311434a8acf16d609544d28ac10b8211a42ee811b06dd1a16451828913421a120bcc2c902f11a1611f8b6f058d04b634e812d0136271c342469d84aa0c2a34dcc0d06ed13ae3ea8b6f0d2a258414143db844a0f6a240c60d0d450a06275848082db11cc308816c83e3189414081f08a7f41cc29f46938e1e0f722afc71307b908e62af80d30d260bb411c46618a8213040f08661023114fe30b85c30a7d1a4e6258acf0abe311c6258a01177a1e940698c9f06251a466258a0f18162b3c102466f898219ba343c11903a91a0e85383e28cf725444b28c568cc30934330463795aa18da321c515051607fc321462f898218ba337c53f03a916de28a828b0c3d0be656085b705f1186683983110a3a170c26086188b1f163c08c466b8a82183416a907e8cc31abc1f190730b85195e839851c8ca33e1c25d464d933e172a321c5390db21304320c1910c5f075484f853e8c4f166430fc3e50db2187629c81910982427c30cc1e10a7f0f8c08c4213a01a084a265c4cb21390c46188853e8c2f0c44846460d8cd614fa28ec66b211913467fe901288f33fec28e400b801611e2263c4d108f1130686984c08783434c2634119a1a61faa05cc119189102d605c80b485330f0414c40bd8136027c05e444b88963122104c209093f076c24f455f989605cc623411f8922157c2fa40cd819a047c0a3460785da09c22ffcab30f3917ee4cf89ec8b7b02843d1431b86361e9c2de45f58a661caa140c281044d13fe62182b503da0d140a244cf89ca133c27f40d7807e151c19480d689673e447d284b28be3007400d838e8bc7004c00a838e8bc33e1c2d744b1982208aa19cc3390b5511de2588fe283873b3423b4103934a2d8457b8103038500ee62183bb0075001e439879711fa001a2d7cf8f0ba10fc65b083f088ef11dc2d745d988ee0ce22e8c4d30add0c0e41383028b9f0a6c77b41898a8e310a018cc3f0262062401845c594022eca2b8cecd066e15c22dec5f5063e1eb43144503892e185c28145b58dda3f8a2d7ced50b570cdc3bf45238966310a211cf911f3a108c7d28fe309fe3ff429181ff07f640422d1c437011910f621e901888372d7c20d45958b8616ba056cf9107cd02ae05580ad0b81161e31884ac8b070afc65082ba87530ea43d14025987e14d401245638ac6310c1ff8c44871f0e3c62144f18ab6133c2784579988604d4113803a87b7076c1ed8e6a8077118401d456f892e140c267c4cf1f4915a636c900d0d5a14da2a7c7a30dd6293a0fdcc3f059207ea25fcc43076a12fa2a1c18d05920b021c4cc43076a0cbc1c4453b8e0e17e208cc27b06ba04621cfc5c5073d13f6624849108990fc61b085de84330cbc1a441db83b613f41f8821907ed00ee01d8556898724ec62b446b86721dfc19b417f82fe130c1128e691bf2379416d846a8a5f37e4318847e878b060435d42fd85360b0214cc299078a0d5214cc2fd0531102e20585ce895712ac32140579582015a289c3f70811112e2208cb90895142676683371daa1bd20b5c16b09fa0fc410c84d6889f134422741b1801612ac23c86430361140e7e0866089ff3f0434944f19f821422272cfbf0d251006378840089a71bc47d544bb8c1a10020e4c1c91d8503260648ec289570324762400b8192002a104c209095512b610484ac893f082476041db83b6127a112c1db044905ae0b5849e816b02d4269438187023112084c7f90211101e2038c4a82b71a640ad43bf8c760efa12acad904a908860568220843b12ec62540a7814e087226ac7631895041e34b82f3020e1e22129ca0b04a50ba65a78bfd15420ba204bcc09012d01c604f807089a7173c3e08834889f11e42274265916e22cc13241b18a3606c2227c44f0361073656a81cc8993267c2ec44a1938e1282261c16b0449128634884a085d73b3419b82ea897f0cbc1f544bb981a2b3c2a144b9934a2962243c577029d11f6567866e84ab1f4432b40cb84aa1f4442980cb06450c06230844882eb0c0423e8174815f02d40578722880b2d34202438583120e12043c08708b905b62f0816c8663006c00982cb06aa022c1018402800f24ec003428593fe0cc210ec0ad050a0872066c0cd090d12ce26e84bf098912c62628595099e12ca129c8a304a505be338816e82b7085c0ad8130821322944ad8108895f186c37d44078512101a251c5f10ea512360f0861f03a9120e13f80b7030d12062788268852f3e7462284010a0e0a5c30643c187820bf2073cadb035e2b740734241872e0902063c461018d0e461c8846d038e0262235c18104b1116e30d86f287b739f420883da889f055428d413d94c6181a033cc3f027a019c1274307860e12b2221cad5029d109e0118134880313fc28184cf1f510fde0ed83f687df0cf405d41cf8e76073a1eec9fd0d3d0f6e74284fc87a3424c25c8c4886a32a743878586866b273425042e392a60b8a193c859046d0c5e17282f118a90c4e10182cb0575046608c83548107312c6068082817b029c4b085fb157202f2175ced91ddd))))) (q (q (q (ReplayFast.packedGroup 6 0x12d429b8577042612a4027848304350c760c9807883470bbc101801900361aa464c83a88327302c567809d0326054437740799bca39ac61f8eb707b63afc11280c902aa1424005820f0802429c01b80791dee18b46fc86310d5a3e442698255063a311c80c8c431402312416a8e6b066e3b3475b8e7d1fb215bc30c8fe309ba148c4d28ac1034604f42d685a70d010c7661f8ef70c5a37e46218c47006e0ffc7f78acf20fe18c480c83371d9a429c75b8de507f62804285812b063a3f621a9c2b50c4d0c7683583e51cd630fc6248e7d0ade166430f86d9212642540c8850f0cc20fd42da8ff680f33adc6f283db1d7e089406481550a12002c107840100f2312416a9019188e3f6418c8a01181a429c567837703263e1c45388a506c216bc1b483119fc6186203ccde5044a3adc06483db02aa002c75f8509041e00dc83f8fef188e30fc16482031f0e310c5678c0d203231240a190a720d60fec500837d090e247c154890b1fb2013c27f8078860f3794297429380122a445b187f51042209c412857f0f720bcc363865d10a507ce8358c471fb217847f1847907ca1fd4853906b18923fdc26886d90c1a2d8c0f981bd09820d4c0f086af0a7d09562ad84f107fe1852023c253008d00de01b8c4a840f10242fe83ca80cf0a6c1648416806b37e43188306804b1bdc3214005989214cc0dd8035008600941af820700ce013c1278249026a063c002832f06de11441b387e0831330fc73484110a2502ae33e831b0c52074c55189f51562058a01bc0ab188a00dc5b5895b0e0e09543508c49188a2dac34a87610e0e303431f81d105be30fc0c4831115ba0a4a188cc4903a230fc0a183110aee1072188c20303a2312402781eb18860e0c3b242558bba02ae56780ab006e30346228c470ab227044e382a514020dda061cfe30c8502ae6228c47006e07a461f8255123e030c05582a484ab28046068376848b280434a8b6f134a0f3c09e81468343186c0d080e1061903fe101861b031a05e40cd869501be0384179840f1096038c3eb8329070900de623803704a60c7201bcc45189203fc01b862106ca09147ec8de51dee311c1ca901920d6311450082d5044a3adc06483db02aa146c75f8ecd1daa0cdc3bf85e10406050c16490a7089e194418c8f9b096a26946218f870aee04f47c7804f0b8e3e942628fe30621091601b83651912095440782450bb9095607f80370c4231141a089c71382095417c43d58c4213344518685113e20341574201938608021b2cc47187e31145b587f50d2a17341e7846886233fbc28e406b897a134436c83fb0a2a1abc03542ffa0e60c42035c3e50a6d00de77b8eb71bca0f6c75f8e7d00d618c401b82ff0c623bdc75b8de507b63afc73e841108d611fc6fc862c85ff39ac1fb83390c5a37e201bcfd91bca089475b80c907b6055477b851b089e194418c8c4701fe0bfc03583650c5a429c6fc90191cfa18c423f803707aa094c18e43d59cd637941128eb701920f6c0aa8ef70a36178462482d52032113c3288319188e3e6c3568c4309663f8c30c40378bc2429c62480371fc6312416a8618863b31145b5854d06c2258418e87dc86cb01ac31685dc80d70bfc80c80ff214e379477b8fd9188e30fc73483651d6e0f6c75f84111cfa0fdc23582250192113c0aa851b0ca20c646228c4905aa178462184eb00d63f8c30c40379f363e1c7c78fa518861fd46228b6b00d613144b08fb11f6617c42f187bd0cfe0f5443080190282140401b4365987e311425082550c0a270417c42ff988a0e546234201956a098c2af81ae81ff311c07f83951889067683f906b18923fbc1fd84790b29056e15a85b681ff312462380ff01ba06740ad85dc833b03fc06e86311bca3bdc7ec8c470bba39a461f80dd1bf206743ad8c44833b3b3419b82fe82b714d40c680df01c2103c30d815b0a52007c1948c4281ff3f6473e8de50c36080410181791cd20fdc77b8eb7187e10442b8833707b63afc7668ed50efe3e447cd8fa50a463f8c11280c902aa146c2f0819d159e41fc80c906b1892113c3288319188e31145008f871fde0fec4d2810308f23fdc2cc80ff07ca1b7435784b7032241cc10f85410b860c9207fcf9b188a03fc09e8562864b1cc41f48325091a0462100c19d159e1ebc622419d8c36379477b8fd9188e06746fc863104023b3419b820302f230fc73482ffa0320fec7f78c491d6e39f423f86a30ce60f6c75f8ed50efe3e447cd8fa50a46104434e8fe5097a1abc11280c902aa146c2f084d10db241ac83986170b860b542278651063214541f2860d096e1a7c2a4909b07d20c942468118840306741e38c44833b3124248861b033a3124248861b188e132461f818d059214d40a18529003e310c19483e10401067610182ff05de0d940ce82bb0342145c16182cd18861f7c2c484fd065204c405286b3046a08c422044c9988a2dac62384a10a9a094c5608361099204ca2eecacf188a095408185dd0e06170230cd06b18923fbc1fd850b0b323fdc1f286d90d5e1862234cc450d2a2b3c5b58a01134a2b0419684690bda0d8c14f89f903a51b0634a83cf06c51aee0d784068b0f0bcc35c43cb9bca161a0e5c631039501ae7cd8f871f1e3e9419b8ecd188a3adc25983cb00d615c2356c3371d9a3adc6f285870ce51a8e20485fd0959) (ReplayFast.packedGroup 6 0xbbc0cd40ef976a077a00bc017189502f616686248133042c06582330119020e2b883e680cf302c131822a805f302c5678b6307a62cfa012c4970a0617c42f180bb0efd005e01280170132311c00b8025005e019c5678082813302f462380479816098c115889f008d020e00b8c3f18160df42d28b630bbd019e6218c490286283c6058547188e019c0e6820101b618b41aa889d032a11c2033c0830c5900be5078c0b0bca2b3c23e8406804b311c6f282251d6e03241ed8155006e429c00b8025005e104462482d500163e1c27c90191d7e39f450080671dee026401b801701ba11d43c78a011bca089475b80c907b605548538025005e1fd45b18961086e05ec33f87810ee208ec2fc86b10f3902660ce851b08d60f1c25d8f8f12c20da426982551fde07ca033cc0d0db6194c041402f98920b546f282251d6e03240058f8709f2310c1ff9019066e30fc7358c471fb228040178df9078e18c47ce82090a0e1bd418c879f092e18647f183690efe087477b402f9402151c164814304061f1c3168c0d113a024431b819501320924194802f00cd009662380250fea005c5b18acf042a1f542f28a010bda2584129840d05c61c6c42980b7093204cc144885f11ee30041d0836b18ae205c55180f2804b37941128eb701920f6c0aa800b1f0e13e401b8c4307fe005c56787af1f3a141c3ea8b630bca41fc80c90a720d6312475f8e7d187e39ac0a182c90a8e0fdc6238fd907f6280418c821d1dee18b428d8df90f3e18c44b08253092e0ce407c836901de214c7f1815f0706056a00bcc471d6e37941ed8ebf1d9a3b5419b80250efe3bdc0c98a011d6e37941ed8ebf1d9a3b5419b80250efe080c01b85cf1dee19a46248e7d002e104420483f7060e39a41b682c90baa050c4998c0d159e2d8c1bb8303090e247c0e24017806e310c50082031d9a3adc73e8de5187e39ac0a182c90a8e0fdc20482071d1e005c2d685a71bf208ec1b684190baa069c1c481f70f66013c0c7857708860e420a6ce7d031100d66f28034818737946fc81ca804b009462340798a2a1abc1f282fe804b00dc75b8de507b63afc11280c902aa1424005820f08023e1c7c784d304aa009403c80c3029a00dc62183ff1f0e3bdc2088eb71cfa06742b883e7098a133c2b28fe51fb241ac1fd8515051607fc6058c49214e12f436e853704263fbc25b40c3806e3adc6f283db1d7e089406481550a123e1c7c784d318860ffc0128ef700f2104473e819d0ae20f9c26284cf1fb200dc62183ff1f0e3e3c0128ef700f2104475b8e7d033a15c41f384c51fc6379475b8037214e0f6c75f8225019205542848f870016083c2008f8f09a60954061901918920b5430c414d98161fd45b589c3156a1994349814c833b37941fb83070c5a39a2061cacf140217b45b183fb006e3adc6f283db1d7e089406481550a12002c10784011f0e3e3c2698255004a080c77b80790fea1044853906b1cfa030c6058445153a06b43c884b5080a0da45488009150a0a4c5da84cf1cd214541fb85710aca3f9414581ff033a24ec35c82f305de17ac2bd81bd083608ec2068c570bde046c0b1419da0fe0fec8358fd9097a1b7430e855502420c7a061d07f07f600dc75b8de507b63afc11280c902aa1424005820f08023e1c7c784d304aa009477b80790822429c8358c491cfa40640ce9019159e28042f68b6320fe0fec01b8eb71bca0f6c75f822501920554284800b041e10047c38f8f09a6095462183ff004a3bdc03c87f50822429c8358e7d134a030c80c8037188641fc1fd8eb71bca0f6c75f822501920554284800b041e10047c38f8f09a609541ff80251dee01e420890a720d6312473e862f1cd20fdc7ec85710b5e0f9c28a84c507ca3f8c14586d9032219847f78ff681870c1c34a8ac1053e04f42b885cd07ce131426785150186187c7f78598833b0da4267851507ca070480c907f1dee41ac3168e6907ee3f642b88fe30aca0a2c32786d9032206720e0c3070ae215947f2864f05161b740c88660818702ac18f4025988e064c7ec8eb71bca0f6c75f8225019205542848f871f1e134c01b8079004a002c107840104aa030c1b484cf2032312416a90a71fc61862061ca01181a075c1bb4025988e00dc03c8e7d1bca0094734907f181a3e1c7c78eb707b63afc11280c902aa1424269800b041e100412a8acf03264064621893308223b34853906b07f60df448f81d706d2133c0e88631024207046fc836d068a3f6418f80c283a3406460690a720d631241fd837d0a2a075c1f285651fca193c1458568804b311c0c9802500f23adc6f283db1d7e089406481550a12002c107840105690426606810903a2229c25842b59f0e3f6418c85af1fb2406462482d5214e0ad40eb836906210ad65008c0d06ed009662380371d6e37941ed8ebf044a03240aa85090016083c2008079181a3e1c7c784d304aa2d8c567819320320c0c83f8c49028624cc853906b07f628041be84870422247c0eb8369099e0b24124804f1fb2063c7f1874d004a17540a282b480f3311c1fd8c3f063a0b241018ef7189201e45078c0b1cfa379473581431d6e0f6c75f822501920554284800b041e100419b8ecd214e41ac01b8c431f0e0ffc7c78fd909a615bc18c85150c620e547ce83690c5a3f8c6fc828b0d5a07fc2b284bd0dba)) (q (ReplayFast.packedGroup 6 0x156c24b8203066e0b24624814320d63adc50083fb096a15dc254804f04fe02dc0c381ed0812190c334843880f707f4197838a805f001430d862107da2d3c56787f5080a310c5b1907f0042406462390a71f0e37941128eb7001603241ed815509f200dc1ff8f9d0a0e3afc50083fb0186188c0778ecd0a1217bc19b8ed50f3e156c7ec8497005e053401a8827104a20840be87710eea08da017c66906d241ac28a83e5188631247f1864300f6424c84a8565160e19cc77b895b0e0e24cc206805102fa0d141dd80430aad00860658c47140e001421484350c36188401b8c431892080c04c80f50c422b3c5b18429086a1fd41f685df080a00bc5428b4f0fea281c56780ef16c62a743848c43096a188c2f783510d4e08ac51487d106860b8c2c98163077a09841c683870762041c197802109e613d433b40f5987e051407a8577096903d61648c49028612a402781eb0172139c1c040cb988e281c0028037019630fc62484291886051404c82030c12184431084b50aee12a405180d986aa0cbc1c640cb988e00143108a070c362b3c07787f507da10145a78a9d0e1217e43fa8acf16c6188c2f7835104561f440658ce1024a2142061c3ed0fea2d8c4b085e50faa1c6c1448853061620640f340c1989230fc2a382ad05621db2055cc49187e151c0ef837d0aee228c44f86450ed9014e06d8c4906ba1be402940a98cc601e204cc547069a097c61f400b8192002a049cc430a660cbc1da838c80c708fc031809280f741ac624828b097a01d636c86af032241cc2a085c30cdd019e7c785991f4a1b64262848500f1015e26081d51fde163a026c2530125007e054889f054500160028c4a802f1dbc121839c800b001401b8017009a007c4b087f50aba311c5008b63016610dc2c88359081a1a5c39181490c69011e023809f00cd0136567801f000a311c0268a9d0e1217e45038203002e312424887f516c6302c2ba80c1015602340c18358809b311c50083fb20323f6475b8de507b63afc11280c902aa1424005820f066e3b3476a8c49006e007c00b8005027205343348401063239a4101849105aa15748358c431f0e16bc3fa8b631fde11e42cc83e50db218340268ef712661c1c4ad848702420d6403d808d0476057c36f8227077d01367f78de507b63afc76a86691f0e3e3c6238a0107f610447ec8e7d0ce60f9c2918fe31fee1abc8398617213e0f040f0811907d2426c2a4821f096e159406189a501ba0cb452f8056803f2b3c00b8c47003e094c4b086e90faa001403a804d16c6298c3668793058e0a0c429871b13460a2409983a106d6205c3aa876f0d91007e002809901ba0a6c38585cf188e036483f906b1fb23adc6f283db1d7e089406481550a12002c10783371d9a3b543bf84010632311c1fd84111cfa06742b88f910ba214547c383e70a463f8c14581ff20321b640c885411892005c62187f516c63fbc7fb86af20e6421c2e183c103c204641f484cb043e12dc00f80ff0ac9036654e8009181615d202bca01134a04f402b8245081a1dac055c1210b0e10da04cc0ab01b2001462380ab153a1c242fc820305de1ae4090870915722a745008c0b0fea2d8c2ba89cd0d02060c04c40d9866e3adc6f283db1d7e3b3476a80350cd2089406481550a123e1c7c784d31fb216bc73e83071bf200146238a9d0e1217e4005820f09760c6401b8c4307fe080c31883fb20fe104400b906b1892302c3fa8109072a15d477b81791f3a0da459185711cd2007c10d8fe3084612f4109828b0dba41cc0c890870b86120418f84370b0e10ca055d06b20323f646f282251d6e03241ed815500163afc284820f1f0e12ec18c8c4707f60cdc7668ed5021600d433485af0a2a0f947c78e7d060e37e400b803718860ffc00282030c62280483f841118921fd45b185ed01b23bdc0bc85711cd20f9c06184c51fca193c14586dd0d5e06448398541210e170c1e081e102320fa484d84cb2126425407a8b0701563e7206ccb630fea1c1c4ad80f90256103406c878e821741ac80c8fd91bca089475b80c907b605540058ebf0a12083c7c384bb0632311c1fd83371d9a3b54002801703d2053433485af0a2a0f947c78e7d1cd20fdc621803708ea1e3c1ff8a0120fe104462487f516c617b407c8ef70ae23fbc09583e70b32131436c8fe303223fdc2a086af20e6421c2e183c1064a078410f8119096e0fa42b2909b01571a5456082450b9a0a7c05540f996c61fd44ad853b0256103203ac585165a018e4d182c680a30c6c2b583d6809b25843ea8b630fea1c6c11f83f8803f39a475b8e7d1f0e030a002c017189200dc61f8139002e312461f8535188e00dc002818d0592080c15c8655058a037c070840f0a5214ac00f8c431892037c070840f187e09f40a18329009a1b0c23780750b920c5a026cc4901be038420782f1187e14d40c68143059206ec0fd827d04060ca4146832f0d860e143d9807500c601342e4805108b1001600b8c4901f22b544ad8707187e050c623880916c6149450084870216310c164800481f305ec01b8c491012005c61f8b6301f2256c38385350286311c56780b1090e042c22e85a90476071c08d814701b206ac05b878f04fe0a84155824e8237267408d848882f72804623415b9fc615c42dd40f9987e005c079818d05920a6c20c40f38406) (q (ReplayFast.packedGroup 6 0x3afc284820f052e3b3476a833707fe41fc7ce906b0c42302c60690191dee1dfc35a855b1fde142c1f28fd90bc2166436c81910cc23fdc1b48fe280a3080c2b385f50c3600b424d804e808b089475b80c903b60554005820f052e0c6475f8ed51dee1dfc2f0836900d500e66258055159e311c1be889f007217941ce4039a0d6312c6228c3f00aa311c023901918860ffc7ce8de5044a3adc0648e6903b6041477b844f0a0e055428d80391f0e1e7c2ad83fb1fde142c1f2861b214e41fc02b8c451bca18c46258c3f000a312402a81051dee00e46218c47008e2b3c30d90a71f3a089475b80c91cd2076c0aa851b1f0e1e7c1ff844f0a0e156c7f78a01008a0da40318df908ea17b484990950a222d8c0788137134e014400981a880af14e426081d502320f8c84f81910db2166424b8fd8808b40641ff84e51fb201aa01ccc4b00aa2b3c623837d113e00e42f2839c80733794624906b000a41fc3188c4300aa312c61f8c45020a311c02383fb159e0df41018039214e3fbc1ff8f9d044a3adc0648e6903b63bdc227850702aa146c7c3879f0ab6142c80c804506d2018c6fc82f501ba0db435c8fd9068a048424b831f0c4d0116272806b1fb100e662283ff1f3a089475b80c91cd2076c77b844f0a0e055428d8f870f3e156c62585330ace17d40cc845b093a126c01c8df90d86018c0a9830d008a0da416682f700ae424c84a83a507a214341c540639d6e39a4104806280d741ac23c83e520fe31241268fe30b323fdc03a4055988a310c1ff8f9d1bca089475b80c91cd2076c6258c3f189218840828ef7089e141c0aa851b1816406475f907f20d6311c50083fb00aa3fbc0598fd900d60c64853850b07ca3e1c3cf84970b321b6430f81912126425428782b30cc23fdc7f1836908d6078c3ba87710eee16cc3ea83a280d70014385862103320c341764055988e0fec6258a01188a310c1ff8f9d1bca089475b80c91cd2076c61f80050c42041477b844f0a0e055428d8c0b203241fc835806b000601541dd8fef00f6429c7c3879f0ab6142c03f831f0c3e166424b8fd880ff18d405789a707f901ee6228567062a1c041e4406b988e0fec6258c4518860ffc7ce8de5044a3adc0648e6903b630fc6248621020a3bdc227850702aa146c5fc8c011816406483f906b00d6429c7f78f870f3e156c28580510c3e166424b8fd880a31ba433e8051127618a40e98ab30d9101ae6258c3f189200146228621020a310c2b385f50332127424d86c3061a0bb2019d06b1892006c1268352803b311462485470286001400e801b076a0cbc1c4803306921144021846f08e6175428287170495018e3bf8336809f04bc3618596809b018429640379d6e131429185f103ee15c2019cc49026a00cc305403584220dda019cc45044e04d403f825c8043311423a87c700661aac05f4005989600d46218063188e0fec5008fd91f0e37941128eb7001603241ed815509f23afc0028021189200dc310804d00d6142425d8319040639f473583f7072a406416481430c36429c16a83ff20d62b3c4d2802f06ee04f42bb82a9009e3bdc0c381c30ae23e3c2d783e7098a3f8c14586d9015101ae30d8621188e094c5b5854d06c20b744b086951402080c0558adb0a422c641ce816f02020d8a026c0050042188430d8063188e0132031c005006e0084310861b187e311c34a8b6b0fea1734560829f01222ee45da8acf068210144e981d30d6d00d67c38de5044a3adc00580c907b6055427c8ebf006e001401080350a1212ec7668ed518860ffc73e86210c36018c6238fd9072a0c6480c804d1cd60fdc1648c4902862b3c8538203066e41fc8358eb714020fec4d2812d005e04f415485771dee013c3bf81ed030e3e3c2d7815b0c85018e30d8acf0c422dbc61f85df0942270433382f8809b2b3c5b7869504be177c25087f5169e2d344128827104227043de885112d21f441ce863d075900d630d83d5188d00be50081de804300143108f871bca089475b800b01920f6c0aa84f9006e310c1ff8f9d0a0e3afc73e906b18921844304861b214e311c0109019005e018c61f8e6b07ee3f6418c8035006e310c0178063188e001430486110c42312461f85471402080c4b08b63096a15dc3b684a9101e028c2c8871b0d2e013413089a3158a172a01acecd0a120cdc76a879f092e01ac13e8ecd1886151c01b8eb7006a102406d8e8f1d2203b40fc81a300f604d2035c66906d23f8c03585650ce63bdc06085770123280425a4079818215dc0484063988e0fec50080630406001430d87f5005e008480c86090c22188401b8c43189237945b18acf07da12d409d85771fb201e40a182c9104e209425482490146063c1358463028a036203ccc4307fe3e747c38eb707b63afc11280c902aa14243cf8497001613e4283855b1d9a3b5419b8c4905aa186c853862120d6053433483691fc60a2c36c80791fde3fda031c0050c36311c3108a0112c21fd45b18acf080a1f542cf83590e36188c07785ed05c608ec0268c57134617fa02bd01907fe139428a83e50a72015a017c0212032311c002861b214e188401b8c431f0e37941128eb7001603241ed815509f20ffc7ce85071d7e39f483f802f187e39ac1fb8099000a311c31082530faa25845b18a010bca1f3403140999d9a142476a879f1fb2) (ReplayFast.packedGroup 6 0x172c101815d05da153c03380390c121c5c3018a4e807331240028c450012018c6238a01067a008c23a8ac5134e172c6218025187e080c176815d0a9e15b41c980671d6e379473481db1d7e089406481550a1237e4239846f008a17d485387f5007240647ec8043988e0fec75b83370122026201ccc3f0d722b1401c87090842155c021817d02120a7c3cc879702a608b40b386ce80c7311c6218c49001231140128005004611d403e90190ada37e47f785f5214e0fec6f282251d6e032473481db02aa3afc1ff82d51f3a41ac00580550a120cdc107829701221ad42ad8f87003a3f6202ac6311bf237941128eb7019239a40ed8155187e041477b851b00c6406462283ff1bca089406481db02aa002c10782971f3a1ad42ad8fef07f63f6402a40999fde311462183ff1bca089475b80c91cd2076c0aa800b041e0a5c7ce86b50ab6312400482d520d63e1c00e407d800a3114004856d004611cc0228c47188630fc0128a011892056454e8709008e10842ba8431086a2734190820305da1ae4032802b87760ed4176820302ba0d543d182710bae01ec20182c10056192a032cc4502ee155c02d8043026209ac0a5818f035e01f40ef86eb14520efa011cfef000a3114004856d188631242fa90a7188e00941fd8de5044a3adc0648e6903b605541ff82d51f3a41ac00586310046269c19e80150176010480c8203015e001405486110c12310c62280091d6e41ac62482d5188e0fec012856d0bea3fbc011833d002a02ec4d38041015609840328fd9015218443048c43188a002475b906b000a312416a8159188e0fec0128c3f0ada17d40228fef00460cf400a80bb134e0104055826101460cfc8538a011bca08940648e6903b605541ff8f9d020a172c77b87770ece113c28d85070632026483590190a160f941ff8c4905aa3e1c3cf84970b321b64052860d04ea13041e1864081330dfc325804310020962032c2f5188a00542b681a300ca05741c0835d0bae0262057cdf90412024437a86b5041e0a5c2ad8f87003a3f62055d0190c62429c6f28225019239a40ed8155188a0ffc7ce800b00ba37e410480911fb21bd435a820f052e156c7c3801c815300140048c47188631246228025008a008c4d3833d002a010480c80bb1fde15b42fa90a707f60564224845508be3f640548df900ba0bd4130837906f60dd436a844d00420d7426f810d02ea045c2c440a98c6237941128eb7019239a40ed8155188a310c1ff8c4900120b547ce906b0016082404886f50d6a083c14b855b1f0e0072020ca011572011c0ae820305da153a00ac013002a0772011c0050012311c62180250c623fbc622856d189217d485383fb1bca089475b80c91cd2076c0aa83ff05aa3e74835800b0e1a008c1d883a71bf20ed402d820901761bd4107829701221ad42ad8041014240647ec8f87003901066228c4307fe37941128eb7019239a40ed815500160014004856d00460ec41da80bb188e0094318870d1bf2082437a820f052e3e7462480910d6a156c7f785f5214e0fec16a906b012e31146218c47008a1e3c00280090ada0ec41da8023187e280462487091572011c2fc82ed02ba080c0b683550f461ae413886eb0242175c08e807b028e1ecc0b0804103b90286304861101460ed40ac804708760bb4190815d040604c43d1827100d602842eb8501013305040f84097a0323f6402a40919cd237943188209187e1dfc3348ef7095a04147664045800a3114004856d188631242fa90a7188e00941fd81591bca089475b80c91cd2076c0aa83ff05aa3e7483585cf01ba1b0c227851b1bf20c84283863100c610f47f78fd906323e1c00e4025988a310c1ff8f9d1bca089475b80c91cd2076c6248009181a3bdc227850702aa146c0028c47012218c46fc80630d6a156c1048c0b2032188416a80450922429c7ec80250c320da47f14045988a310c1ff8f9d1bca089475b80c91cd2076c6248009181a3bdc227850702aa146c0028c47012218c46fc80630d6a156c60590190c4215b416a85f5214e3f641b48045062102466228c0b0c42017423a870d06da09841bc837509de138c226407f8d8610bc190407b858602f203ac0410f4501ae2de813480cf13ec29e816480ab3e1c00ec5e100cd00260028c490012050c1648c430a8e060401e805518962b3c623837d005e08442bb84a9078a01341aa87070c12007202bc18100b603840744055800a00246258c0d0789011662283ff092e3f6201ccbb905d100266238c4b189200146228c3f159e28042f68c4300a2015401780ef06ee002438389330ffe025c20285ef02fa19d41528333144628a43534009801240646238fef188a310c6f282251d6e032473481db02aa3afc01c85091d9a0cdc6248005187e015402890a7008a3f62004cfef188e312c5008c49000a311461f805506ee310c01c8051214e0bb410183fb1bca089475b80c91cd2076c0aa800b1d7e142410782971d9a3b5419b83ff20fe3e748358709157203941ee8f870dc600244e689cb0f3e0a942ad8ef70a161dfc1b484e50b3207fc7ec8fe31fee1b740c885370a82084c26084b703aa159408c857107c6078c84f9093212a0c7c2878511000604841d481d904cd01566248005188a310c61f8039188e01448538c4b07f637941128eb7019239a40ed81550016)))) (q (q (ReplayFast.packedGroup 6 0x256c2bf4067927a048200acc4714be0054293401f9896027c00f4065a1421a0a031d09f0d0501767c884d280b7429c26040598ab6142a010c0211895005e3b4801680af024c1ab402f805e312a02acac3053d014e06b8c4280a3083c328404f85ae0342022c2fb188a0d84022404d988e1b440da84330479011e26c85470302015c1e6875d08ce06dc19080730fa5011662281f5133e002a021c2e108f5002e17d800a8083216c42f840a80731a6c62540378a6a124430040338c3605e2004cecd1bca37e424f8008803b2d8c3e5801d15d900ae5b58695158217ea011c3c51cf9007617d89a30b39005609181150659002e2f4813280133b540e74005980a188a001cc4b189200140048c430006311c08f800b140200ca005cc4700122b040028003001600e4176820308261bac140400b800a010c6f282251d6e002c7c38ef7059e00246238c49000a310c001811f072a4064064803700463b341758337078a146c73484bb03b63afc76a877f1f1e134c278802b0296037c0738c4904060bb40ae83fb15823fbc08f90a705aa41ac2098b6100821bac36f87f502a608bc13b8269091e04ec30886091fb209ec10584f70172171c033801d002a0ecc7cd402b9892001400180091886311c08f8037004612840154043987e0f12015c20305da05745608c49023e104c5678b6100821bac2ef864904d2270432584e100561eda011ca011582128412980230dd214843a18289030a04cc31d85c5075608845308a5d1772288c5148b4d04760dbc33d86790e96049c26140379bca089475b800b1f0e3bdc1678009188e31240028c430006047c1ca9019214e0b5406486211582280401c8ecd05d60cdc0ae82ed078a080c28d8e690976076c75f8ed50efe3e3c26984f11fb216bc30c8fe3082612e402086eb082a18e411780dd04f6078c04180368083104c375822f04d208d411884e1089500e662387ef001100ce60682a906ed00ae5678b6105f21fec09d4003801200146248c47000600ac1e2804d05521332015c00500060f1401c8c48800700245b08acf188e310c0028c49187e000c56089a51402040c09e802b019a01442ef402b93822d845678ac1134a28041438103027a0ddc01780fd06c20e7436386e50b36296c3ca8a230d4d000e7c38de5044a3adc00580c900560bac27c8e6903b63afc28484bb1d9a3b540048c47072a40645b08acf066e41fc6218005189218846068ef705da080c3bf8f8f09a613c402090a71fde2b044d28a0107f60a1c081813d0a160b4c3eb85b90ac61bac139800300de09ec09a8033092e3f62020c203009e066401ec3290936038a01cc61b009900ae62387ef0011009617681a080472b0450a864c80430a9432c40098012312a00ac71718aa175c1364009800a00246218015188e31240a185470592060401e8c45040600840ac856d004a11bc239802b1402008c176402b878a057409f82ed04fa0134304842d083e016419081e50cb60e6410c806a804b00246218c49002a050c2a380050592060401e8203004a00140048c43002a0b240c08c4704060084500802305d900960ae813f05da077400d80750f65008e624864900c2041403c82c0804331246228c0d0c42015c0c082c902b2151c0a18639057a1fdc06f86c300fe0bdc2b0833f0652025412e85450c4900566218c49001231146f282251d6e032473481db02aa0ffc62382d51f3a0014835800b004a008c24890a70c6200843088609002a0ed4147802b2032010423a8df90412024437a86b5041e0a5c2ad8038808331240028c450012311c6218025187e008400a802b1fde18241da8611051e028c0118495040612446678ad507f615b416a906b1d6e02ac1d389a709da13a43038c4501460edc1dc820302b21b0c500810503be0cb42bb825b052201ec1278403057e0504325808103b900e67f783fb1fb23e1c00e402b876a0eec500856d153a1c2455c843500822a54315805b014100560108c47188631240048c45004a001401182030922429c6f282251d6e032473481db02aa3afc1ff82d51f3a41ac005802b2032005423a8df900aa142419b820f052e024435a855b09220fec62283ff05aa3e747ec8fef214e3e1c00e4015800a00246238c43189231140128023040600842b6802b1fde12441fd82d520d63adc00a833b04ba0fbc055402b9402311455c8047086a005412e815d05da269c19e854e8043311c6218c49001231140128005187e008c24a8491214e05643618ad507f628042b682d520d63adc01c83bb076a02ec0158105008e077c2bb80431bf2017423a82f50e1a0a741b6878f134e065c1bc83750b960cb401080530eee28a4087810c80873fbc3188de5044a032473481db02aa31141ff8f9d0016082404886f50d6a083c14b855b012d00ae2b6802b05da05b201cc023001213bc0048005188a15b46238025189230fc01184950406124485381590d862b546f282251d6e032473481db02aa3afc05f835b02ee37e434b805b0ac2052c01c8c450ada05dc34b83b114021b0c54e842108620cd417686b900c900e680c8fd90072280408286e90b96077c36485d302a60df45da8a5d1452288c179895112ca0b7c373826b0b262d0433a81130d7500e62848042804700140048c47188628046248c450ada008c562846f08e6018c4d3833d0726) (q (ReplayFast.packedGroup 6 0x312450080610006246c48a83df18860c0456280250006310c48a891b0c363124500806100460012012cc45004a2dbc03784b8804b2dbc39483df0005008e0168301158a16cc010c68f064e008a002c0050e32249448f8658800b28044ad87f1005a10dc002802d0fe22d8c03a40058476008c14282a5004a129c0028bfb0041009650087f112b616e411d8023158a0a1419682a5134e129c1a581be800b0014500885910b6217c0d285b900460a1455982a518ae129c5da802480bb1b7c53183be80b73fbc1fd83d880b32b3c0ab40538002203c3fa812880932694196401b8e2e100a002cb6d0009006655c85b88027004c00c801b0091013e62485350286021c2d4404d8c42303437d404b9816312a01bcc3f02860b2462183e1006e014c10640478bb612fa00fcc4b159e0ddc00f88a307e101165078c4a808705c43f882b6808331145b580fa806f310c01782cb187e163409485730316014c098401582d639f420880148007000c0044025847e053a004cc47006e31240048024806f312c0b98c46805f00dc6258acf0c42311c5de802e806f312c2158037111e00e201bc047006e034c11c804118960b4415c880f072e01542158c43008a00fc6238bbd0da20bec62480530a8e085c28c804300d6162c52e8a610e7a1ccc55285510afa1a3c0d784d5164e1f2c19540478082312c6238bbd006e0e5c069842b05a2310c230803f0da20bec0158449158a31240298547042e146402182bb038e162c39e87470e66191c307859d035e290c245402b981600aa022c03701a631240298240808301140208c43006e00fc2308c4b01a6011c50c8c47177a1b4434880c708922b1462485470a32010c0e3823b04de1ccc2f5404781a6310c2308691088d01164ad82f3006e034c1cb857f042e014c62440418406312c0f780370dae08e40698037189601ac0208c47177a28042d04041988a2dac44988970d420d840254037806e08e400b8c3e807b12fc2bc4037989608e461f80d308562b3c1028c0d0d221fd4621846108922b1462385b9086e0bcc189402b957200aa019cc430a7a0b9a015c70907b9008e3f8895b0b45005626b8014803b022421340178fea2d8c03a400b8592063417e819a8013312c623820300022ef45008173159e00bc212803d167622c445b88b31126002c05b80170e160e740198009068e30fa00bc8b311622b3c623817314022ef4368800118862d8c05b8c490a66005c000861b0406063400e8179006e066c015802305e61f5c0588322802f30fc13281b5009a1cd400b400b988e28045de800105f6181400580711672224c336403d80022c8425a4017988e005c187823b00850096000812f0332186c01284670057000401e8c428047038406f82170709007600080f305de0a6c2a140178cf21e543aa40158bb216aa000c003000207bc6254009988e297c02f4007800e195c83f866b05aa0022005c2fb0b81001e2c0854100b6075408c86a500c900066238c4b14022d8c00087f5002a01d46258c471892008c49e8bbd159e310c003800b18962ef456787a4801700bc3ac821100162c740da80b5008e19d400e4007988e000449e801518961fd400b8bbd00f6095c56786d104d612942368675026604441d7849314c229740e982d9000d002e12b800b0cbe2884199401785f6312a00acc4b188e28046238c4b177a2b3c00a8621005d00566238c4b177a00043fa893d04ae00ac5678b63002a1c2c1ce872f0666288401787590476197c00b821110ba2c740278372802b24f46238c4b177a2b3c033823b002a0ccc1b7843f0bcd00ae6258257127a1fd46238bbd159e1b4413586790cea18f403d8229094a11b403f8147073a29c453a8111075e124c0208c5705b203da011cc4b0002095c0224001988e17cc3488c4718962ef456780010c4200ba004c05b00c61a1a000cc4920323bdc6f28e6b03b60894255851b036230fc6258acf0c623f646238c430002169c7f783fb05f61d6410888930dae170400480231f0e0ffc200805d015a11dc2d780591fee0a2c35786dd044641ac03c40239bf23b347358c3f1dee008a000cc4b00aa30fc6238c4b177a2b3c5b180010e0a1c2c0158aa5005e28043ac85e70422224c1428017144208ec03e865e8057000438587050e0641ac62490191dee379473581db044a12ac28d81b11d9a30fc6238c4b177a2b3c31886d11fb23fbc1fd8a010eb208f411482110b5a1b5c2bf8f871bf2002417684bb0b5e39f401586130b3206cc2b283e50db202b423b84bd012100066258c47140241ac62490191dee379473581db044a12ac28d81b1187e311c6258bbd159e18c47ec8c4301023fbc0ef83fb0eb22fe400a8f870422224c25d86d700021704309800915460ffc1f285af0b321b640418f9d0b7e11947fb80918d5e01e632b866b00b6078403c811881072d8c4d2869515820d8c1b0832d06e227b453089f905b1020617d8c4a80ff08a406a407d966e17dc027407b98962b3c60081de80f3018c03282d520fe16c203ac3cf19c206f2000cc4716c61b441b7823d0ea2128c34480b105be19c406782f300d60f3415e80df101e1a6442880010695013e035857f05da213a015c06b16c61b444d2869515820d8c09e84b90736270401580a701d62884407804e80df06f411d40239bca008c0d9406b85e6) (ReplayFast.packedGroup 5 0x3114005c00b189100360628df90029002e001800d0002002c34682cb0406034c035861b187e12bc2c1804305e6311c01c85250036063c0428013001e000c21b800116c6005c28b851f00e21b0411d8ac507e6023c03980770aee01a400e84528037003c001800d0002002c00482030596034c2c1868d05e2186c0b48457187e311c01c82f3008610dc201801b0532154c02e80170119002e0018009188e034c005400d80060f7c000400b801e000c0008169040600ac30d806108ae30fc0c6800b00ce003402d8317090e14ac2b9840e8027000c101802e80234064007c04b00023124001802504060b2c623802d018a2ae4009858305e20b94179800f07be002401487f5095e1c2428b8a950082152c621803b004e00441948085005d00a6001868d187d004e0698002801f01144e1800f1885004600182030596002401487b2801f000c2308003188a002410182cb096a15dc0098c49069e015c000400d800600340078011000a00c2015ca01189500866238fd90b5e0082011c023188d007600e83b0802b005461f4029988614cc25f40199892000461f85350d7e0a540a1800305b60064027818d00d900861fd868a8033022c03740018002080c00c40018596000200ccc43000211846248c47004200146218001187e00fc26d8063028606e41288019005100866218001189201ac02980210c420134015803305e60a9c03a4021988e1afc6218c4900a6002435e8b630276077c2bb81eb0d7a311c35f81df0aee0164000806b006e101401e8c470d7e1af42f680550d2a011c4e08ac10092017c01085b314be1f444a983a2807b00f462240338002188406982ba804f12fc01383eb006614c41db839e80eb00042308b63188e1afc18285b300e230fc0a1803f0a8e06e4184884f10a61a243e585b880e31afc21b80750b71014e62480531885008e7ec8022805700043108632804b311c04e80250dde00aa037c27b048d011e04d809f101a011a012c02502a101ae004833080cf002413e406580123adc06481c902fe39f200ace69002900be0cf84ae801300bc0044063805e0022002c0051895006600c8c4a80c30014625405980b2312a026c04d189500ae0158c4a80ab0154625405f85f2312a02dcacf1895011e1578c4a80732804625402d940e312a012cad91895008e232805a8043074c25c4019981a2b3c0018a01006a121c1a74005800a3034567801905520df200cca01000600bc0028c49188a303410182cb00760fb402385310aee12d2002ca0100460064622802d01ca1fc44ad800500410066500800300460f7c3f8895b16de1a5421b81010031008e50080390c36))) (q (ReplayFast.packedGroup 2 0xc0078c4701a6080c16580170026002c0078003001200447c385bf188e0fec35f8fef1fb2080c0698065098e3bdc310861b003e312483584b505d601ac2bb851b00a20d3c0108613071e1b641f28023000d005e31982b7057605c41798b6f158201c200acc3f0d1a0002009c0091d6d002e0058f9a801f) (q (ReplayFast.packedGroup 1 0x18461f4003800e311c004800300161afc00286bd006a121c00c857309361274018400b84f2001e00180131dee001c00083df0d1a0032003c003002a) (ReplayFast.packedGroup 0 0x231240018007188e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4008900080100000008000a0000000000400000850040008a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4008900080100000008000a0000000000400000850040008a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4008900080100000008000a0000000000400000850040008a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 59, 74, 84, 86, 91, 114, 157, 159, 175, 204, 215, 228, 231, 235, 246] 0x4008900080100000008000a0000000000400000850040008a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
