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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc560b2817686232874451870f0d7d0c3e50d8172861b31141828cbd07550c2e30d8b63060f18846258acf168d0c161d78c44860706943004145828a3122180c2f5057d0bfe24f820e85fb312426684d500f213fc0ba42fb949e04cc52a42f98306224c3df87b885d7312c4498bbd175105460a8827285d31f4442542e383061efc3fd87b885c3080c15f42dd9346293a16aca01149d0aa63f7829a854b2b5c56c8172853f0f84527429d94be298c0bb429b8fa22b643dc429990aa33e4427428f93fe280c0b9428984e63264137428793ce3112142c20904eb0f7c1ed817084d70ed41dd817484cf444489041e383c63d1a132c1e31e89098e0f18f4284c3078c7a0425f83c63cfa0d7c1af1cb109760d78e5684b706bc72a4259835e394a12bc1af1ca106f60de8e4a84ab06f47244253837a391a122c1bd1c89090e0de8e4283930724716423d839238aa11dc1c91c5108de0e48e2684670724712422f80163872116c1d91b9508a60ec8dc8844f07646e3422583b23712111c1bf1b5107360e68d98844307346cb41cf839e362a0edc1cf1b1106ce6bd81db036635b210fc1db1ad1086e61c8988842b30e436a4161987605820a3cc37028d011661b804484270cdc624420f934a2bb2104c459088d080642a8ce510a507fe3e5885283fb21643e0883083f31e843d18c5683eb3d6c4d38f5c83c73cec0008f3c83c32b6c56e817283bf302c59f41b5836a20ca01bcc43070a00dc1c641d1987e20c466f882e839736846d18094839338840c18e22837b38fc3eb8e40836338bc6498e30831f396c72e818f0fee30fa0d7ce4d0336393a0d5ce0f1c1a322c6f240f981f237e2005c00b1c1237e40d6800b03a6076470481ab1b76372c6ee800b03b206fc70481ab1c1637c46f98de51bb237240ef8db8835b373c6438dd0835737e46d88c7b1b65002e0f081af03b237340e98dbf03a236bc0e68d9f039606b40d881bd039206ac005911f223a34ba005c00b1a7906ae0d58d4a839307246aa41bd837a358a0d8c1b11ae506b60d68d828397072c6c841af83b2074c0df81cd039e37846f18dd11b9636ec6de8db31b5636646c581e3036606bc6b58d6d1ace356c07a8d5883c735ec3b48d7683c307640e981bf1bea37dc6f281dd1bba372c6de81df9b52368463a8da283bb37946e78c811ba1076e0ed8d5702f235620edc1af1ab507666e081851b85074e0df81d11b5906fe0e981d9037e06cc0d78d7d1afe35dc6b58d6d1ace356c0798d5883b3073c6c641d3839a366a0e8c1d1039e072c6c741d1839a36720e7cd850006361a0e6cd9302f636520e5c1ad037e36020d6c1b1035a35c20d8c1bd036235820dec1c9037a354a0e4c1c90396447488d8d2c8397002c69d41c9835635220dfc1ad036635ba0d6c1b1035a357a0d8c1bd036235420dec1bd037e446c88c8d2a837f002c69c41bd8356351a0d9c1ad035e35720d6c1b1035a353a0d8c1b10366446488b8d288367002c69b41b1835635120d7c1ad1a9a06bc0d89115222634920d8c00b1a6506be0d58d40835b06b40d79117222a349a0d7c00b1a6906b66a181ab987634fa005cc371a6100260048cdd0015069e0048cdb001506960048cd90015068e0048cd7001506760048ccd0015001e0048cb5001500160028c67000d066e0028c65000d06160028c63000d000e0028c61000d00060008c5f0005060e0008c5d000505ee0008c5b000505e60008c59000505de61e8c3918a505d661d8c3718a105ce61c8c3d189d05c661b8c3b189905be611800a82db3084005416b9832002a0b4cbf5001505964dd800682c726e4003415f936e001a0a7c9b5000d052e4d98006826f26bc0034133935a001a098c9ab000d04b64d48006825725f400141298fd2001a093c7e1000d04963ef800682471f6c00341218fb2001a08fc7b7000504763da800282371bfc00341198df6001a08bc6f9000d045637b800682271bd400341118de6001a087c6ef000d042e35e800282131adc00141058d5a001a081c6a9000d0406350800681ff1a7c00340fd8cd2000a07dc663000503d6330800281e7197c00140f1800e197400240ef800e196c00240ed800e196400240eb800e195c00240e9800e195400240d9800e194c00240d58006194400040cf8006193c00040cb8006193400040c38006192c00040c18006192400040bd8006191c00040bb8c6e002205cc5fb001102de2fa8008816b17cc00440b38b060022058c57f001102be2be8008815b123400440ab89120022054c3510009029e1a78004813f0d34002409d8696001204dc349000902661a28004812f0c7c0004093862e0002046c30b0011021e0bd800480ff05e4002407b82ee001203cc175000901de0b9800480eb05b40024073824e0002038c125000101be08f800080db02f4002406b81760012034c0b90009019e05b800480cb02d4002406381660012030c0b10009017e057800480b302b4002405780f20002026c06f000101260358004807301a4002403780ce0012015c065000900a60318004804f01840024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x310a016c17900590e0e1c18c4286a700141a944d589aa3122265c4cb189113462688c48899f133c62444d389a631222c2c19b02f9068e0d185848387070c61f41b9837230fa0e0c1c1187d16460c187b88627001c189458f871a310a1c5c38b18850e1e1c38c428b1b20bc61f458b906230fa2c4c82b187d161e0d38c2687630ec46224583874e31122c0cbab189515fe5d78c4a8afb0024615457b974e312a2accbb1189508ee5d68c4a844f2ea462541cf82f61afa0d6c0090c7501060208c42819308ec0648e171c1a1e6c70740c98ab2089c6fc81ad044e37e42ac80c9039e37ac6e9822509f2072c11081db0a46087c6b28c6b1acd06b66f28de9035a073a064cdcf019237422bcc20305de0b022bad00307c640120ddc1bb187d036e06d80d702e10b564d282d48adf3a3c4308e9086d314cc1f58b6306d115ae24e817083ff21640ff45698532048c42e81768a47148c6bc4227844e38021acc35921c915861ac90e28ab3089c70141cb8396369227cc4f91b69155e5ac8b468093310c01e8049070d119613d8279188605d41978465071915561268c9504a1153e85f8b652181021e0a08087049d15367d883bd1f65137e0bd83df09bd152677088ed1dc514fe8018a652009026e621838501360e1a29dc86f03f605dc00281748a733c841798f1e8a6f3bbc7788ee11dc63b546588ecc87130e2462145318ad22dc4622452d98860e34295cc690711149e6248bc106661332029cc4508ea014a27fcb6b08962cfa229cc490666173426643ad94c2297462b422f98920cbc27f84d0845309dc138422388a611bc22741dd831a0b2415e41d98ff620040b941d38dd21e120e4c7d5109506fe0c682b6837b0eb462241b19022204c0b941af82f219ba07cc80d100a05ca005c1b10a4e06bc0de81cd1c7a07241148223001606fc0e981d91c3a383470f8dcf03ba03e46e88e0f0e5a368a07ccda91b7a03e46e88e0f0eb236ca07ccdcb1b7237246ef8df101f23812111c2231bb208bc0d58dec845308bc0d582291be2381c0058e1e8a4f063c73341b19cf639e42938e69036239aa293c1cd1c72095412e823d831e39920e6c23d0a4e089c70381cd045237ca293ce1b044e38046fc8e191c1e32347064227839a37bc6f681dd039f06cc6ea41cd8366088c6ed41b3844e149c29581cd039e148c0d9452b8396369a293c4f91b6d148e6bb86971ae9147679680071e5d145e7b480051ed5142e81e8ac5207d142662490b507d642da1accc4906b1141e88081a7220508b68848009221508a61118ddf045a13e40e98dba844708a428381cb0445141e27c8db88a0b312424882fc89f336c43758db289cb3eac7df8fc11f623ecc7d28cc51f35137e044807c89bb05dc264c18502e9131e33c8832898b1f2c42844c3968e34545a044b7960e2bda258d0930a0e4252257c7050cea19ba256c7d70dd6235413444ab890e12a6381870502e512964e18446820b213c091810502ed048e4258123109d128e1ea83cb02e9109e0aa8426894307ec0dc449998962e9c68d8bae892701b4033824a891f2d046808b48891b256c3c24053988a09ac0ba80530619122e6258acf174d12264168c3e890f1e2421b84838f2a05da240c0dd08ea1122232cc4304ee09e413e8175078e119462a4207840a081c0b8407998860e3401b8c4909aa1334053807902e911f606e861b089111ee04c817488f3269452c447798ee093a236c279027a0942232cc430a5a0f241c64457840e01f2225c9c1138e05ca220cc490a6a126c266443f89fe14040ba4439988a2b141d844378f12043c3c2443384d60e1a18aca59062a293a213c27904e101d6134826f00ea109613d8174880f2d44624833307090fde5398a7702ed0fbe4348c5687db092c639824e87d715246214317827e0c5a1f4ca251fb50f9e43d887918ad0c3e50e830e877f1f440b9402f805e310a1b1cc3f0fde1f443a783630f260efa1f2cbb114b205a45338c5687c729bc535817686f7256c1bd43dd8b9a10121ecc325174d0f5e5698ad102e50eae1d58c4486eb2af41ba43d39d2a3aaa13fcee104fe3b8a1e7c7ef05d10f1650a83c39346046652c8cef14a5045608c81150e950f065788d1115e90efe57a8aed026e05da1bac96906e90ece3e88aec875f43240d190ca87531f2c0bb431b9266252418d83a599560ada18ac11106290e8e8499095160e2c240bb4365934a0d921d0cab914a90e7e5d58d0d17610e762248cc708890e463fa8b4487033f547f5437fa09606748264377a1d60dda1bdc9330e0e30343ff834b124d0de6622856707550d461a890f486ef0d4487942f98fde1f4417c4375980630aa1b9c99d14a10dbe1b7878a86e30ae465482b486df33843c6436d987e24cc3ff836b987e20b4093882a86d31ffc6068b4686cf1c0c35f4365864a293a0b3c57702cd0d8e61f88590f7620ca1b0c85b10a50d7e5a28d2316850d7642d885f18ad0d6e849850321290d6686f85cf21c10d5e4f58ce513d10d564d28a4e86a343bc0d290f0869f1f54576434d942e07821a5c8a7114a05ca1a4c2a5174d0c9650b8324868f300461543458f0a33cc3c343399146227c0b9433792661c1c3a64335959e083a192ca1502e50c7e4258cfd10990c763a68cf30e950c6e4a482e0863330fc4158cfd10510c5e2688cbb09a5)) (q (ReplayFast.packedGroup 6 0x19a680890248ccf066415a4341868216720afcc45133229640af85988cc7198c14e8a54815f02bc62a466593321662331c6e10c91198622e84468cbf2d345a78c568cbb33d4244465b96c6072232cd0770caf422c84f4655882605d2329c6150a160d442e9823d06ee0972328cb690af9193e27d8c548c9b23a40bb464b85ee3152323cac10c8d192614e817713322962323c6e90d2a1e12322c2b5193a0aea321c7930dbe1e2a2a9c5530a510b1e16382e5057518fe499863e8ba3174462446418fae2bb2068c0cd01a205c231fc7f1124d06260c481708c7b19e40f3463b85da0b02082c5a10b2a04c40824639892e12540b8463790122dac59f4635870e32e41c546338d9a1e4c3a846318ffe249a317c2cb01a6080c16044c78db2131a2b5c49b0ad518b662481430a8e0ccc2298ccf099518ae193859c8c53310c01a862482af055c2c9462781221012312cc430666151c1c242138426310a311c3bd1885187e83790888c3341bc8414261a0be40cc1304617a01240722edcfdf1ff1172e7ef8ff28b833edc7e641f583ea3e822dfcf8b1f4114767c58fa68a2f147428b45bd9dce3bea2ddcee71e0116d623f8ed08b673aec76845779d763b5a12bc2571d55063e0c78e868ae739bc7434523831e3a02284ce6f1d01097e12f85cb1fe9097e12f85c11fc1097e12285bf1f9d091611085bd1f7108860fa85bb1f4507d60fa8221048a097c7a841f583ea3e32110c507044216d4789450789f216cc77e44f989ba148c77444dd88fe1424769447f88fe141c75e447f84ae13e475642578486095c74b4243831e090c741418f8466063c73843d5958a11fa1e5c3d513e627ec1e584dc8a77219c0fb853a86cf285c362817b112e1b941b344b595921b5a257cb7513190c265f88bca80970c24025449f8aee12d20a4c577029110763128572875f188c20e41b38366176a0edc1b31bfa076c2578e14846706cc119849f1bfd0d661d783588b9f173c1ac45d5875e175230ac5cf0ba9184e84890a48c1f423c852460da122428a305d08f2145181e833907c8c0b419c83d4603a0520992300d001202d17fe7ff90168bfb400480a45fb9ffe40522fccfd51fd917de7d68fc28beb3ebc7e145f39f5e3f122f8c25b1f2d16e62dc8f9683c73c1c0f145ef9e12078a2dbcf090b6d17ae76f8ef28bcb3b7477945e39dbe3bd22efceb31d8d002e0058ea28bbb002c75045db9bfa08ca0d9c5db0366375a2edcdd31bd508b687c822c84bb43dc1164255a1f243f211ed0f721f903260648e8a843f0324744400b8192002c74641cd843e39ca064c5db047a097412a80c9039a38ea2edc21f1ced176610f8e74845b43ec1164351a1da0d421acd0dd06b1175686d83588ac343642b045d3a1ae15821d7d0b3075d173e85883ae88f742bc23d450ba15a11ea22bd0a908ad099681d826484c740e4131437fa06e0dfc285904486ff0dfc82945cb9fba17067e585bf9f6a16f67cf85bb83ea3e2212dcf5704b516e67ac825a84b33d5412c42539ea6094a28bcf4f048907d612f85b90a2e3d340fa8f5e8a2f145c7b645b99eee3dea0f1cf1b03c516de78e81e2846f3c6411b45399e2e08da112cf1504491476788822084bf16d412f851d1e1e14e4791451d8a3a3cc22dacef90b673b94291cecf0a133ae4283cea909f33a4c12bce7f0487063c73642339c26076a0c7c4af031e095c1218e331c2208ca0c7c18f1cbd12be6fd849f9ba6379a0e5cd670395099e6b281ca845b099c1168507220d08b6116910e84cf099c24f85072209127e116910c875f0ebc863850921790ebe1d790d088f711ec8628509217511ee1d790ce88af115c86185092171115e1d790cc84cb0994285904884cb0dfc82b426384c6142c823426386fe4152130c2610a16410a130c37f20a1096e12d826103ea3d9a130c5171ee9096e7bb8f8284b3096412d81f51ec9096e28b8f7284b33ddc7c0425384a609640fa8f6284b3145c7b842539eee3dfa122c24504a607d47b042538a2e3dba122cf771ef9078e0f182450a723caa122c51d1e7108de13282370a723ca211bc51d1e6d089613182250a723c9a112c51d1e69088613082210a723c92110c51d1e65087e10f825b019238dc129421f831e398a0edc1db04b2091411b8e3483b7063c73041cb844a13e40e5822103b6087c29143e5893e31221c6c3e518950c860008c43071a00dc23d832087df076422581730d2212ba0caca6114ba0fbc14e40a582f6029422b412f830606540ab812e8b630b240a1824e896f266c25b44c782f61b0c35f44c590b2131223bc183092e04e4097446d987e2174263413d84f204f423b846c8b5f05e425744a1987e00f425043179892140418b45ad80020ca424a832082b3060c0c98159025d0d1e004834686eb00241ba45ab82f60d9a17fc49105fd0c460bd8310860f186c18345a9969a2d645a241fd83fa30fa170c2cb05c10a6e0c1829a8553060c15441e78e9e33a43aa417d856e327c15d4153833614040a981e7027e05f217ccad905f10d5e1ab8c44817f061405f45a7906630fa2d2c0011309168e00289bc8b43278462241a7834e18b22cfc1850e0105863eb81608b3b0004190459b80061aba0cec19d159916664f58c448b2f278c622459593ca3112266c4cd1891164e0c1812e80fb05ec03e4385870a) (q (ReplayFast.packedGroup 6 0x1f2255c17305e60bbc176868f01f2048c255482d85920932171c0cb0182221417145d98bb21812415cf871f1d095e121825707a607bc73e4829821a37e202fc05900be0932411d00d103f1e84810837e80d3019c036824c80c7018c034824c80eb007c00b82ef00e920763a88cdf0ea5204e42e815e9023310c4e1858f0e863112405d00308324012334cffb0cd2098a30bcfb1198a3eca130c61704c1201e8438803a0d641ca332cc45156a1992400cabb0ffb2a7454a41c3987e070c63681c08fef20145b18ad3168d1c5e38b8dd1035637e43af80c51bca08ca107cb61041d1fce0c3818b02e11fbe5b180f9167d1fb604f817480cb0924032824e8fd73b5477546598a161c4432c44e589ca1ce23f4c1eb03890d1e4b48346884b09e4212476381a61d8a3e4c8590f92214a3f3ca0d142205ca3f2c0330709141662485cd0662141210ec21d0af51f8e34987e18fe619d40d747df8fe616ba3decc43071232dc1c3430394ca0c0a219cc430a6610ca04dc50f02ea2c1c3de4049813601240ba47dd8e2241da320c6410b2514ae6218c490a6609ac29580788fb72bdc67c8af08fb3000c0ba47cd911e2ef45d947bf84d6163a219cc4308651ef600181768f77310c624833300f11ee64d185a48f6f09c463c826c81670b6c12440ad815a02cc62a47b596de083a23ccab508f11ece7cd8fbd1f0e16fa3d8c45d07c2111a35fc9530d7d07de7478e9103ee07ec0ba44838f26120a3d7cc43066614cc1c247a998860cb42c747a38d2a1e22396cc490a66114a395c32f09951aee61f81430cc300d40c581ba8693312c1a4465384ea1982301c19b02ed153e624854f0d7517c62a786528b9f153c2e745d98e56180a130c72d0e56098222bc54f08ad0dfe395837e84cf099c2ec45178d02145a129c68104a509663408258843f1a042f841cd84ce087a0e5c2670399063e0e58267031d032613380c88443099c34081cb044107d60e582670d0207d22dac267039616d226ec2670396137212fc1cb0d02099c12f42458396099c34082451f99148e0e582670a45141e13381cb0a0d13e60e5826709f23bea12bc2670396095a121c2670396090a119c267039608ca0d5c267039606aa23fc267039611fc76b45df8016177a30ac54f0c290d662a783588bab153c2ea447b8a9e11ea285c54f0a15181e39686068c0b1cb430242638e56098a132c72b205609923d0c72d20c51c4639690648e1b1c3438881e08f3f056c2c9479d92621dda015c1bb005607023c8c193032e05c23c5cc4902ea10fc19784ce8f0f0af464482be8f071c1440681ae8eff067c0d081708efb09fc777477b81d61a24243477792b6202449347739f620f2c7d94729988600cc31a45b9988a1a545b785a086870d0c52c45b798860eec01d838a846f1a04395872d0a9e3b3413f85b31dd616ec78282370b6e09642dc8f930bee3ea41c08fbf0bf63f4c3018fe70c0a3fec30590110c2a40941a882630e5241941bb90770ba6422c84f850a8edb1884606817c8ed302442e684028ecb1b845294763859605f23b0cc0d0c6d1d7e707879b1c191d666e7870b1ba11d5e30d82088e8f066417682bc8e8b072c13382430ade0f4a3a1c3b70e830ee462a473f956a2a5239ec26b067a0ec239dc08b04f6094239ccf9d188a3efc7e087378a9a3e9439acf851f1d1cce7dd8fbd0a9a3e142df46138a9e423435c86130baa142c398c3510ba60ddc39447238c4212622eecac5156a0e72005c2670bba1cc473e872f0e46002a398c21f00151cbe0f78e688e5b416456a905a84cf38bc0a28e3083971cb40e5867b04cd1cb661f8c4304ce010c0e5472ba05e11ac8164729a1fe08b2391c1cd01911c7e2ae85288e3715bc7354031987e00c429a8143037501460698660805f0144017802c8e0305cc07c86ff8e3e1bf634781ae8d871b0c57a4651980e1942171c17307ae1f4c17146fb8d263112081c0ff02061e1a07ac0f501e61e1237ccc4b0ce51bde3cb879918ad04166228b6b0d2a03e4082404f805e013c01646f58abe14a2371c6e30b551bce4d28af88de30664377c2f506e11bb61f58c488db7151c1f58c3f03b20d7a36cc32b0da91b5e6228b6b0d2a1682338c17301f21f0c33846d5867e1672235c46b18851b4e01a802c815302a4367c41902e91b2637483448d8704dc576407f80fe05d2360c8590f920802333c2ed0ccd057e42c81768223293c0af8a59022205da35fc85b109d1af63748a4e8d77423430986530d73427c850835b20fe421a0edc173130e16920d9c543034f171c0d341ab836606ac0ed46b79f761ad67c78fa48d673a3c43b8e9083df3a3c0f78e908d63197c24446af853a046452a899d0dbe05da356c6e502e519c60f0867082531f2c57a812910a51aae622869515820414354ca630dbe295232ed073210d163632e858c8d4f08f412e46a59d1e21bc74846a39d6e3afa350c69303c11a7e34981728d3b076433e43f7a0060fdc802469b8286134a34ccb67068d085e10b821902e10836105820d02e1165662285951a1e0a1a343cfdb1fc51a1674788671d211a0e19581708d033d241098f4a8c9f13f4327467f94b20444527467d8f761642339c23b1a4616020f9c7d516c6072407f8852834707cc0d1467182e61ef42c8466f82ee0a744cc8a5a8cdb3f9c335cffb2021) (ReplayFast.packedGroup 6 0x24416d82490dff329c123433b867616720f6c7190e3a05ca0f4c1ed03d2315237dca4f1a32294205fca8f088d01a60ba8425011e018e031806900be02fa378cb4919fe2cfa36dcc4308b20ccc01b41ef9cd6075c61f8e991d3607bc73e8508874b0bcc34a884e85730e9415c446388c6310a2a9c475073914be29785528cb703e4425463b840618ea318cc0d12ae1c1c31846038e0e249a1f2ca1505b9015e02b89a307c9178e5b188130fea215a18fcb63063d0f961f290a7092231221f2d0a707ca1482292cab9158a1122290c7d516c62bb2228c603035d015e19c817908a2429c29080570ad63122290c89d214e14941088521056e0b2432d83391146178c1ce46c9853a05dc4ce8a588cb7114444e8211214e1484292842f056e0b2461f88a303b20ce444e8211214e1484292837105e6196c85386668cb71a3c32d4451913a084445190a70a421494624849b093a0f041b882b705e60b2461f8451158a1b6c19c81d90de21a3c36446f1a14e1bc423a86fb0cb51b6e5628a1513461af2228d0a71892126c24e83c10a42114462184588b5f030c2d746d988961f8a36ac45918851b4622f8c548d330b2c06982b68d03116422746738282132a0e4c961039118d636687930ea5189e56086c88c0f037437845af83b216ba302c6750ea910262048c770815180e0218c428bdb272c4e683388bd70adc64182bc8bc730fc0ec8675139a1bfa2a0c5eb0bc63b847718ed91d9a32c2089c74f02261d320acc13b02b10996132854084a709943024225844a094a0e6c1cd1d3915ce0648e9e8a831c44303437f8e2241e212dc37f2012408a12cc2590d02096c7cc44b384b23e52255c2591f250dfe1bf87a084c7409c13143c181be21e20dac67b03690b7e16f8949187d0e9e1e08c4515ea2bc45b989a7074d129e06180bd139a1fba24fc7070f39119e29986da87fb186c16580d3033218ea1fdc3db0db10fe62e68626868f2da41a343f381d21dea1b5c5330a8e0fac61f87ff09850c4e2e88bc885c7035417143118d1e1f7a175c9f3094627ec301409b8a22026a137cabf0d3106ce23381b2843718d46214215812a0852109c2130435075e133857283ab1b1c3738310835319cc62540098352002456283f907e62ae4644844c835300241fc83f30351071e4e689cb02e506a655c8ac5089d059e2a1853d18a90586562844e82932ef411d412b81f604aa0a3c71500e7255444e863e80df129c36a40098406019c1fc800900de06a43c183fb07fa103c20a806d00c20fcc03e806900e60a2417882e5189628041b381470c42182462a81490896311462187430b1e14f462441478512111c070814705ca0bc44248c4280e701bc1fe806908320b3c0398b63189628045de8acf078a29642c0899d112612aa039c419003a0fcc035806100da0fe400487830352019c03783fd00d201f41fd840f082a09cc13787d7059e312c5008bbd159e0f1452c85810ab2083c4d3888f11262ce43108c450f0e05cc43a807302f2179c0b88c430bda0d040b3849f02c212cc0ea81c703ae06cc0de83130e810a3e81282628293312c56e82ea828f18e4624406f835200243c1801d07f60fe41fe8419081e1054033806d00c20fcc6258a01059e2b3c1e28a59133a2694622887500de312c5de85810ab2224c58e8b370c4205cc223805101f61c8436889450eaa120c164836a80df150410182c9015a0a24139826f0496179c0a2806f0bda05246218147077220c2095c28f02e604ac52c42cf94061b9452a40098352106420a806700da345c4e689cb0011093602d802c815b0b341618c548013310c4fe83fb07f20ff4625800913fa1b9452a400982e607841758203106e093441682cd059e0b0c61f8a9d0e1207642ac8c4914622ee45da831d0ea219ec43b838b080e1ebc056855700121bda2a0c20305e215023c1c41918961ba42a54677989628045de88890df1152e5008a5483530fcc035806d00ce1054207841907fa0fe41fd88330406219433b878310ea21ec1fe868f10fe0fcc1fc887507f61a3c06180c10e0a1f8443681a90e3a1e746068c4a8353152c61f82c505ca0c4c0d4878690ff20b43ef8c3e90f721ec2a0c24d049620b416682cf0586051461f8c5518861d0c1c5858f0cf6150418c487b989628040f08bbd0b0121e6070817090ef19ec1c2487588e6184422748739402312a07bc0d301ed1c8e3918871959e312a3c1cc45134a1b5a33bc41907e60ff41fc83fb00da019c419820310ca312c50083c5159e21cc20c83f3082a103c1fe83f907f6018403680671066080c4328c4b140229644d28c45078a01f464480e1089e11cc6248acf16c603e4438856b068205c40c181730f0619dc3d74871968a0fac436887102e521ce22386210c3615646248a2f14622ef441b824d105a0b3c61f831d03b219ec5a083eb070921c6449824d059a0b0c62a8c430772163a436c7830cee0e123c1c68f0f0521ae361817690d31d0c2c7454b82e61a3c3ef8783187e19dc62183850716152c0564105988a041436b486594061b9452a48638ce6312a082c99f020920ce384883290c32174428484d85de0a22424cc490366210e62a864f0a7a135241fc99d03e605da41dc2f30c8920de165824c906b0b8c0b94833953a27f454a8c0b189520c629e858e905f11d4228407d81be)))) (q (q (ReplayFast.packedGroup 6 0x7741798c4b0a2614640a188f516722cec37e85e910c6302c56780bb0592034c385851f05da1aac09480770a5e120c3a9809505b209221cacc430b1e00dc1da84250b6217142e483948ea7310c3a9846b0e8b23b422746fd8aba157c3554395988614bc2b1874511f103ce000859d0fbe03e41ca80f30df90b1616282e5057907d60fa85c0920f2bfc5828c56850f31141438ce30b31241616282e70579240e4f981768df7269437d46a786a20ddc35346fb95821a4e37486fa88a31a4c22845d38ba60dda3accc430eb223e6368858e8eb302c43688c550156113a3a2c5630e8517a62e884cc8a9f312c50088f8852743a42a742578bd21d6412b4237852643a411b4613a1d2184a2fcc5e90eb21d122f8d0e90be1170614985c08b6b0a4c2fc438185260e020c7c759031d07d63ac85e903e915ce3ac85e90b6913763ac85e909b9097e14985e90eb215cc12f45238eb2148a283c7590bd2141a27cc7590bd213e20d5c75903550f4e2f483d288ff17a43ac847e8bbf17a42ef400b8bd2002c7598ec886a343a41a84377a1d20dda480c2931fa123fe2f48eb091fb17a475748fb85263f4a053c58f006e029c212446584ee310c368803708c90b6662185c90b8a23ec2e285c9076e0b643a148fb8b1e115436882d98fc20b642aa48f9989630340a185190a2623d656785590ba21332479cc4515821a442d048f1934a2bda477c447190a113a434c6d110d11936473864c91d711ac1c248dd8272164a36bcac10dad09160a68592815f134405780b7899a02dc26842218bd20a4c3ac82210b820a5c1224731a1d2175439848b7800e3152446c69516d6213a2ddc5bb044920f661f803f107921064528add0f4120f661f81390377151c0dd47e58276223201cc06b00721fb21c1cc430a8e0e0a3bec14311190a5e7cd86171f390a4e7e383e11f9103ee14b829302e903ce07d80f3188611442a383888c3b04e40ab45e99d4a084475345e79d9a3b643be441b81a6118422343af86520a0e26a8c9509a109b62128554816b403445b40779886312c03b8a1911a901de3f2813111ba26743ed8b070c3a2d8c3618c4b023e04cc108800511d6312419984590fae14845b1883d0ab221d45008a15117e03e4562846f168e29443c186eb0db6163c03b85c30b8e1d0c172828304e501de2058067099605d403b826d016a179c20d83af0bd10a0e140828302e9187662587e50c3a21044ce87db160e310c62480df0b9a2382476c3970b1d23ae5cc88d49083286446a461d8fca26740998841143229642ac8ac50c3a0e72420c61b0fca0824621483d988a13fc2258841050d1ef601e83bb0f7920e641c883d0d85237609988dc91d318842ac48e198920ccc3ab853301c215ac26a4659a022196246fc7dd211523664df89c502e51f9646c8c4a832311a43f2418983220622128c13d04a123764ce810a91b716f428b48d991b226743ed4433988605d401d843291b3283c09981370231010e33d8043187d1f8e199858e8e271c4c4e287e284a310940ba808f04a104c609881630fb5235e19984ca8fd73adc13f8ebf0fd5191617780dd0c891cee0a1873a826704cc0b287da8e770b6c39d48d5933a1f6c0b28118818f11d406384488ca32af432845a582e61f9c2d248d39432283c22c844c825f04ec09742438eb237e43af82429197109413942338eb208ca0a7cec11daa21fa096c12d029e1f6a464c695158227b2463c4ab1f51196614786588d37312429a869a8217042c0848a52851b09ac1468742918b050412542338ebe08ca461c6e914b50f2e5a38d1716890d5e62283cb06ad2306179891506e122fe2278c89089908be624832f045e325426a47538ea61d4440e804305be06ea368c4550da10bf6624817506620bf245dc425049d128e7d884a31f6522e61128eeb1dfd0bae7d882eb1f6522de40f9072915b22b42bd48b58faa2be2459c2ef1163080c3c3413f989204fc28084ca80f730fc1648c49028616c401581c100ca01ec395c43f0e5605d2457c1390999019e2028067081511de0ad8476844b15cc11245178ae6145a29cc5730a7117be2b985ee83c715cc0f142218ae608820fac57303e909162b98244915b341c2ac48018e122002455c3bd0b1d22a6404895b109d22862b585330a51226e54980e3088d153e1bf854f20d641ca3e1c2ed0569049e3e18591024e215a44cc0dd0e16191a31dc2c90c7516066258bbd14021602272cfab09c9225e0a182c9041a022412448959896303c507857a9123035406586950cb51a8e62481410a02134a29bceef0a6e1524351488d8b9a09221f5c3eb15aa1332430c68d10c121f6747887d1d21222e4cc8a5f14b1220e34a895b024522067d889fb1f6521fe13f8eea8c8f2584323487b8d1a27ec2cb485592c21f54471409ba1264254584809a8a63215442986970a62160a43cc2f305de0fcc321864890cb1aa432448498d1a21744274837853a1b243708a54906709e412748318dca1e12416c68f039101d605180748fc309f413b8c548fbf224c44b81728f57019404381748f4b2d8c2898b468f43312c50c857a8f3b17442bf478387d63122319c63519be18ca3bdc7a50f560e8a2b9cf0d05be3c2a064c57301921d0474240c981923a723a0ce8f1d22329473e409ba126026c84a4721859203740c685788e23) (q (ReplayFast.packedGroup 6 0x1ffc6258c0d015e2a74289846b0b1e33a428d8b630e8a0e5c50c878f0eee256c16281ff09062352087c10f0eee256c4528484821f31140578a9d0a2611ac2c780f3187e21dc62585190a3e146c5b1847d05de2804562862f01b6269416a887b0c92043c0f340a3814605d2232cc3f06ba1ac2211c13b0b250bf617780dd056908a641c8812844f19e43ca81e6824f229409341db913a18c2093c34b022705e41f740af8406312c50080f3187e1464289851f0a362d8c05782df1266337c36482bd0bd60bcc3fa80e70e3e2b3c46a85690d3218d2073c7f505e6280462284850dfa1a545608add024e21e2057cb630a26146407980af18962b3c06d8c3f0fea0a0c08985d10bd2051423681db096e039a0edc0f3187e1fd42898519189602bc08985e9028a11b45b18c490282174456780db1402311446a847102ee061429540db91d60a0a057c22701e630fc3fa80af1896280428c851316c6157462281210506135c21180db0ba22ed45dc85e9028a11b411486631562343c55f835d01ce0bf45c5889f11460f5422581da85fb074458d8b210f4108a628985190506136c26b87b70452029a06dc0f3189630fc3fa8a0101b6122458d8b210ab1036e5b180f3187e312c3fa82270aba311405781210a26146414184d7084631242808a010a36119464a813b07b61b6c17e80db030a177432444d9913e12b63e7859088cb144c28c8c4308a5108e5008ac108be1a5442e88610f2a0e94256878c824330fc3fa85130a3e146c5b1855d188a30fc42c88830d2a0e941b8885108460484437422781e630fc6258a010a32144c28f851b16c61bd42b38c45066a1f2c2d540e7988605dc0c2845900f102be07380ae82c321dc3a640e781e630fc39f87f51896280428f851b16c60b7c4998cdf128e0af415b85eb05e6039c0798c3f0fea312c500855d188a1214560826f111a1a540c182270f12217c5da86f681cf2b3c46a85690c6a190c0738ab902c102be5b180af18962b3c28985190a3603cc14188eb187e1fd45008465022617a40a2846d0b56310c500874508c211c646a863302ed044e5b18c4b159e144c28c851b0a3e03cc14188eb187e1fd4500886300ee15646068b210d3212240bb81130daa21da141c2831891119628980f31896312461f87f514021464605852f11ea31140a28c95028211b426a858b15722a52057c0f3187e1fd46258a010a32144c057846d0912051458d8b210bd21562057c73f189615746228a010a5e02bc22fcac110c908a6624855b0aa214642898c9509aa310c27e84db08be11943db40af8aba31142ad855101e630fc3fa8c4b14021464289851f0a36216405785e9028a074458d8b210932191c3fa888d01ba2302057cc3f10b2156c2a8855d0fea1464289851f0a362d8c43186470e8e31240a28121099a134442985c909ae136c26c82f30b26167406d844506e211c44aa8229015d1d1e0e88b1b16421562323cc3f188a1fd45b186470dfa220c3a382f3057a175c16182cd0eb11d1e61f88590fea2d8c34a8883074a214415e87d705860b34138827d0eb11cfe6258a0101e630fc28c85130a3e146c5b18acf0dea159c3648c45066a269457b81250b5515a60ff81770d1215a236cc4590f7516ae6228ac10d5216aa364c2df12661d1a2d5cc45134a2b0436486790f2a1a2c0f3859713f614b2297cc0b13861cfa242c1050a5e1b1c2d543d5817a1b62072c99d0231012e235886711de113c072802301560f54022804b09091f0661f88590f82169a3b2ca630ec923ae3e58b0915e921be43b85a6891330fc42e86790911162e6218c3f0a262ccc59185890b1619ec42c8389053a0ef4135818502ee04b44ce85a3960e168a38dce7d0e3521b6238845508911ade7ce8c4518863e1c2a686b690cf11ac54e84469003269429040f381e6312238dc5230e351e3e2358a9d08911cc623d8730820b041462245ab8dca280c2d5477984061d1a353c3590ac21a9a38dc3d30e36095a399cf9d188a3e447d287328ea72b0c2be42878d8e1b8a09bc137050d1d46433886f02ed1bf6622852f023e2242368c95b0a5d0b1638580d312160b1462140fb9dc203ec77146ab89060fcc344864199de1e3a2b1c1c70a9f2ae454a452f988a2b0434a878502120416225810481e703cc1014437830a05da1cac1430bd10b6660589c3100103ce079854f0a3e146c16482b6858b079c02181dc820b311434a8ac1086e04120eec8eb0ea103ce6258a01189607745de80f30422218a079cc4b03ba2ef45b180f3058a04e41e08001072a2ce416c4395989607745de8acf0ab10b6662289a510c623cc3ef42c581e631146258acf03ba2ef428c85130a3e2d8c47a8ac1134a2ce443182d511e616843bc87df05b20e52079cc4b03ba2ef407981390a36147c2a782c50a32144c2b1871f0a5e312c0ee86408cb7222443140f38782000428c8513159e1c2c1b388630ab21f7c59c886d084603ca320cacf177a1464289851f16c623d459c8863072a1f7c4368c43016e1b421cac001134619041e041dd8406312c50081dc85b3146428f879f044f157462280dd0abe1a543858b630782000456083450c861b9432d810516662ce4225811f044d0776625854f0a36077417985130a32050c28f8b6311ea2ce459d82c505da0b64355842307290b665b1854f0a36) (ReplayFast.packedGroup 6 0x18e045806283e307c42c24883934e26940de47c7854a1ee21f6c27907d919f63e3867c8f671ecc84943ed82820fb2440ceeb0a7121ee56a8b3e888b0f0422245499f7e16d21e3c8db0a920f1a1f5c3eb167d21e64cf86d68d4f1ba452a4649988a3e742a686488c4f09d431342558d721a9a116c255045921be52a8d0f14a521b65de8c4a8b7331144d28ac10b711aae07486aa84c74034131473f85da1cfa435c4b31f5119b67df866c8d1b403c1314595988a1a344fd859484bb1f54361423d847a0972434c7cb15dd219e0d5850890cb3efc41c48419fde172a313c45911dd0f3e7fe85db079d115634a89610c4d06ee75b8ebf0aee06ea1e6cffd20210f1e75b84dd11b609fa146c7e1079a0f1a145c28d05161d0a055cc4308aa1134055841c8b83170474747519d1e1d447484047819e02f402345ef8026003444b41db9266076a0acc4970416056212cc5ef04b1078e0f18258843f17bc10f435183c6087a12ac35104a908f61a8823c8b6b23ec2da483d91f63fa241cc8fb1fcd07360e688fe8193032447f45399e0a14e2298ce9b11f908061008530826f04dc6224701838e1c02338c7df0ce11b5636a8c4a85b3281c16c465b8cb6312a1eac0c107a91ef63de8c429063210462541918322310a36bc6d718891f4e43d8c448f4b188444d47218c361c822d7c0bd0b5d141600f801b0a090ff610183fc8ca325a432845738f061e920dac14503690fee24a83fa8a2f15cc28b46599ff619621e7d011201a0f3a3e6c9072129029604480a48f6f1f4c107463b830218ea27cc4f90a2d15c62b890928f672bfc84a476f84423f923acc42504e11d2677585ba8e8f1f4419a43c7878e10923a2cfef1fed04164ad81048d5703ac355473f859222c2046cc45134a0232399cfe51fde3fda37acfef1ff51bbe22e8275088d167e36f859e8c83080c32244878906190424343a58c160e92371c9690ea516f61e9857681cf03b407345738ae609fc2de46d597f22ee42ac46a7a136142c22b86a68d77311422586ba8ac72a7438485628da3268c56885208d931b941b746bb988a269436b466d91f619b414741ef83de23f2168cfbd1201061e61f82d1030e20f230ec459089905fe0bf861c8cc7198c28b44c9a12642541d185110a1e132209bc99b026e2bda35bc7f3056d0e0e01e83828d630dfc845466580861d32331c55d0b7919867c38c43188a3e742a6810e8caf3ec47d988811205185e48086170f6519267d285aa8b9331240a185450b9213320ddc27f1dd5058e61f803f037504de0b181368c8f2b6c19c828703c118d661f85470a2518c678185388c5f3a6447e45f18a8e31222f5c3b50f51170629d8e908b573eec480459198960ce424c43c7878e1f822c5c50907a515e67f18ff686a70ed41a94571872a42522b2c3d31d810fae1f58b4288ff37e43af847e8ac3080c2d8455d87a616ca2adc45706ef15841bb42eb8b7e0bac2e045518b66236a297cfbb12023f8a295c7331201147e0008338838730fc16481810385146e7478e9103ee06143a84519987e0b2435d45138cc230fa112ceff0449141e1e98ec11da913f66258acf181617b424c44db8f060f2a26bc3950995107620e8c42896f312c37b8bb50ab1121610185c504fa16c223ecc4310d111c635b8900883b163c636838a87eb141c28b4129825221aa1e7c25304c6182c3ee83a58cae17c21cac50f0a2205d2162c0dd0ddd07b662289f30cc906be0f681730d2206ba062c0c5059615e2093c54d1f09041662281050d2a2b044184121959e30343e6410f8b7e1702079c885110e05ca073c0d9053a1b7c1d040db862a2bda05dcc4308c20e12058c3951891023622588f280970ad404682b6808b312c0228707009502be0f0849880970114385851f0a360dc40798c3f0096157c3fa855d188a2d8c1d2885d10b215746228a0108bd012e101804b0a36011438587070ccd012e28d851f01e601145b18c3f159e1fd438587030e0e1c1410182b505e6280446a85690d52298c3b783c5079e05ca022cc4b159e0112023c3390dc501160228203008e0b7c0798c3f008a157c5b1855d021e312c28f851b0bd6039c15e40478a2603cc61f80af08d621dc28f8a9d021e146c34c81e70abe157462286950ab600dc2c7838516c6012c5608121090627cc4cc8596808b043c28d80db05be1de4057810f01e630fc06d874905be144c235858f01622a7401b838510ee312c28c851f0a362d8c3fa8203057a0adc17980bb01c20114023841d0ae21d1461f8a1911aa15a40c283f50f75036e6258a0101b6144c0798c3f18962d8c16240db815e2a74289846b0b1e03cc61f88771896146428d8b630e8a0e5c50c878f01a6079c06d88d50905043e6258acf01e630fc4998c4b181a043c2ae8c4508e2282c50481270eed11c60878c4b181a03cc61f855f00e6156c2ae8933015e144c235858f01622a746218037070a21dc28d804b024211c4101855f0aba31142ad8c3f0ffe147c28d8b6301ba11f44368579158a0b3405687e10bae21343db86eb0fae218414e8a5488e31ddc45286d0821f03cc61f8c4b015e144c235858f153a00dc1c288770a36043c2b2856708e22864025447181e630fc6258933021e159c2898b63058b311419a89a50b56049457b410f81e630fc4998c4b181a043c0798c3f1266))) (q (ReplayFast.packedGroup 6 0x304431b47ab8662104c201473d8e7a05d23becb6303fd1d565b088f08e4f2b3c5b08b3e8e2f1564683857a895f207c420900e81eb1ba407a421384260c4c2578bcc8d471dec3e6469d8eaa19ee0218c428ccb013c0b845f998960c94245458b8466162a125c5cd0495095e2fc8257187d195662486a31972136a246c13d091907360e68e8f0192072c7358e6919463a4231fcc4308b22aa22b1c9fd0ac506be0d881ae813f027c62140cb81961a722f2c0cf0f8d1546447877c811b02f404645278f8230fa26dc88d189112de383863e82432804090439f873e312a097c49d025d110e4b2875287b3195480143cf9886116431443cb8186035462583d88037006c00b81f6840f081c46541c18ba2149c66788d68057134c01581c080530ec401485828743050c16482030f550e2e0498c3f18860d266248143069106ee621803d03750d262a38452843b312c19c834882df29bc1d040b19206312a049cc4b159e2a2c54785590ba231245458a7d151e024c0b78b63138631146218a85087a110c215872701a6037c10e881d0f320f2c5918b3d0a6602c42e88c43066621b448640b187162ee45da80b106520f043bf813b0e3e164c1a384d30fae0f3c37b40b1976a2ee42e884cd016205140e8834706b90f2e39380d3103a1e5c3cc85d1188610f421584b7176a1fd41a383ca896f24ac199808f0fea136c03c43cf95fe2bd21e5c65f07950e2e621892b011e0ccc29987e3013e1b6c332826b084a0b7c1bac141049d05be07080df02de18e4624416f96c6034c06e8a7d01261c9c6fc80df01c21c5c6258a8f087a2a2c221842b02de15ac624416fa0fe3794133875f031e03240058ad513863114621854d1f3a3e1c4e589cd214e0e2c5a68c4920d615ec2f687df06963b3475b8ef704fe3b0c2f28ed906a23bbc2fb816f188619ec203416f8e9a206c4128e911cd218bc2fc837502dd0e2e56a87f5079506ee1dd821a82df434c40e87950f260e8c4e18c451f0e310c4e589cd0af615642f687df069606ec77b85390aa2089425586610a563e3c7f284e50b6a12dc5dc816f1fb624ac3a68333079e023c33d838b04d61c6e0cd8574896f434c37b84b702d23f6c3de458b8e36162a362c0fd0695161e1358305988a0c1463883b08127024c4e18c450d8a1b1c2c38c488d8b025421e842b188624ac6244587887a071c621818307820ca42d683410765024e06f80e1012615ac6244363928e161a049c6c51386034c2158727125a1b1c0e3818307821b1c0e38ad5188a02545478a7d151615640498c4315aa174462484950fee2d8c10187830b1e00dc43b83b5084a15842aa82df044e0d8a496cc43012a10f4215892b18911b1636289cb139a05cc17c8c4a92570ccc1ee47bda00a0f3a03fc07f18851ea616f893305751df6606849e888331242e68c49065611023a3cb6b0e8d1cc684d90d30e61054e13c81528dff050c2e686ff0ef919f613d892a8cab4014405865486e72294499860310ee19f448b875d0f2a120c1f183728f1b31144cc859713e6163a38ec48302ee1b7c3c6448d85921ef4034432d8d1e1c7424640518c36014203fca19141e429c50087571892173462480e1214e037c2b583330a66116403387ba805700ac03f409f865a1ea404f8408902b0ccc1fc47cf864e10123e2c7cf095a2054429469d8f8a1a72125c08f049524ae0478246811b31145b0808c92432b3c490492982e21e4402d81e4924f269c4ea85828fc7310c29987e290071bac1444613a1a60dfc40186128b5b0cfc2d64923981a1dda490cc0b16c2270c378413d84060b2409e4439988a2b1421c8c71060924761de89fb1889245e0f387550e9e025423584049227080c0c9813b02ad07be317856f03dd162e73e8c3f1cd215bc2c543b395a62d8c1d948b194aa22c4529491194d229b462b438398860eec1c147c1927a1f02487cb6f11910f4629f8fda86470c8c19d43c9a01e207a16ecab905b90a3613c827b051a0f241e88174915f312429a88af189119966218405070a0254332490d80ce01e2220cc4902861102126c1710f22093229bcebf0bce3b6c29b4909866610320d7c44b035d13e676684f88f9b1f3484940b395821b7c52d4085810a02ca44bc56b112d0f3e41c85fd079d1a9e55c86a683ef07dc2b78c3e920f312c44e857a8f5f310c22c87ae920722742bd49019896302c507848a806330fc16d80308a8b0f0410b87c2834f15140d346dd8dba238a2a8ceb71d9a09fc2a843d38466099c742862f0a120f4c0dd8eb709ba09fc2dd48ff802e006400d805291372b1423a8642818b1dfc062488d828214042674205911a0ff462488ff19a2310c56a8c4b1402226c2ac820491ff31242b38c430a66221a47ec3ed00c518fe4ad863e8167050c05948fb98960a9424c454f93fa153a04cc3ab0132160a47cc483103923d61c085fa91e71b1c40e44f789ee41fa477c3b90a590a2e1da83bb051523b653281188c971acc43e817685230b9c325428b85220a2a458c9a70871226e6068c4a840b28c4517845910ee0cda072c29d01ca05da031c42500c605d2097c205025d225e0b88207025d180e49986028477312c44e823a911b31246218332910f066430d8528852b01541d541499896223c0a4428185021d0a148c295052205d2442cc11038e2a522c2c4730891) (q (ReplayFast.packedGroup 6 0x2d8c45a432d8e2e312a071cf9d09663ea42f98739070220e47fd86010bb2182c808828f0fba422c84f850b06b208f41bb84572136421c839881f201a038c7fb432180863122184c57307550ace8019005082222dc48842ab981a312a080c1010b310a863748ab905f50a560bb864d0dc2238a11bc53f0d0d088e22c85eb091907be8018411200907ae622826b0ada0a5439e41c384d60cf40de414d8d9a05320d8c1c303d630fa0bfc9c30c6d05b662588a51129054662588a71201038e7c780e282571e0c1c240fd92be2d7c3a940e38c923f8a021c0431895025e13c815080e30ed41dd80688087037c0718ad505660aac39282a101c2034c06e856b0c7230341908043142e28540d88071041e1f4418f407185421c9415582b301c6038406980dd0642010c2b5863920fe31145008a15142e06c450c8c0d214e2b54621845906661a045628097188a280450c8c430d023fbc22c887504460ccc0d99019181a434c56a80fd158a28046218c450a9a3e1c7ce8fdb1bca08cc13380c9001637e43af818f03de3b142a08915111e227444d8ecd0bce17343f5821f066e14e42fb84ab07023ea47df88391ff641ac03840fd8f3a019c24f8c43066603f462183330516163c29e87e081fb093c25f81410f7d025e19285cd0816025c60687830d25025e1b9809f187e154424640718c0217641d287dd051e40448028a410659010e6218459188615ac606848b12362294453831f1f3a311456a871710821744485890720321d7c6fc80fd1fde2b14227809702e201c41248065049e025413c826b0436010c34e831d0f260cdc11b40fd8ad6303456a87171082174424588a7114a242c62282451fde04ac31c856b181a122c48a836b1f3a311456a87171082174432183371886242c48390190ebe429c6fc823702da03f43ad834b078a288c495809502fd05b6420816d1bca08cc13380c9001637e43af818f03de3b142a08ad5120e179c76687eb0a7209647ce8c43188a15342fb8f8709563ea47df85b50916245480c90d30f121e641848841145d0c267ed863f10722aac7fd830920d6180483f85d9074a1f741479011200a05a4189412b86da28c4515812b0e990db6621833306da02543a6804304360e141da83bb097e22ea1b6c4050fca09d211bcc430a9a3adc2e890d30c7241fc2b590a71bca025c0b8807104920194127827904d628bc7c38c431d9a08cc133818f03de3afc76a80c91d8a179c00585411fb60ccc1f8841d200639a48358257046d0dae1f286c50f090cde849809b09760192190c0e301c215ac6068ad5112a229445381c704890c7e2258726855f05044194293988a161a0b1cc3f0286058a13ec7df09a909de5db8862848b20240e2cb63167d06be299871e826b1e0c2998b4681c7312c621833301c63114606872501ba1164567836b070a010c0e28135114a06bc00083c11226041209ac725026a310a0eec5d10afd07166218725114e04d660681c50eed038e0718551026a0aac39282a101c2034c6218459038a05fc04a87e504ea24aa0e2c933069230fa0bfc5cd0d3a086c1da83bb084a0dd403441678a66159c294415b8b86105420141578d3a077209ac13502ae30fc60682a105561e0c25b8c430666223c2e68453050605040ad855508b2029a0adcc43012a0244047807904d611ac1c48043066d055e1a48c42829f0fec1e04135901204d43c98795055e0aac0a783c1181a1104349414f91ba1f5c0bf815b12b62d8c5678128826b1e540ab80e3111e17346218333187e24cc3ff8c0d05660abc15582a101c211640b385cd188604ec09a8065029e1f1a0b3c3c104ea00041a0806708120d2c33a836d0b120f8c0a28119049e283c13c827d04ee088c43a81670641055e61f8933181a1c943bb414f84d61f8a022c533008a14a20a6c79314c6167a075c0ef01d603c407240e381a637941198267048a03746fc875f031e07bc0648ec51896071461f81db0bce39a412b8ecd029e14e42a8827f1d6e16cc2dd84b30ade038406f80e316c6312c06981c5187e24cc39287ff181a00041bd867503ce1e5c3cc8a0110821b8c5dc8bb508c9038e0b889131cfa0fd47c884e512b60e2c15782ab08461f5c18f86950a5620f44998725044e1ffc3be83f70016150412c8fab0be616d42fe8c4502762d8c567901921a60acc62186610dea1ccc808900d051e207c1328293214e228402286c3055e0aac15080d30906038c197832919720f042c981570fae05344048b630d12214c0bb81850d9a09ac0ba84a11266206a1c5cc4b038a30fc49987251246229445380e1055e0aac3cf83c100020fbc62283fa838b071462141fb807a1fa20e2c5471896050c06f80e1055e0aac15088690ba22ef42f4806509a60cbc1948087005605c40ba87ff11ba055c01e87d7038a256c0fd838a90d3312c5008c0d1083312c5678558848b312c3928a07181e09121c5cb6310a5091654e8ab907162a5209ac1350489206e22c869d04351e7e09d879e8707310c1998382863305140a183188fef1a2442e82988fbf2c2443442dd8dd20b72359c53316c60e4221bc6b3086e07da3e3c7f50d272b3c5b18b468b4b1fd418544d1958a1a4a1c8c5470f060e4461f449782e6267c2d24139989204e424b84d08b1b30fc3fa88130b191f062ba800307b11ef62e8857e8c6f) (ReplayFast.packedGroup 6 0x41cc35c48bba13e22de839886c916b3e1c25548b1933e1af2457c5ff1fee17642a088ad8c160a3c30a88df113b08b484f8618912b19ac446c5d9051e221e30588df10ff185484f887d847a186628585d284b7403412d460d8c3242721bfc37f0c1921e61bf908c8fbb1f74306486d8fba4232434cffd202517fe7fd85fe8a833fec809400b8016150230ad0d30c29175686985d48ba7434c2e941cf812a073a117c22f189106a631081a88b17162c62547398e72312a066c01101991c7e38f8c4a81eb02f406080f4835f12440d7462b87b618aa269c4d31891095e1198256817f188405f423383ae08ca341c06701061a0a090cc49189604846068acf111e1e842cf8c428abf145426541378922157c36e4101820204dc0bb486385da09c2317cab31185063e0c7862e871f151c1c747a781d216aa373c6e7149d1cde05088ca8d471a8c3d387368dbb14cc443464d8c9a1b72140c28104d50a5e25982970de902ee01f8547065202ea2f4cf911f4a17a2430c0e9021d128e010801f094503a606c80e90cad03c607780f10cad215e00b80190945212e7c3881a907b30442b14565834a1bda107cecd0ac904964d28b6115ee0494107403b98860eec01d4839802a189a41bc5ab0de91fb636d87ed083920ce80184172009206e7c788328e832d843a045658aca206a0fbc41303ed20ce37087888ea7312462183330c521d4a40fc3211ded100620083ea8a2b2b5428a8783098506262a38c42806330fc0b8818900611eb62e689088f47256c3d1477b94022eca331cecd04fe198a39bc77b07461eb43e6470190ca1cdc380481b9daa205613f88b8871f0ccc1c747fd8bd2310a3fccad5112903963fb80e48d9b3e3c366457d96be15f23f5cac10d791fa64d08a150fc72b0435e47df9f2214723e1c3c101ab0a441b840cf819e035435d47bf980e2d7c2be47b98ebe16ca19dc17104ea0cea051c0a31195195e32b8c430a9a3112251c4a318851ed62a482970b69033606686528f3f310c0ba826b00751e760eb83f51cd500ee230803a83230ccc0c8479b989205c431c813b08a50fc680183d907e209e613c88c48bbf39f42ef478990ca1c0414bc2971f49184e147900d103e184a3c2c8cb0dd6293a3adca2f1fb51d4e0b8856b115d181e62183b50c0d1d362b38886856b0bcc4ad82b4805f0684017422f84f610fc117474188961bc2298c32f0839075e0eb862f0a621d04208403b8076086a39fc93b18ad1cf62de88b904fd0fe622e83f88e4b37e43924739864a1562392c75f0a451c7e192832c8e37157439785b28e2f060439f47118b9a1c422bbc5770bcd1c3e208855c86a70cbc1a944d389a632e4267463f9d9a09fc76a8880835706ac31785310e82219a2efc63f1d0a14c41fa8e6b10cd0d362ef834c83c7002c2bb85410bce078a0c7c63f031d1c067e088388deb3f0441e45b59f8216d2259cfbf1079108e25984228dc312cc7d544ab8956108a366c4ab1f5514e67768538839b073476240c981923b0a2bbc0c91d89002e064800a84af095c2bb45b384ae16ca119c2571d81075e11981d684cf08cc13341ab8356075a362c73d18890bfe56a82fe8b331fe42cc46c38b16312a23bc7f308ed125e46c84968383070462445eb90de22c20a3cc0f028d0e5656c839485d32b44174449f803a127a2d0c5eb18850e4650787b081af14cc1c840cb81aa032a052c0d70149030e06185a08d6f22b462541078d2e0bcc0838788850f282c1434363969e2ff4550836281fb302407e408d81820232343c79b01ed0d362a0834c83c718c40f1434d869a078a2d7c9c70b5d18fe0d582668c6f09d42cf45af8d2216ba1b9cecd04fe0dca30bc6e910a9181e197852c8c07269452c46018ba20e7a253cacf094d17d630081768b83170428b43c789ba0f1a052c3df01490bfe24885f505fd18065b788608beb049447843958fa21ed2174c9c10f7104a621f83950ea903fe17487d110a603fc09445f3830a15c2054c0a90805155e23084488223040408844f996de21240ff8176878f0f1c27c44cd81da036441b4219969a155a04ec09d0999020e04180a107be086403e41ad8bc206b22f2c01f002e0b2c212808b040615521e1c9ff0785168606a83250bc9040608085a08bd3192430b85aa8b7f286462545bb8022003413a820885a316ac16882970b7d167e2348814850f228c14343dd81120f7223bc21708ee05c22ccc8a512b6180a2c9c61b0d31162e19c857a8207040c34488568b13212467b88608b0f2a2c22644f189e209a2093cf9d188a108c2fb81270955044e56d81128a53112c43c411383c22b7408945098d12166a063c461018d139630d860687eb39f42b783f4869b14dc31841a98ba21ef41a681a8897f0b2435b44b98f221f0a059ca630165127e00b801f00d111ae2c585b288af276439344378e360f62211c5f30bea0a5c7d44415934a243a208c2330a11089643f822487ef27f43fe43f59d0a18ba1f7d093097231221d2ca9d0e1e23ca1c5c9cd0b5d0d8646788d1109508564a98360822f045c10a43898b9a0fb21bdc85905310b9617282f118a90dde10182cb057508be11784248163312c60680b081eb030c4b08701157203d21bac85d0b350dce76c8eee83a725840e9436d90fa10da1b5cc0d1236229c452831e86b33adc13f83f4866f))))) (q (q (q (ReplayFast.packedGroup 6 0x1824308828d02ca057c3108c431fb637941338eb70192179c29b8ef70c623afc61f856f1cfa39a4208873d109631147c387f5214e31241a688b50702029c8358f9b06b605ac33185e907be3f8c36d8254851b41fc56781350db6163c1c2828d05c20ba62b884c90496127c42e82df0369095680c8fdb1fde17fc7fb85d910d20a3c3ee8615045a174c285909f10da41cc41183c910c210da0b5cb6b1146227c1b086a109fd05966248c43066611641ee8fdb1bca099c75b80c90bce14dc77b86311d7e30fc2b78e7d1cd2104439e8c4502be3e1c3fa8b6b214e0d3445a8381014e059433182e91fb63e6c75b8de50bce3afc61f856f1dee39f473484110e7a310c053815f18920ccc22c83dd02ca198c2f48fe304fe3b3480c8267019214dc318884b188a3e1c3fa8b6b214e0d3445a838102d603740708df90d2a1d7c12a42e985d21c2c06e8695098a097a174cfdb1f3617a47f1884b05d1097e6228695159e2dac1ca89a515821aec2cb86c90262120a0b2c7f5188a2dac451889f08960d7c3c183a9188a228c44f844b0fea2dac0b2870b01c20f5428f879a82cb227c622845502ca05e419c83250bba267c527825f02210ea6567880084bf2334360416590721e6a0afc61b1886029c108815f02ca06fa0afcc4302ca312462185330666057c1d4825e84fb26945b782ff04f90ea662289a5141e2ad45b789c3159e0494088425f988a2dbc1048459143217744d2867f14b22b3c2c7813315da1f4c1d441bf859206fa053cc4b04be3224053425f814e31240218c430a3231246218333014e1734622825f09b62dac3fa89c318160d7c43d8783085610f448645199892173461f862d0666151c0a184cb06922b546228b6b08b23114164814311e2143c01b820304a1136e05381651885097e62280a7188605947c3870b07aa1fd45b590a71fb637941338eb70192179c29b8ef70c623afc2b78e7d01ba37e43af85230e7a212c34a80e101be40641a688b5070231242e68f9b11323b34331827f0bd23f8c12f862d1cd2095212fcc4515820d1c835907f072a12fc2dc873108962fe435186c884ab3f6c1338eb70192179c29b86311d7e15bc73e85230e7a212c11085db10d20a3c6248333069a22d41c085cd20d63e6c622835b0c72136c26287730f82097c2fe882304c2094c839837f0c3e21e412a416588b2038406f8c4906661734299856b08a604ec13a890c814f312c62180a702ca146461f834915aa31242e6862d188a188425f83cb017a271c3f74519814e059462287f50c42146405381651886188422c8c490fea0ccc2e68c4507be1c9c567848b138e1e840ee8325199e0aa40a284ca8a331c9c4e384bf872a17e21efc7830f8d0bae61f85330b9a14642f7856a82cb186c053c4bf1886029c6228c0d10121164245872714321292053cc4918860ccc2e681650286151c26585cd0a8e0ccc22c8561014d05967ed8de504ce3adc06485e71dee0d3429b8631116a0e0462284bf18863afc73e8c3f1cd215bc208873d124231147ed884b1f363e1c2b78ef7214e3adc0b286630bd23f8c174c2030fea31145b5816b20fe0cd456787d70f9623c44d2901908b241ac62484470bba286414f8731062a1bac84980031092143c17988ca82d7312422c906b06b6311480c89a51fb63e6c22385dd14323fbc33f85ff1fee1764434828f0fba185411e85d30a16427c436907310460f2440582eb0b95059622c8b6b0fea162422385dd14321be456787d5134a180c24586f30dce05a40b58165062a084c26280cb05d21a7a1eec3df07b913e62ff8fdb0e6222347f1866b0b56215c21b44bf988631244578441097e13e41a487f918920d2424e85330a320a12457cc4302be240462285dd134a2dbc1048a190cfe0cd42458acf0f962ce408044f9988a31241a485cd0c5a1fe44d285dd04122864301867f0fe22b3c2bd8133123213e2282cc0d0915057e61f8c49066614cc22c887709221fd46228b6b08a6051428285cd0caa080c2ee86db00f201a40c282df0d2a11b42d3878d02bd12fe2e682030bde12fa3cecb0910fd02d67fb80b485c33f6c17047319fde17fc7fb88691119179e133879c839b07342f344f18fba1cc225ec4eb09e10a0662184bd0b860a042c741ad88e618440d641f18e860a040f841918322310a456c61b0c421bc244ec08302e90b867cd8fef115d048609080d3115a0bb4170487f8c1e21fc30a9093212a08f4288889d0ba523a61998c48915b312c5678121115a312c5008bbd11d2034c64f837691e7312c5078c0b159e0cb2457cf8f10963e942ff88af0bb23f8c30585ab0c2a215c074822d086e1962456cc490326065c31b8c4283bb130c0ee88ac8c33185430c48e38ba608b246ec36702251efe4b28abd0f7d2316853850a85bb283416e48bb92a2259462b471b8ebe1c6a415c82b052d096e83987c104b522b6376890c90c321842e5489d8f822312443c5fd079a094c45647e38c2a227230cc61904591cbe2fe83cd11191b3e2ff85cb04a61a3444346ad934a1f8a0e7c3c9117506ae0e784030f561b3a0c7c1ab0e5e063a1b2cac10d5a0d9243fc60f10fd15067fb85cb0a820f24346887da0e60dfc43686b90c2a21f245dc8bb0a1502d605a886c91af3f8c45746598cb2174a468c5d30479233e30787dd06b641fa462c8230a16) (q (ReplayFast.packedGroup 6 0x14fc03c8eb71bca179c75f8267019214dc31f800b04b2108c7c38f8f0dc20b8401b8ef7021215bc853906b189239f480c816120322b3c50086d516c641fc29f80791d6e37942f38ebf04ce032429b863f001609642118f871f1e1b841708c430a9a00dc77b81090fea15bc853906b1cfa2694067807908ea03741ce40cf86ae1a5456083470166198c35f851d0b560a5c2fe80cf111a3fbc335416188e20a5c2fe85d902c211d406e839c82c30d5c33186611fca1ccc39783cd04c6038a0afc33308b228c40b040e3a126237c475887e819f033c1d14037827a3adc6f285e71d7e099c06485370c7e057c7ed8f8710363124621833300160964211838100f204241228e7d1cd2038c1ad8c0d0ade3b34853906b08b212046fc875f04be0d647ce84711fc609545678369006d057e09e80791d6e37942f38ebf04ce032429b863f001609642118f871f1e1b841708109048a39f473480e3064231241ad856f1d9a429c80c815f08e20a5c1ce8475061e37e47f2875f06b219820afca01181a057c24543619fca0c3a071cde5181a04243fa8eb70bce3afc13380c90a6e18fc0058259214e41ac624807920fe04f43498c431f0e40643c183210406038c03c81091cfa37941228e69181a3e1c7c78eb70bce3afc13380c90a6e18fc370800b04b2108c1708321159e04f42b78ecd0932057c238829706c21d7c1ac8df908ea0e72071cfdb0b9a0ccc22c86db073a163c2238fef07360fc4071895b0fee13221b0d019181a429c8358c490a7e12642fe815f0bb219847f28733079a184a1a2cc0d0b3212dc453883c848b312460681090fea01e43498783044501d61778203003a007c03a8c99014504f66058acf02a209140b681c68213312461f810918162b3c1648203141e050c03c85590ba20abc0328c4304d60ccc22c841c821337947358c3f1d6e179c75f8267019214dc31f800b04b2108c03c83611dee19046fc81091f221b84170813d188630fc18c413d988601e461f8c490a8e3fbc5b18acf20fe0b2410190190286429c835813d00f230fc6248547068904f67ed85cd027a0ccc22c80710cfa1e24265838f0bfe23ac01e87c106ff15c444a4361981a20246248c3f00f21a4c3c182238406310c2e6822286af379439243458406173416486ff091a0ffc2d040db81b61a9433143199892173431640db9d6e132400d80da862b219444a42e18a921ed42a68734815f0a1c057425f981a057c25b407980f2312a0c4cdf90ebe11aa085c88104fd041661f8e690ade1c3a067c7b30d461f341d68aa313ea2ac40ce40a98fe6042a03cc079188a02a45b5895b0e0e033c37e8c49188a2dac34a88a90e0e30343bb84b705be30fc0c4825f15ba041212fcc49096e30fc0a1825f0ba215fa12fc203096e312403282af1886128439540cf84be01e656780cf0152303462280790ec227044e3834b1402122a067cc4500f202a43908c3f05c2247c1ea80cf06950b865008c0d09150a360bb871d0dbe1c2c41d834483db186c0d080e106e1029e83980a68217144c106807a8153311403c80a903da0a34624825f159e18845b5810b115a30fc170410b9382271c50089a5072a210425f81731456042a146cc490b9a01e418a8c450d2a2dac3fa84c50d7e0a3218acc3f0c5a310a170c1430592173445986ff101e1002054c2e104be0c5461f80a884bf2b3c6228395024a097c38186ba862b31145b580790fea1a5435f84c505190b8662485cd05c230fc3168c42861f41ac6248fef0a7e17ec3358ff70bb20a3c411887c85c331143fa8b6b00f21a5435f84c5051b311434a8acf16d628044d28ac10232165c36a845f068e27e41d6424ba126026c25d827b049509f604787ac83db01e46228ac103da01e40bf8c4283db0e542dc82d50dca112a0cfc2af00d105fe22c861b189217342998491066601143dd81a1033e00240478275081905ae0f086c282cb427c278410984fe3b3475b8de50f72236a06dc55d04fe236a054c2030c89029e43c837f0fc501e66258c450152310c06d807906922b540bf8c49066611641ee816480f3311405380a9114e229406d88d9188630fc0af871306960c3c0848c4511b230fc3f8893318921244396814508da14cc19985cd188a116443b85a710b2163c03c818502ee2dac0f64109989214cc19985cd08b2163c62289a10e260a945b78ab504fa165418a88f081b731246218333014e02a445288a71a1a311422c83dd01b60d2456a8165101213fa06dcc491886029c0548c45187e057c06d8c49014e02a461f87f11266310c19984590b9a14cc248845310ee19540a2813b0632169c42c853308b20ccc62280430c360e741428ac502f20d2c591899f0211036e5b787f108b2010c48a861b0eae07fc424844914322b144d28acf01b5059662485cd08b211043a9415f8fe222944538d0d123e13fc1ea81e082130d5c2c740a9988631242e680a906922b540a180a704220b2403285470666132c62281290db502a6622815f16d631246218333014e173461f87f502ca270c605871306be077c1f5887b0f062e7c0f0814109aa042422c86db00f2023c054886e82cb3f6c6f282671d6e03242f385371dee18c475f8c3f0ade39f473484110e7a31140af8f870fea2dac8538c4918860ccc1a688b50702029c10885cd20d6406422c81650c42) (ReplayFast.packedGroup 6 0x1b64621400b8192002a0e7cc430a660cbc1da858e82bf0a940af821c82633fdc335813081b73b348358c491d6e19ac14788df0c1e058430a9073045a208c2e98ff70a163f8c84f80db0a5500f61dd803c830b41ac62483cd0bb605fe147882311be41cc0b0c60f0d721862099cf8f0cd63e9414785ab0af2029a098c263014d04b630a822d1fde1962041c287043900de83f906b1892400c802880b0a7e29bc04d8fdb11ad009603c803701063124621833302fe0094076c45907b902c6099812d02610296835828f11be1764624888d10fe03b404d40839896020a044c0dd08ea0e72041c079006e061456a8c4919a202c40b0849b093a0f041018c43066611642c78a0f0e122ae446a80831572283c24d80a5039e15ac3f887f912b605e45b185690696268c33f408381061dfc5b182b50c861fd42b4408384061734041808904f209aa0b0cc49044630fa08dcf910dc21ed40c48649188502c603c80371892061424d849d0782080c2a9875f1fde0e745628df92032334456a827f20fe17348358de504ce3adc06485e70a6e002c73e8c431f0e088c36d82eb0666116410485bb050a087c73480af07e215bc2c78a190efe05e41e984dd04ae0e6c46a8b63056a3e3c29c8f9d024e11c43fa87f70efa1b843da82970ad21abc2fd866b0dbe226c7ed85d9051e2954383860b11be046c0b080b11d99061603c80370309073e10180a50efe0bf20e4c6df06dd062614b8188830b072461f82031892173462187af066614cc22c872d05061fd43dd8185093e0b7c0da8813133a2c1c56787da8393312429a8222804b31241fd8c430f5e06bc2998024831317fc4468731046e19aa057c5f3049502a605780c10151058677b901920d631242a681f50e66208c83990870d72175411e85d308f618341308fef0b95057e4d1834e829b1a8c31e84c88263267409885a2828f424c3ce909482132ed42ac4037806e312a07ac2cd0e8501c6157807081c7198c28e40a9981607542b14093989230fc0a182c90a8e02a2039cc0b159e2d8c27e8b3e806f01cc01b807901c6024c03c803700e6038c0848c3f028e283c1018acf188631241998c0b0af617b4247878305fa116405283fb004a0e12049c0f5188602bc18c8c3f028e024a08ac5ed120102be60581d50ac6227c0574025804a1e6a084cc430631038e5078c0b0da22b3c25386c281631b4419c861680e7406413f8037214e41ac62480791d6e37942f38ebf04ce032429b800b1cfa310c7c3821f01c60d6c084856f022a37941338eb70192179c29b8079214e00dc07181090ade002c7c3821f18863afc73e8a0100e63bdc0588079006e037423a878f1402038c08487f516c625843fb81c90f921e043b8829d0c6620fc46140b182be18c439e8df908aa12ac7c7875f08e21b8417080b10cc20f1c7348318822b3f6c18c84591cd23fbc240847f1bf21154440875f03b63e7425583d309ba3bdc4638701070211c446d85ff1fc619842ec854081633e3c370829718920d6c80c816080e73034039870d016104266218c3f0631038e6f282671d6e03242f3853700163e1c10f80791886153480c827f006e429c8358ebf1cfa2b3c5b188011f3a17dc084856f0fea038c08487f5006e2d8c567825d0faa1b4450086d512c20a1c2b48215105a214c0a6859102e60ce442f88f7180213643e28c57102e2a8c08a40e39fb611641c08fef09020d5c4b081db0fee16f43e48ef7110222e42ba88c708e21c042fd8fe30bb23fdc071410980f2310c6248c3f0a8e088a01bcde51d6e3b3413f85e71d7e3b5401b8749019e22e403c881f1dee04f42a941059cfa0412067cde5031100f601e838e806f00dc084856f1d6e37942f38ebf04ce032429b863f00160964211807918863e1c7c786e105c2033c7ed881b039e024c084856f006e310c7c38f8f00f23adc6f285e71d7e099c06485370c7e002c12c84230dc20b840678fdb1036073c6058c490fea41fc5678b6312421a4c09a84711fc631242e68c4304063bdc3fa856f214e41ac03c8eb71cfa057c22c86db0cc6101c2d08fef0cc210947fb886905d21b3a053c5fd1046176405340939892302c621833304061fd422c83fb07ba2b3c5b189010d26077c10c8135169e101c5488093150a29f443b858f0f360ee41db802506e20adc18d88c105e21d3c2be85650159073e03c854d1dee09fc76690a720d6312475b8e7d1bca40640af84591fde198c24085ff0a3a37e42ec85ab0ebe3f8c7fb8869051e2b3c5b180e306b60c643ee8e690c2a088411e85cb039e174a071c869051e41ac624907f01c61cc2067c109019e2a746058a010fea2ae43848347159e210410c86d50489033e03c8eb71bca179c75f8267019214dc31f8f871f1e1b84621854d006e3bdc084856f1cfa057c331851d0b560a5c03c8c430a9a3e1c7c780371dee04242b78eb71cfa057c331851d0b56406462480cf06b637942f38ebf04ce032429b863f0016096421186e105c209fc76690a70ebe0c6422c8e6909020c3c6fc876e848b2ed451886f7103905867f2830e82bf379420883570c8239a2067cacf14021b545b18c43040604243fa8c49019e302c54e81df1082086409a8a9101262a145da815f12761ea417982ef07e6190c0ff857d053a15a462b86f7026206720afcc4902bd033e5b18acf20fe))) (q (ReplayFast.packedGroup 6 0x99c75b80c903ae3bdc1a685f71fb60e047f785370c62212c2ff9019004a312408a812d214e005c05284711fc504c609d84ca820f3adc734825701fd00de83585ff0bb241fc62480371fc619ac7fb817e8037310c6258c3f004a076c605801b0e16188422c85bb0261006e0b3853f189628046228c430a9a3e746f282671d6e032473481d7187e009431081db1dee0d342fb85370c62302c80c8ebf20fe41ac0c28003003601541dd8fef0312429c7c388c70a9217ec0ce83a3111a19ac25984710112041a0cec765099a269c21c4189988a159c1bc888309a106160b3853f18963114621854d1f3a37941338eb7019239a40eb8c3f189218840ed8ef7069a17dc29b863117f2300460590190ebe41fc8358185214e3fbc7c388c70a9217ec0a6888d0cd612cc23880891bf2095c07f414d8dd21ecc0a6893b0f9a0eb4559854a830b312c61f8c49004a311431081db1886159c36e8199093a126c1e0837105d9059e6228c430a9a3e746f282671d6e032473481d7189630fc62480250c42076c77b834d0bee14dc3188c0b20321d7c7ed833308b202241c083dd1fde37e412b80ff109617fc098812d022a005c85384711fc60292098c6210e161e941ed879106e20bb2096cc49004a31146218115214e042c0448fef066611642a68f9d1bca099c75b80c903ae3bdc1a685f7203241fc096820318920f741ed87911fb60e042ff85cd0262424c84a84b10ae2143404784030926103c09d87c2826331242e6906b111a19ac1f8412d988a310c2a68f9d1bca099c75b80c903ae0d342fb8fdb07023fbc2ff8c490b9a0ccc80c907f20d6019c2b8888d0cd604b421b4021a0d63124010801f07b20dfa096c9610d550456199845907ba009c0f682ec82170b340d9410784861cf2082c1151895011e50b804681ff22e413f40fb825e0f0433340db83121e9c27c40cf808618ea052cfef20fe3fdc43480a481330844245409385460222043cc4507760c2436d4083988a02642b985a080f71884162407988ea1872013c1990ad6059a012cc4b00f6310c18c802500f2009c61f85af1892310c22c83330d2a2dac3fa86bf0c3632243108acf0e4e0864262830708ae077c4ea89c1169e163c1cd86e306ca234c33f838d0fa217d203dc079004a009c6218c4903be088c30d8acf0c422dbc61f86f10b5e27043a3836480cb28042ac4027988601940138c3f063101d6500884080a701ec2e8823a804f014c29f8a0100ea080c012861b0fea019401390190c1218443108079188631246f28b63159e1f1c42081350ba201c404181430592209c41285b104920a2c04a831d08c606ec0434083988615347ce8f871d6e179c75f8267019214dc31f88c710ca002c10f85f70a923b3476a827f18920d6c30d90a70c4241ac082874908e23f8c1e6828f014e3fbc7fb4075804a186c0298621140225843fa8b63159e08643ea81f30efa20b437181090daa085414e808318ae268c3174073a032153425985fd0bb2182c0964065804a01e46218c4903be019461f822280cb009430d86210f8e2d3c56787f50432312462181df16c641fc013901900a6429c7c38de504ce3adc00580c90bce14dc10f80790a9a3e742fb8ebf140214fc42080db0dc6080c0848ecd0c7e1bdc13f8ed5118e1524038886500ca04140678827104a20840f387710eea0a62032c74908e241ac2fe85d9188631247f18887030a198446d8ef70e0e24cc032814c80e31744621875b06661164518858f10ee0c7416f807080cb079c22c83bb0cf6086a013c07500a6281c0128429086a186c31080791886312410181df00ca18845678b63085210d43fa87c70de208640398a85169e1fd45038acf02122d8c54e87091886210437186f7074a20742b18a290fa20d0c10a865f033a0ef4186858f070e0ec4083832f004e13cc27a875880cb30fc0dd80650ba22102032c2c91892050c2d88065055e08bc27386c480eb014c503802500f201d40498c3e817331240dd814318860ccc2e685a10742132a049cc490852310c0dd81df040618243088621108217442d8828b010f1094197858e80eb014c0128621140e186c56781090fea1f1c10c8b4f153a1c2431987f5159e2d8c37186f7074a158c3e880ff19c208a4428405380f2310c2a68fdb1f3a3e1c75b8de504ce03242f38537004a021c80c8fef01723124199845907ba17341fd80930ade39f418c8e6908223afc2de810b118e219430d835b0016087c2fb8381214e18843af906b03be1b6c2d080fb00a61fd42b78eb712c2076c0f98ef7086e1cf409840539d9a04143a484711fc609541ac8df900ea014a05ccc431892186c31082671d6e03242f385371d7e39f40ef80b901b630fc11140b9988611642d08c490db603ec7c382671d6e002c10f854d1f3a17dc1c085cd0c36429c3108ecd0406088c76a8e69082202e477b82a3033d02e683f8f9d1f0e41ac31888c710ca17fc2ec88b908e202e206dc7c70fea2d8c4b086d10faa20b419c88530bf2206415440b9806e036a043cc4318920ccc22c85cd004a10ec033840b1886116462485cd06660094308807903be1b6c2d0858f02ea0ee41db8141099602e40568087040507d642e8508826311c4098407b989230fc2a382ad056201ea098cfe30261014e47f8c49087e19cc02941df8a8e1e0c2d28c3e83ab) (q (ReplayFast.packedGroup 6 0xe0462483fb02b20ccc22c83dd02e23fbc02d8791078214dc318856d06b641ac36e90a71f0e01cc04d8609087610b480c830d00960ee408382911051026e62483330b9a042c1b882f705ce210a049c025000e312462283fb02b2310c199845907ba05c402d83c1049a17342b6843f00ae050432a84cb06fa13bc0de40879bf2041a041c3ab085a0bb41b840738c420dc417640718216035202bcc45038605d2025c84b0265001e62480071886151c6228459017100de0c0805b01c21b4a00dcbb906c5001e0038c4b189200946228c3f159e280436a8c43004e00dc03281090916006c38389330ffe03f410c86f703ce19d41a583c5144628a440e401b80ae40640038fef188a310c6f282671d6e032473481d70a6e3afc00d863f1d9a09fc6258c49004a30fc567803700ca009c8538203009601c43c187c680bb0db43314057800e312c5008c49004a311461f8037159e04240328c43004e1b543848ab907ee272c54e8a311456207452a82cf0eba07642be82190ded00de8358c49004a31146218c4b18164064003853f0a9a37941338eb7019239a40eb853700163afc00d863f04b2049c7ce8ecd1daa09fc61f8c0d1dee22e443585491fde17ec2ec8621004e429c3af907f011237e42d988db0a56046c2599093212a19ac584828f11be21fc3308732804f080c2b386dd0c36081424d80fa800f001c80c8c4b004a31146248acf0036080c02b8de504ce3adc0648e6903ae14dc0058ebf0c7e09640938fdb0702310c22c85cd1d9a3b5413f8c3f0a9a1d7c7ce8fef006e31240128c4300363fbc0039019188a080c02b833308b20f746f282671d6e032473481d70a6e002c75f863f04b2049c7ed83810b9a3b3476a827f0ebe41fc83585670dba186c0978089004e126c1e08df9005e111c2d980af07e21d242fd884b0bb219ac14788df02ca421c83988231fee11c47f14037a14e012c3ff8f87118e219401b84710e9216cc6fc805d08ea024c0418087033d012e1338eb70192075c29b800b04b2049c1c08ebf1daa3bdc45c884b08e200da003c025188a310c00d80570096312c6248de51cd230fc3af907f20d604f41338eb70192075c29b800b1d7e18fc12c81271fb60e04622854d1f3a3e1c46388651fde17fc6258a0f1082429c101833308b20f742e68ecd1daa09fc77b88b908e23f8c7fb886904a601cc21d840b00ce026c3088609188a15347ce8eb703ae3afc13380c90a6e18fc7c388c710ca3b3476a827f117211c47f18ff710d22b3c22c833304c640140b48a69082e2d8c3e381df0ca222b432f80071021026e46f860f0c2a08b42e9850b213e026c36f816e80e717fc0eb8ebf1daa3bdc45c84711fc63fdc4348253188a01cc06e882f07b612e2039cdf90b66236c33085cb0d9e1a34849909511be1444584825b02c1012e3848c4b18922b3c176833308b20f7430d8027009605e45078ab9120205440b68739069622140e383c501862a840b4814b0425015e6228c4b0c42310c624802518163fbc80c833308b20f746f282671d6e032473481d70a6e002c75f801b0c7e09640938fdb07023b3476a827f0ebe41fc83582ed011230346fc8ef70b6603fc46d884b0a5617fc7f185d91fee21a414788df0096429c0a3888c809707b4013401b9896006c56780a50932227c02586d10951012e8358c4b188a30fc00d80a501524064621854d1f3a37941338eb7019239a40eb81db1dee0d342fb85370c62012c7c388c70a9214fc7f785fb0bb22804075861b214e2b3c03286e90ebe41fc02b8471020e37e40398c451bca1d7c6258c3f004a312400d81db1dee012c62180a501522b3c032861b214e3e741338eb7019239a40eb85370c623e1c463854d069a17dc2a48fef140203ac02b8471020e37e423a86d5212642542888b630a42110c4d3814d002e0a4a039c60b0c2a08b42e9850b213e237c147866b10ca1d6c5188a2b103a1d9c2a54057a03214fc2a6907f20d612cc0398057006d012e625801b159e029424c889f00961b44254404b9bca3124835802520fe1d7c621801b189630fc62281db014a02a429f8acf09322804101804b214e3fbc2a68f9d04ce3adc0648e6903ae3bdc1a685f70a6e18c47c388c70a9203ac80c8065020a11c40838df90111041629f85fb20fe41ac259866b006e223402bc75b212642545188b0911f1012e622854d1f3a099c75b80c91cd2075c77b834d0bee14dc3188f87118e152462585330ace1b740cc84e5093a126c02b8df90782041c0be8371009611c416682f700e6424c84a84b107de143423e40a5988a310c2a68f9d1bca099c75b80c91cd2075c6258c3f004a312400d81db1dee0d342fb85370c622b3c3af8fdb0666173422c83811fde0f74052861b0c12322430890a71f0e231c432811518962b3c0828b631159045680c803708e2041c6fc805d08ea22fc46983db0f42080c3c888a306020b0c5b187d503be0e9c0af858f02f21d0c13a850d026102966218c49066611641ee8c4b187e006c3748c4503b63bdc5678eb71bca39a43af80a518962b3c0128c490e12283c55c8901020a1efc16e86a7152a1564451858b03b205a454c8aa102f20c4c0138bcf168216a425a84070cbe1bdc08b893b0d3902962408df904ae03fc05287050e1611242238ac507c20f9436140a5988a310c2a68f9d1bca) (ReplayFast.packedGroup 6 0x286413a86eb14a6013c20980a280bf31240ef845280b708ac3c340598c4201ec6058197032620e4029817080ab2b0450a88b080a70ccc076404d88b216bc310804d134e18ac1e0879106e20bb2026c6e91582348c3f58a5114322e64192840900ce032c20987d907c5012e4538a170af5006e75b8ecd04fe006a014c2c5032e189a00dc71b11b5006656787e90f6e0d92004c34b11f5001e6258025000e310c004804b1892050c2a382c9030207ec6228203003205642b6802908de11cc0268a0100360bb2026c71702ba054c1768485019e1824216841f03d216b40f28929073214c40364029800e310c62480090286151c01282c9030207ec1018029004a001c62180090592060402582030032280400d82ec805305740a982ed03d6007c038826c803731243c3804303b6014c1604019989231146068621006e060416481590a8e050c3b682bd120a037c1e0808705ee18e419f8329016e0c142e487428013310c6248007188a012c0128a010106002456a8203003618443048019051600a4562804d02ba0bb4139855904e217442eb8073055e017c13540299892009462280070096310c0418c3f0036006401486090c220a2c0048495040605641e08ccf15aa15b40528583134e13b42748863188a0a2c1db83b9040605641e08a0103b6156408c85d106060a44039824f0aaa0afc0a08791010207aa026ca010dd215642a58a2a80530ed41dd8a010ada2a743848ab9086a016454a892700b6028200cc01b0c1218440258c431892001c6228083004a002424a820302b20f04500856d00322b14237807502ba0bb401489a7067a13a43c2827100c21f82014c15d199e125456a8a01188a15b40de805b00aa18e40148a6506a6081c0368559009a174413c402989be1bac52a4019804a001c0258c431892311400484950406006c2b6801902b20f041d580a4803328046228ab9015210d400c830502ba0bb44d3833d0f09006e0258c431892001c6228083004a002424a815907822b54500801b005202a43748559073a2b142a58a2a805315b405782ed0359006e004800709de001c0128c450ada012c6218083189230fc0048495040605641e081bd00b618e42dd8c450ada06f434b83b114020f0454e842108620e2c17687a900f9002601280070096310c5008c49188a15b40148ac508de11cc00489a7067a0e4c35e820302ba0bb43c28061003618243f08803149d006e6248025188a001c004833f0096280419e8029158a269c35e8c43187e080c176815d0f0a01ac2b6839300c211cc237809b0fea006c2dd406b8f2201aa00dcc3f0f522b1400d87090842086c33d81e7068a0d1c3cc879702fa11940d280ac8013311401480070096310c6248093085a107c05c85cd0caa09ac004827c8173012c6218c49000e311404180250052024c21685ad040615b404d8a0102b206f402d8171159e019426f8a2b0dd617aa03ac6e91402295403a8a2a8127080c62280291886024c6248007004a11cc04d80b9188a310c01480931892001c012847308de2b1404d804b187e28040ed86e902fa295416182cd00e6193c14585c50606175a05cc0af07f5024e6248c45000e310c0128159013602e42b681bd00b6024a05cc025188a001c2b6802908e6026c0258c43187e020c5008c4902b22a7438480a90842153c2188435139a16b410182ed0f5201f4057c3bb076a0bb4101815d084a232c13885d700e61554160804d0f2101f662281bd0436016c33d8171063a05ec04a81e100fa15643758a290bd500a60258083140200a44d3807514560462052cc4500b6029202cca01157202a40ae820305da1e1200cc017003207aa014c025000e012c621809b188a15b4624815900520ec42c1805b00b20284052405981360e746228c430096026c3c78025000e15b41d883b5005230fc5008c490e122ae4054863305da057410181ad084a232c3d482710dd6089c2eb82fb00e605dc136819b00b207aa052c2750c390286304861105160ed40ac80a908760bb42d6815d040605c4465827100da02842eb8501028207c204dc025188a001c624815907820fea041cc49188a001c621802502b2020c0438c4518923034605862107f616ec10184b881270fec2dd8170810731146248007004a302c31081590ada024c0128c45000e310c62481590c42302c041805b04e9024e2c1833f07820e72043c3c1085e16b2041c5ad088901ce16180f480e30164465406d8e6e05d2030c4fb0a7a068a025c007004a31142b6804b00aa310c1dd806118920ccc22c83dd0f2201ae0ac83c10cc90186622833f0379015e30d839c8097312c0038c43063230fc62483330b9a0094025845907ba015c047840300da01840ed82ed04060a2202bcc45063230fc62483330b9a15b421f81db05da0574101806b0c72016c02b8141084e132c2f085d709d2150c0f881bc80d7311462483330b9a15b432a878b02ea015c09d805b0675012e6f282671d6e03240038c43063239a40eb853718920ccc622854d0ebe17347ed80250ada0d6c7ce906b1dee05641a686310bee0e041fd845907820f743c8817100b63fbc049880b011e019c0ad8403081e01ac030809b0922429c04183b91f0e01cc0388609087610b41489019021a021c025409b9fb631142a68f9d04ce3adc06483191cd2075c77b834d0bee)))) (q (q (ReplayFast.packedGroup 6 0x15fc50a8a1701f213fc09a84ad00eb05140e0405b8d12016a02fc32700bd00de1768459030200dc3128217036e1e1a039ca19141e1d5a038c18f0bcd01be18c8c3e80d71414625406196c60be43fa832502e623544d183e50cfe1dac2b4404b989641fc7f7857502ee012c03f88d480ab258402a405f87b601ba02ec159029d016e3ca862306e9016630d81be80ab22243ea86e910aa0974473829480173b346f28df90466002a029c2331da9011e5b187cb008e2bb2027c3fb08ed013641183d1000d004e07788890025011e1b389a30ce100a6365858c804f3384321402588b60b4c0d3402381d215d2010c0d901de0a3200dc31102e5004e3ea89610c99002e76a8224800f176c25740058e8a21a2001cc050dc500066258c49004a001c6218021000204dc0028a0100050016000800715820094010800b000a0bb410182d50dd612f2005c0250046001c000800b002605ec0898a01158201943018a2a802731240128021000e310c00081370016004c2d7801a804730fc38b401b84060bb40ae8ac1189204dc16a8acf16c2008c37586f10f0e09a44e0879109c2011c1d7401394022b042d7828700aa1ba4323888b067207640b9886f0ef6130c0658a6114ba2ee45118a29169a0a7424188bb0cf21d2c137873e8017001c0008025188600843108ac1000a009c6248025000e310c010800102b2003c19480131bca099c75b800b1f0e3bdc1a880c906e618c4255827f1d9a1c5c73481d71d7e3b5445c8f8f0dc21ed410182ed02ba2804560813705b24064853835b0c5600a41fd833b134e37e41218f9b0f0a006c42b85e9021e20ac1b0402784060bb40ae8c4902b20f043b6802385aa1bac1448269046a08c427084d2800b000437d8006800300940038c430042000418c8c3f189204dc12f4003981a0dac2454001800e2b046248c4300a60094010802705da080c0018001092a1e4400289a5097a1bac14f40059892333c22c8319187e0ccc2e6892b00b6132c3fa8514800300846218319000e009c6248459187e16bc19985cd000a00041ed80471219001662485cd1886008432a8de504ce3adc06483191cd2075c29b8ef70c623f6c7c3827f1d7e0094003802700063b3476a88b910363e3c10182ed02ba04dc853800b043e12ac1c0805302b22b047f78c3f06b641ac3c88023009a01641ec8a19087619ac80c828f014e3fdc4d2804f1fc61e1433f824300ba001432580e2808f2b3c5b083650ff604d2001cc4905da11640298319187e16bc19985cd00aa0ce40018ad5199e12543d086c30f2224ac50b805b03b2157a001c055063230fc2d783390dd2312417681591582116419985cd0caa017c00783db0b3a1f3c19186830812269c04a81750d7a29440238003064a044c06583e280bf31242e6865500aa0c6461f85af06721ba422c805306661e440118059143221bc0b587030355016662485cd0caa116419980671256016c3c54027989200946218021026e429c7ed8f871bca099c75b800b01920c6473481d70a6e087c77b863109560e0402981591fde116400383330b9a0d6c3af906b0c4201646058df92032041c7c7881b0dc205741768203009a12541fd83db0b3a1f3c0138f9b1f4a036c27b84e304e208e4267404d878212e2013cc4902b2014c18c8c3f0666173432a804c804705641e087910cc9008600380251892008c01080270e2e033c1b58722804f0094010871700c23122010c00716c22b3c0118c43004a312461f80211582269450081250166017c08080270de1017e4e08b61159e2b044d28a01066a0494059848b00ca047c22584a90d8e1b943378a5b0f2a288c40e40219f0e37941338eb70016032402f8373043e39a40eb8ebf0c7e12ac7668ed5187e001c01182d920322d84567827f20fe310c0128c490c4230045fc8c0d1dee0bb410188b91f1e1b843da806b214e3fbc56089a5140214fc19a8125016617ec1aa86030fae1abc32b86eb14c2297413980030f2a1a2c33c809707ce09ec0ba859b004227e443283ad07d224ec516831c80d7080c07d8199008b0ca424d804480c3186c067405d9d6e16ac3fe84a301e2017202fc0230df6001a025d06b0746195c18a4023a0fe1d7c7c38c43000e00948358c491bca173419984590046429c5678b6100960cd4092875500be3fbc1338eb7001603241b9821f04fe3b347ed86211816303480c8ef700b21c5c3188df91cd212ac2d981070702236c7c7881b0a3a1ff42ff8fe30bb23fdc434828f11be21fa02fc05f00c22d845678c490b9a16bc37889c106ca047408f85150f421b6c033809f02ea04a43394061987e050c2a384cb0a1e018202fcb61159e11646248333069230fc2d786f113820d9408e811f00bd018661f8203059206c4128404b800e2d84621845918920ccc35687e900322b044d28a170d2202344e389ed08ce22aa011cc431892014c00380250f5e01c456a856b02f2008c0368c0d00d62b0456a804b134a0ccc22c85330b1e186c3ab8b610892286441882ff07360182038cc490a66116419985cd121a075450c808f1582100c20c860280db0bb40f6406b80961c545078ab508f205b446c84970ab205a40a58a951542084a030c44b0221017e3d081dc80b708fc02d404f82ba080c62485cd0caa056422c80dd06660bd4459805f047e08c42018405109a) (q (ReplayFast.packedGroup 6 0x312402680470c42322419680771dee379413383e100f21d7c6fc807103c63e1c2bb8631095628047ed8fef2032001c76683fb006e39a41218053102a002c40d8c4b159e0cb450b8a1503b228047ed893d1886153419984591f0e2d8c17c803d00fe04d47ce906b0db61ad42ec84370a5e19ac7fb828f0041016e463907f10ca030c6258acf065a285c50a81d90432310c1998b6305f21694051813509522d3c835858f01f617641dc805b0746029c33480f08097310c5b0839b026a163a010c8230041011e03b8c43009a31241998c4b08b2001c240804b07c20f6c01b805d127a310c567845916c60be402388d5090601fc0bb86cb0dbe00941f289a3158a2bb41ce8847108a1c2c243407f8fea023a02ecc43009a020c003805d1891012e03f8ef71bca099c6218459009a12043af8df900e215dc3188f871d9a001c62480770e2e39a402988150d9a1a0456284470e16078c2558c4b06ce24f47f7854d06662b3c80c82f90fea03ec01e8f9d0d6a20dc061804701123f6c025808f80b612243c1858e8113280406786ae808f1fd402386750a4d01fe0038c49009a310c041805c80fb1fd442c81fd036a101a03bc0070e2e30fa026cc4b00ea013200dcc45064a112c00d407585f203d2026c0070e2e30fa010c0db116e41fc467835b01dd006e0928110800f23cc6258021000e0be45678c4318920ccc3108ef71bca099c2f381e30aee18c47c384ab08b240643fa856f16c639f4766875f01c60d9c00d854d01123fbc6fc8357041e1b34835804d18863fbc2a683331f0e116480c8383083a013c1de805b20fe03f426485751f3a02dc35a85d9106e03aa026ce690a2e1f7c05780bb0bb200f433080a9000a3fdc147804d01d100f65b18c43134a112c46480d71155009649e8367095218140b9402180422b3c62540219896310c0038c4906661fd422c8b63026a163c36d8fef20d63bdc6f282670bce078c2bb86311f0e12ac80c856f1cfa0be400d807f0a9a016c7ce84370992231c05b85d90042001c83590191dee379413385e703c615dc3188f870956310c2a68fef016e176462483330fea11645b181350b1e0edc012832d14020f847ed8875007a41fc33680f0804339a4208820f0d6a20dc335828f0fba0cb40658a01045a3f6c2e9852f016a0352005c0b911ea206c8019005101607dc107400791e6001c3858c4308b230fc5b187030e0a0f5c00580210c2218243108c4b065a1c7c50083e111a61f44402889308de17c462481a905361b6c01e833300ce051426b8af48043310c003870b08b230fc223808307b61fcc16482b880171c1438183d70e16310c22c8b63188a16e435d80df134a2b043e888910ed60a7c25280bf0616312c3c18395112615fc03a829a800f310c22c90191cd630fc77b8de504ce179c2bb863103c639f476680210c221824644862118962b3c7c3832d095628041f08a15142e3f6c07c87ef0be2161c5628c49066602ac0038acf16c6112c06c83950fa2224c14d86f30352051428184ca800f31147ce854d00f2231c4328fef1bf203ec05c875f00161ad429780051fee0a3c132803d20fe001c06d403d98861164199841d07720f3c1fd807d042e00740aa813f062e170c275803d0982171c140403d85ca09c2010cc4308b230fc624808f0902312c0518367159e3bdc6f282670bce078c2bb86311cd61d7c00584231bf23fbc027907f007a15342a38333203239f47668f870b42107436683bd20d603f47ce86b500422b14559868107c21adc46a8bf90a36145c33080ed0191008677b8de504ce179c2bb8631187e39ac3af800b1f0e1b340f184231f3a1ad441b80c30bb237e473e8ecd01f603fc7c38c3f1dee39ac3af800b1f3a1ad46258acf1bf239f47668de50a7e16045de866b042201dc1478021015a03a207fcfdb0a5e00147fb828f000e03a2056c517104619840568ff681fb0e542258414811f312c62289a51886151c199845916c616e4046808f0d2a2b041b380f513820f3c2cb8183083a19c4313891d0e3903ee3c981c8800f208c003880b0b82043a07ac3670d75036e358860f019608b42e9880701b503c646f87dd01df032c06a88e281d322dc46780cb047a03a42e940ed89921f344a986aa81d719ac305828f0196237c06a88d081d3035406d835b20fe1972071c4c519c207fa013c1ff0539008601080270ea1037e402852901f103665b589c708a204ac1af40cf927a089a066cfdb0a5d032641b80a9000a0a3c46f80d501763fdc2ec860b019208f4067909b009a1972009c0d90025016e33c805a801b003406640dba142231206ad09f1189033e853855a8197429c30a40c9a14e173a061c5490bfd02ee2da85fe81730e042ff40b78a9217ea059c5b50bf502be16886f4815b0b447f240a98b563f92004c0091895029e41982b2814b073c219406580ca312a012c6090049028e5618346814302ec621409f8c421ef204dc32100e5025e13b8c4a81270f3c313408f988a2dac34a8ac10f19006e1b38c450896006a010c68500421d42043c77f035d01761fd820300ba12e2027c08308b2013c0c580e1006a1b4c1ce8399071d020e06f85ba81031a3c0e9401b988a1b5c4cf801a80ff1fd41b388dd09fd006e1b3801a80fb151c22c83fb0b4200f444e862908ed01ee62586b700e62dac62588890d6e) (ReplayFast.packedGroup 6 0x312a01dc0a3189500d61b28c4a804f0c7c6254023878a312a009c3ad0c0500266068acf0002280404c860107d9000e0018c0d159e00241b58498801328040008005000631246228c0d04060b2c01d87c7006a23f42e88840800728040098023188a081407387f112b6000c00440239402000400983fd0fe2256c5b786950fee048c0224013940201ac30d8c491402010c000891b122a0ff46218557158a008c0008c43122a246c30d8c491402010c0098002804731140118b6f004e180a011cb6f10920ff40004013840a155c56286a900131a3c1bd80228007000c38c8925123e23ea001ca0112b61fc410287f7000608143f88b6301c5000e14e802307860d2c00984c700062fec004401394021fc44ad86af053a008c56283c302320d2c4d384c7077e0802001c0031402216442d885f032a1abc01183c315660d2c62b84c7176a004a026cacf0389012e003880f0fea058a023c9a50231000e5b68002808b2ae4357401f8696312a00ec1430e21005e00b801d003e018a020cc490a6a050c04e869a807b18846068698806f302c6254021987e050c1648c430c6a0084050820c80530b2c0148636806b1bb4303402d941e312a014c0910031009616586868043310c00282cb187e061c0b18085031602840b8401b86560fe200cc20b0fc90006000800c80270a941cf400d801a004c6248019004900360038c43001a312409b8018801b006447980131886001c30d808308b2003462289a5158231242e68b6118962b3c1b3808d0036060c3bc806d112e09d412087ce8027312c44780071886026c035400d9892003462180070a6623cc00c874d0c36127424d83c1050a01b2006cc4b111e001c621806b064201ca002c00d000a312c567862100262ef403240139892167c621400d800a312c5678a190c420cb2002c005188600fc2308c490c4900160028121005a30fa005c6070f3d00160028c3f1886118409087f501a600d43d8844918962b144b08013107e1af2002cc4b024230fc73481cb07ea39f40e680d3008a0e44567832d181a3bdc3188f8711e6310c0638df90042219c2308449158a078c255854d20320be43fa88e9001a2ce4624804b20d600dc0028fdb0d5e1fdc1798376800b3e1c7ce86b51886011c0908e7d039a3bdc3188fef01a6002c40d85d90a5e00147fb828f01d2208c0148376806f271c4e08364801b310c2308c3f11d216dc479841b07b600340908e6903960fd473e81cd01a60e44567832d181a3bdc3188f87018e37e401086cd08922b140f184ab0b0a15346008bf920323fbc3fa8c490d66011c0258191070a14b410b8041077a0e6c1cb82c71f3a11f435a81a5106602cc41b866b051e099402685a920d603a401e8036809b1dfc450404b988614f4477404785ae06ca022cc3f18960be462285b9138e27041b240238fe2256c07240058cd6008c002403d83f207d201bcf871bf200847ce86b51fde10dc4118ff70a5e3f6c29386ae806b1fd44b08b630faa0b8c16e802d0fee20b407987e705420a52010cecd00422052016c7f516c6038a014c1ef10660b92010c5df1cfa30fc734856f10ce141a00cc8f318962b3c62180070c36020c101855106ce0064010870b0e0a0e743ab8059158a0f6c61f877f00c206bc62440219886312c00c8acf000e186c0418b63189214cc19985cd006a008462180070c36312c00c8c490a66020c01681430ad6114a010cc3f127a1fd407180210052286448b88e10162120a014cc3f127a312c567800711aa0cb42418b210052055a00cc367188631142dc807500de006201acc43000e020c02f8086805b001c0c68c4308b200d4070838f005a0e6402b4025800e04bc0cc861b00da151400380451885001633580050a7e0332003c001000e15446254019934a0ecc225400791e6001c621801901ba312c5678889004a30fc17180370c420cb43d08a1700f21d0462240378032001c0128c4308b2120462280dd158231146258acf100230fc1718c49134a2d8449e8c4308b200dc1f0865b0dce112c3598111038201f201bcc4308b2111a012c00718962224567801901ba310c62480370c421e8403c8025188900de62184590032120462289a5000e31242a3833318962b3c40083370a0604e4049402580f6200200cc007188611646258677159e22241b38c4906660064310809f0afe0f2c3d0840517762edc04a8025188611640038c4b159e222400c86210f4232242268ac518920ccc04f83670a8e00da012cc3f05c6076401282190dee2d7c22140378cee312c56788890f42019c20583cb008e04fc3f640199886001c6258889159e1ba422c804b158a2acc561844f07c21e8432d809717f2006461f885506ba1fd447288bd0cbe074200cc007189600640258ac5073a1c2c62480370079012e0038c4b06ce1ba41f2804b187e20d417184a90101012e00386e9189600641f28c4906ce00dc023cacf0dd22d8c3ea896101f2040c02a403d959e2d8c4b086ab00a900de621804e8033001c62286e9158202346218c4b06ce0f9400c8835063230fa003c00711e50086621845910ed001e7c38ef71bca099c621901908b2312c5678c49066601342a68fef00ee011c31086110c1232241968a0107c2285450b88d31fb601e40ec8ac51bf21d7c038857703c618c4255804b1f3a016c6218c4b159e))) (q (ReplayFast.packedGroup 4 0x13c1c480a5000d004601689c3188600042308001188a001410182cb1082174400b8c4907da0294003400d8002004400a820b0019002e0058c48801f000400780150ca5004e000861b0189002e09d849d0e5900266248007187e14d443981490286000416d800900820634015400981160152003c00704060022003c2cb000d0026621800708c23124014800b0006310c0038c3f007e17c4026814303721cec00480488017310c0038c49009e00e40058621007a015c02982f3054e012a005c02910e6310c6248039000a21c45b181350ab217441578871005221cc2ac85d10086001c02780210432002c014887310e21b5401d8695004e27045608047006a004c3548a5f0fa2254c2f1400b80163112029c0070c42034c15d404b800e11845b1802910e61494354804b187e050c01f8547037214ec42788530d121f2c357404b90e61fdc07186ae807331240258c428053013462480070052080c1c44029800e310c2348c4906661da40488c43000e117462480290e5200cc01c805280330b2c00c401b87b6006a02bc0070c421d8a02ac27b048d009e05e80c1101a009a014c0050051014e16580f68033001400c404f800a1792006c77f0b250016002800c809b001400640038006312a004c009189501160018c4a80870134625403d807a) (q (ReplayFast.packedGroup 3 0x3a008c2ab0019003e0088015001a000420d80d308c20244041800f04ea004c01980250f45003600380110002080c069800d0c36164c0d08652802b311462480110002001c00a800d0406034c30d859303421bba00ac001000e117400a849b07b60cac1a080910b9a005c206887311d9005600c80050029006600080110032034400d80050596080c00085cd0712024401487e500d200bc13a80508033000404880188037006c00080910031006e000833108ba02442e683f90f5616fc13a802302f2007c03540178036000200ac015000630fa00ac0010039004601b8015002216e200acc43000211a410180051892) (ReplayFast.packedGroup 1 0x1c6248001001a002c0228c3e80030034005800500020044439800310e202643008009010a126c24e8030801700a4621800b002a003430d8ac10e0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4008900080100000008000a0000000000400000860040008a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4008900080100000008000a0000000000400000860040008a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4008900080100000008000a0000000000400000860040008a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 59, 74, 85, 86, 91, 114, 157, 159, 175, 204, 215, 228, 231, 235, 246] 0x4008900080100000008000a0000000000400000860040008a0000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
