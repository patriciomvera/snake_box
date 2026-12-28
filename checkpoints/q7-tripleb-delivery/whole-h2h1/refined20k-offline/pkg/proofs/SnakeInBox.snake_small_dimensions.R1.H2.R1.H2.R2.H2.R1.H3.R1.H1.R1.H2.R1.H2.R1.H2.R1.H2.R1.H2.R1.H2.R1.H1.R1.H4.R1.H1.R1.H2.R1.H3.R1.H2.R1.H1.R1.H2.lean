import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1b434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x13225c4a889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1e61dc39863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc758730c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xe35bf37c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfa1d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd65a5348)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11b806)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b44888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xf05d9256)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcf597242)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21b43284d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1298a2)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1cc32863)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e43b869) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c436831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5602c)) (.fork (leaf 0x12e25449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf85e925a)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ca1d432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61ec39833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xcb58f240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21b43582d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x10e1b1) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043c861) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe65c5250)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x114a27)) (.fork (leaf 0xfe1dc39867) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12581a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de39c53867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x10d18f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf45e1258)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b235464859)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd2d9e33a)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb355f2bc)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xecdd2254)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61b43584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1ec3986b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe05b924c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc3d802fe)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xfbdf025c)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xd219422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc31853) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e22c456891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe45c1380)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba15426845)) (.fork (leaf 0x1111a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd85a9248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb956b236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf25dd256)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1dc37867) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21d439865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd159b244)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3a4728c5)) (.fork (leaf 0xda1942682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb155b2b4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeadce252)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021e434839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdedb624c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x13c848))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6704e)) (.fork (leaf 0x1aa25449815) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12e8ac)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x420740c815)) (.fork (leaf 0x17e27c4d81f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x20220430841) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe75c738c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c43786d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x107147) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x85)) (.fork (leaf 0x14224447889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12d82a)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3746d89b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ea1d439865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd4da2246)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x112a23)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee5d53a8)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61bc3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021f43d86d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe25bd24e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61dc39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f88e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14b866))) (.fork (.fork (leaf 0xd219431845) (leaf 0xfcdf23e2)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1a432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x12222408809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1e61dc39853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc8589310)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x148689288))) (.fork (.fork (leaf 0x10c153) (leaf 0xe3dc037e)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc53827) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de3ac7386f)) (.fork (leaf 0xea1942a835) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x124898)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c71867)) (.fork (leaf 0x1de1bc3584f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023f47a8ed)) (.fork (leaf 0x10e18d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10815f) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23646b859)) (.fork (leaf 0xee1a433847) (leaf 0x131832))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c629c51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x122894)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da39471865)) (.fork (leaf 0xfa1b43284d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe9dcc252)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43b839) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdd5b3364)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c434831) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5b036)) (.fork (leaf 0x1aa2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf95eb25a)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x121812)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718a3)) (.fork (leaf 0xda1ac3284d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x20220438861) (leaf 0x14585a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe6dc6250)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c4778ed)) (.fork (leaf 0xee1cc33837) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdb5af24a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x10716f) (leaf 0x126645274))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x20238460881)) (.fork (leaf 0x11518f) (leaf 0x149862))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf55e3258)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da394668ad)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123896)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea39462865)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4561234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xeddd4254)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x116a2b)) (.fork (leaf 0x1d61bc35863) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10317b) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe0dba24c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61d439853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc4d82302)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfc5f13e0)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ca1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d632c5586b)) (.fork (leaf 0xf61cc29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e22c456831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043e879) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1288a0)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1101ef)) (.fork (leaf 0xf21dc39837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd95ab248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba56d236)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023fc778bf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x1ce1dc33827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xda19416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21d439835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x138840))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb255d2b8)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12a824)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61b43582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144681286))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc357f23c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x73066)) (.fork (leaf 0x1ae2644b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfb5ef25c)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xba1540e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xce595242)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d239c728e3)) (.fork (leaf 0x1762d459893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe7dc838e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd219c32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c4748b1)) (.fork (leaf 0x10a177) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c436869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1a224447889) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf75e725a)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf21d432835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd5da4246)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb6565234)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12b826)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc3584b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe2dbe37a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11620c05803)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xea19431845) (leaf 0x12f8ae)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1a432845) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc29833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc7d8830e)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622b454831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x108153) (leaf 0xe3dc024e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1722d41c835)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x124818)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c638a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb7d68236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x110a1f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10415f) (leaf 0xf0dda256)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1ce1bc34867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c629451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x122814)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239471865)) (.fork (leaf 0xe21b42682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18624c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe95cb252)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021e43b859) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021c434851) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5702e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf8dea25a)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ca19422825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe618c29833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1b435865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043c841) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5388)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1161ef)) (.fork (leaf 0xfe1dc39837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12589a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xbcd722e2)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e460881)) (.fork (leaf 0x11018f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b23544c859)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1d439835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x123816)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da39462865)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11a804)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xed5d3254)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe05b9370)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61d439863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc4581300)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfbdf03de)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ca1a432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e61ec39863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622b448831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2022043f879) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x128820)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xda19426845)) (.fork (leaf 0x1131a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xf21dc39867) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd8daa248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xde19c2782f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb9d6c236)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12c828)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23646b899)) (.fork (leaf 0x1ce1dc33847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21d439855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1da3a472865)) (.fork (leaf 0x1da1b43284d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19224444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xeb5cf252)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61b43584b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec5588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e638c59873)) (.fork (leaf 0x1021e42c839) (leaf 0x143856))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdf5b724c)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1d439853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfadee25c)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x12622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20238440861)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4768d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c437831) (leaf 0x13b846))) (.fork (.fork (leaf 0x10c147) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7)) (.fork (leaf 0x16224447889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12d8aa)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10e1ed)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd55a3246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239c718c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x139842))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5d64234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeedd63aa)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe2dbe24e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf61dc39833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc658523e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3646b897)) (.fork (leaf 0xea1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1322240c809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d638c658ab)) (.fork (leaf 0x1e61dc39833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x120810)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c456831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3b85f) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe45c124e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x20230440841)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ea1d432855) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd7da8248)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb8d6a236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f18d) (leaf 0x148860))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ce1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd0d9a244)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1b43282d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb0d5a2b2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea5cd252)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239434865)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021e434859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12689c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11e80c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12e82c)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x121892)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d639c71863)) (.fork (leaf 0xda1ac3282d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x20220438841) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x108a0f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5)) (.fork (leaf 0x12223c46889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf5de4258)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1141d9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xea1cc32835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd45a1246)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31452865)) (.fork (leaf 0xe21bc3382f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb4d62234)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee5d5254)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61bc3584b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x104a07) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12789e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1e61d439833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11f80e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfcdf225c)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ca1b432825) (leaf 0x130830))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec39853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b43584d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2022043c871) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe5dc4250)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde19c27847)) (.fork (leaf 0x1722a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1121ef)) (.fork (leaf 0xf21dc33837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd9dac248)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de39c63867)) (.fork (leaf 0xfe1bc2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbbd702de)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf3de0258)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd259d338)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239462865)) (.fork (leaf 0xe21bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12a8a4)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdfdb824c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23a473869)) (.fork (leaf 0xf61d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc357f2fc)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfb5ef3dc)) (leaf 0x1ea3746a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xea1541a815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xced96242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3ac728e3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x129822)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21e434865) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e43b875) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c436851) (leaf 0x128649276))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4e01c)) (.fork (leaf 0x16224446889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf7de825a)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d42a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd5da4346)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12b8a6)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec35863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822c4568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021fc3d877) (leaf 0x144858))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xe35bf24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de3ac718ab)) (.fork (leaf 0xee1cc31853) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758723e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12620c09803)) (.fork (leaf 0x110197) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5616a84eb8eea27b2271c9ef0402138a274c16f097a0772272c9e70cc61c3a227c44f13d5138e29b852289c327a41a98a4f069d0d4e1a989e889bf1aac4f744dd85c215b226dc51f13dd136617a82f1054d132620b841f016e110c15544c793c605bc25e831889030be424044c585a61a8c3178626898305bc21844bf93de1a8c4c2896e8973058c12944b585a618bc32f862689671db440644b190262a4440844ad934a2032253c1d513c5126e44c889b055112464d289ee8913216c43189fa8907206c241448590a621344fd444f889e1fec241c81f0559120617b82a688ef1554238c0a3049111ae08d811d0555114e1298a37049d113e4f587f7052e1fea226c37d06f60a9a224c3bf108910be1ac835f055510b67468e9c86730ce4663442b86723312214c3391985109619c8cc087d70ce465f421984322f5a1e9c21917a90f4610c8bd2879f08645e843cd84322f3a173c2e717910f2e1738bc687930b9c5e243c785ce2f0a1e2c2e717810ba61748baa87870ba45d443c185d22e9a1dbc2e917490e961748ba287230c8c5a6438d86462d2a1c4c32316910e161918b4686ff085c595430986122c6a1bbc30916310c2e1858b0c864b0c2c58542ed95fa0c941768aee86e70c94575435793b21d6a1a3c9dd0bf90d164ec85c285ab276c16a43438c221c4a19fc2c90bce178a19eccdb0eea337219cccbb000232f218cc1d113c50c164f1830180b227a2177c08f01090bae44e889f055100c6194803106610ba65cf82d317410b9e5de8bbf02e3278c0b842e5975a28bc5d7421997960b6c5e640f181e22dda005c00b170e2ddc172800b05f60c8c5c38219167a2d345af800b17122d9c5b842e596a2289c5a9421996ee2ccc5118b3480170ce410c8323169e0bec5a0831916620c2459082e905ce0bac177830105ca002c74d8e991561002e0058abe85cb0b94566430186022b5a177c2ef15c90bae1758af485cf0b9c58242e9860a2c4a10cc32305f6085c184830b16c62d945a88b53169a2cf459f8b33165a2c6c586833d05da0ba45768aef15d22b7410c8ada867b2bf407c8af686732d9c5ba4325864a2b641628ada864b0ba456e432396860b5c5a242fb842e0c64597421786460c9417d82ed05d22bfc5808af915da2bbc5748add042e2b6a192c30b161d0c8e1848b1c86330c64185830516210c661848b1e86172c1c0018b0886132c541648b16860b0b9c17d8b0285cf0bac1738af285d70bbc1758ae285df0c041778ad486030c041828e991d2e2aba182c00b15790c061728aca85f70b9c1768af085cf0bac1738ae085d70bbc1758ad285df0bbc17d8e971d2a2ab217dc00b15750bbe1728ac885db0b9c1748ade85cf0bac1738ad085d70bac1768e951d262aaa176c00b15710bae1728ac685d30b9c56782e905d63a447478aa685d7002c55a42e985ca2b0a173c2e705d23a4c7488aa885d3002c55b42e7958a0b964ed8ac08017275c5594009801229bc00542e3801229b400542e1801229ac00542df801229a400542dd8012296c00540078012291c0054005800a282c00342db800a282400342d7800a281c0034003800a281400340018002280c00142d38002280400142c9800227fc00142c5800227f400142ad93ba27644fb42ab93b6275c4fa42a993b227744f942a793ae276c4f842a58016275400442a39396002a14fc9c500150a764ae800a85372564005429990ee002a14bc77d000d0a563bd800685271ddc003428d8e82000a141c73f00050a0639e800284ef1ce4005426b8e6e002a132c7350015091e32c80068487193400342398c42000a111c603000d087e3008006843b177c00342198b6a000a10bc5b30005085600385ad0009084600385a70009083e00185a5000107ee00185a3000107de00185a10001071e001859f000106ee001859d000106e6001859b000106be00485910015069e004858f00150696004858d0015068e004858b0015065e2c380088317160400441898afe00220c3c579001106162b480088307159c00441818aca00220bfc563001105f62b0800882f71374004417989b600220bbc4d9001105d61e6800882e70f2c004414985de00120a2c2ed0009050e175800482830ba4002413f85ce001209ec2e5000904ee171800482730b84002413785be0012099c2dd000904c61568000825b0aac000412985520002093c2a50001041e1518000820b0a7c00440fb853a0022060c29b001102fe14c8008817b062c00240bb8312001205cc187000902de0c28004816b060c00240b383020012058c17f000902be0be8004815b05ec00240ab82f20012054c13d0001029e09d8000811704e4000408381820012040c0bf000901fe05e800480fb02ec002407b8172001203cc0b7000901de05a800480eb02cc002407181620012037c0af000901b6041800080d70204000406980fe0002033c07d0001019603c800080c701d4000406180e2001202fc06f000901760368004806301ac002402f80d20012016c067000900ae03280048053018c002402780c20012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c6e47089ec85c30b844df471191ae27b22bec2e30af91c3e07389de8e1b1c344f347098e12279a303c2d70c0d1c0e3fe89ea8e031fe44f54347814a0d1a37fc001055d1bf63fd89ea8df30b7443e46f785a6051a1c9c39313d50e5e1cb89ea87330e644f5439d873a27aa1cdc39b13d51bce164808481c303844ef40eb81d6277a071c0e313bd039607289de81d303a44ef46ed858a00ca0ebc1d713c510ce21989ec887710ec4f64439887227b221bc43713d9063616d818c89cf0b7c27341d383a6278a375c1b513c101ce0018072836306c44f04647836e2782313c17113ba191a150c2d30c4d001e00382a0869b0d344f446778cee2782338c67113c119e633c89e08ce719cc4f046e785c627221aac35513d10d2e1a589e88dcb25cc4f746e18012273a36fc96d13dd1b7638789e68db725d44f746d992e227ba36bc96f13dd147628e89ee8dab0b242f145898e16279a1e0c70713cd0e26004858886170f041858b95171a2e2c09189de86170e244ef8b6716d60c2c5a880c916a5166e6bf859b1b0106ce0d989e08da70bf417f82a6895b0b3c16684ad13d91b3634584828d97278c0cd8169063107ae4f1816303d6074a364c83f152a2112362c28900a60432274c3e1054d00ae030802b09d11b0e48b8a97121d195632a8afa8a7314e473046c18a72397a1c4c389170119163228b2683a3074459b46bf927a245a2edc25b04b20aac15e85db06611aee1188a3104691ae671d89451c791ac60ac80bd04651abe69783611a611ab662f86eb18c11a966bf88211b011a8e14888670d23187c087468f865204f4195468d8f462102344cca10522327a342cc6d18de317c6308c53148a312a33fc9df01c62894070467d90aa214417983288ceb1844383466d8e321c22333c16f087119961988a0f0659197e053808b0631196e16083948cb30b044f541d983b2278a32bc985131227ac16084168b8b121442245bd8582151420b4435903a20644fd43a9857a110c20d438d93be03ac50780e686ff0b0429a841686d3095c12843518986064c24543238cbe199c15442fb93821712148c29113c50ba60ae85b285cf0ea441089ea85cb0d444f442198cd219ac154421787ba125420b40f1886a27b2077c2c50b79032e69783691a61002e172865704320b9c1848bbb05d20e341bf800b042e0bec1918b9b17162e745a88b6701de2d445c58b230196277a077cb2b167e03c45a88b8b01de2cca078cb4d16762d2c5b08b7101e22e0a1bfc37f16b62d9c5b7438d96ce0e345b88b8500162e7232bc64117c90b965fc8bf70cae2f9c1728be88caf0c245db83cb07a60f0e3208be286130f0c32b8389170a0c241c68b728caf2e641c48b7f16ee2e5c5c68a2917150e261848b6716dd0c2e1768b5686130bb41bf8b5c85db0e2432b865906120c2c32a82ec8cb31914594465783a22ce232acaf700b62be2329ccad000e32ba328cce9000a33aa327ccf70f4633e2326cdbb10ce36e22a0ce31095638ca29cc5411cba14e472d45418a8227ba325ce7d05c639fa1c8ce8500123a1a1c6c37f16c20e440e882fb16790dfe1c6864b0c8a0dfa325c1d11675191659189df01362c92320cbd913ce19b45ed433d93d2337466d833d05a227b231cc25b0462024c4ef41d593c6078c02684a683a32ccc0528b34815b278c0e880ad03a918d6495891088b3383c22c8e108c5705c405286d304910de63fe89ea86df0de41b782aa8c4b25b44f7462380de01d41174621810601f411745218a4227ba30dc9e9085e0aac02784e08c3327bc4d2889112d91816444888b0551180e33a89e08c0301541a545fd8cca279a2edc25704b20974155836b0bb627e22fdc1fd03fe0a9a2f6c3310062107c20b81450bd917ce4c0888112e917b605b82aa84f71c8413d89e08bcb04dc15545e1891e12644fc45df808627822eec46b055600fc07645db891e0db4198405b80b6278a1fac443088a0aaa1f9c3f507e60a9a2ecc9e906a228541aa45d793d61fec54587fc8bab10bc19545d38fee27aa2e8c25904a1173e124824f015e173612d82aa8b97279c38786190e11172639089df0766170e04c80e28b7709fc38445b99c1e23b470845b7885e0d4a2dac9250f1624422d9c22f143608ca2d8c44502ae106a2d7c5190a0a09222d6cd550fbe355a2d5c6890d0a27ea2d4c6870d1a27ea2d3c9e313d215ac261855d0696074409b80ad055516964d289ed098d168e35486a70b431e24154459f8f1221022a0ce5b1cba15044c389ea8b3b279c39486ab0e19166e4178829055916663c5889d1221165e2a283948b2b28cc0eb4593912a224c154434f869e27a22c8cc151855097e62f825f18c1163e40a8a75101d16363ff89ea8b170f742714587902a29dc409445f88be27e22c2c65d0b0718c431345819c8a0b7c723457f8512045a2bdc2ad0ea21ffa2bcc865096115de51081108aeb35446b345739b8e0b746e445699cce15a228fc5370a3d15b652c852285b3135c16c456b93d2130c1a745138a2639c22b4c5131cdd159e1eb855e8acb268439689ce8ac7198c48b456193d2130c1a8455f93de1554271455d93c6130c25344af85be12ba2adce0f088e3842257c48d087e12bc27345419cb6151c72e45139cd60b8473645098d6a1acc15445038d621abc15444f78cc6245a0edc1db13c5) (ReplayFast.packedGroup 6 0x87433c4867924224ac4fd48618646244242ecdf11c0e386a42cc2e70555215e71d84cd1c79213e21f89f8896f12dc4f64847987a314a421c5e70da920062f58800896f10fc25b84388af727ac22784830bd615ea41bc53b0a3920d624b8350906317d436a482d856e0a9a415c49d00860ca2414c24d1466093a413c3c114fe1c321edc6610cba0aa21ecc3db07b20a9a1f8c8a113de0fc444b89ec904b0cac525832e904719742c148179106221415448078e961cd23ffc7190cc61c4a2a3c5470a6a1b623fec2a70bf6051a3fdc8e911d60ab20dac9e103c601040da459593c6165425347f98a76151c36b47f78cc6249c48d44e987be13a22e1c9df04f2170a145c285051627e23fac7270e2e1c2a048c9eb0a7602441ca47f38416082415347ed85721bfa3f5c29107811fa615b82a702a20f9410487d782d21bda3eac3ef07da0a9a3e9c9e10952056c0d8c1b1147206ca3e8c1df03c60aaa3e7c09907291f3616084a906511f2e4f78981110e1b5a3e4c039033a1bb23e3c6090da91f1604c89ea8f87223444782a88f831e8441f43b590aa0ed44f5476f90aa21444ef849d00860caa3b5c0950e1d1da66f48e048ecf37a46ff44259bb636bc21247639b0a36623b0cd5b1ae91d7e6ad8d6e8eb734d46a447599a12347a329cd091a49193e329864e8ea7319463d475198ca32023a7c5ff189d1d1e61c8c4e8e8b30e462a45858b0a30aa1d2c3a5180d1c8e5f68c068d130e94600466d97da3002328c64d1c2a1dbc6fe464d8c961dbc700464b8c9a192c3b58ddc8c9b19346f5464b8c9610943b48db08c970fac3b38d9a87d70f1c3b18d86878f0ddc3b08d7086ef0ddc3af8d5c86ef0cf43ad8d4a867b0cf43448d36867b0cf43288d20867b0cf41bb83c707d6334219ec33d1a150dde32583770eb2324a325c6490ea631f2324c6410ea2319a320c5ff0e9e31422ffc5ff0e8e30ea2ffc5850e8a30b22c2c3cd0c82305a1e6c3a5079a300a177c2c90026113417743a5878a0e945f742c593ce064c0cf866d13c100ce007800d058a015426c80328b030b4c44786b30b090b8e39182e310b224dc4ca89c88a8326e432444d79386253226ac9c30bfd0c9626b84d485db0bb45bd83250c962e4a1e2c2ed078a16045be45398a8214e23bac7750a711de62a087788f7f1dd43bc47bd9c1a38823ddce0b1c411ee67068e1e8f6b382c70f47b39bc637da3d6cde31be91eae6d2842a8f5335f46c947a79af6364a3cecd7d1b211e6e6bd8d908f3335446b447979a5635023cacd2d1a851e4e1e88d148673321c19c478799120ce23c2cc5d18e11e0e62d8c708f033174639477f98663112005c00b18451df60058c2085db1df41768b588efb2d545b643919cea0e421e9ce7307210f2e73a8e78878739cc73c43098612302a1b9c3091811002e184800b18190c2e1b98bf086131df41e183d307960c2c1848bb88efb0dcc5fa477b86e62fca1c8ce770721144e73485128a73396429c47799cae14e2360ce550d811dde72986c08a8338bc2a047759c5a150232ace2b0ca91dce71486548c8b389c32247719c4a19123b7cde70c9b1dac6ec442b9b6e10aa214cdb5085115ce6d985730c9a37022b9c5731b9d1dae3b4876b1b5a19346de476b8ae6372a3b4cd970ecf360c3b1cd6d0ec335643afcd470eb734cc344cd1d0ca30cf468343d199ae0f421e7ccd5079d0f2666983c88c9f333c1e3433d87d6193c3288ccd067a337a328c65119d9193e3278cfa8673326c19c43b7992e0eda1c2cc950709194e648837687d71d641f58653191e1a2465146538ca632c23accc790ea7318c3a8cc4d0e9f30dc3a3cc290e8b304c320cbff079b0e945f543c597220c921d2c64b0c820f341e28bb1171e0e92320c64117b9192e5bc858196aa2da20e8cae903a110b657381d0872310b41c8864b1d050e461c88e8a885b10b42c0864b1d0116061c88e888a83160472185411c7116062c08e4c8cab195472085411c6d19562c08e4a8c8b191471f85411c6919162c08e48885710ac3268dc4885715cc6e94429885219346e144298ae63742212c4250c9a36fa212c5731b990f461e88425067a339a212c65119e90f463278d02879f0f3c1e8833d19c90f463288cf2879f193c68043c987920f3c19e8ce2879f194467843c98c9e33fa1e3c3c707920cf467043c98ca233ba1e3c64f19f90ce619c83c70d1232aa1e3c65319710ede21583b70d1232a21dbc653196d0e1621483850d12329a1c2c65319690dde21283770d1232921bbc65319650dce1b983d106162ed41e443738c822f82192c325079e0f1c1db8bb2864b19045ef41d1870a07443228377064a0dcc32a4743808a277a2f2cdab1b5217946d483b51b55179642a89ea877f0efc4f442af80020cc401885e5055d17a629b854912e1051e169819b02d2051a2f1c2c90bd2178a042c2c9011a02123a0c9831312261432c841e8e7f0b2406280a301091cf633a89e68caf260c32b458385a6160a2f9c5f313dd17460b185d08e7726944f689ab0981159600485648e73248449e89148e5f0a4439747378c261a7419f41b780ba00a408b41b593c206d451581b68aef15dc08a470b8e16279a061c2d70185148e29189ee8a37146c4f745258a4a27ba218c43113d919ee33d89e0872b0e544f5473580021d12399c2df12bd))) (q (q (ReplayFast.packedGroup 6 0x3c253ac2a90f3e20fa387c70f13bd29be0a182aa80f708b403d823294db35fc4718d8094d7314c63443c593be2d9c1e2485d8ee625cc42e4a69807a078c0de4a6785d61e7c39a487588d621d22e6c2590b99298e4ef804304f2038252ec0c304b5296e218813b087129662fb86d494af0dec15a82f111c9294e01c83288de31844377448d89261232347c0db01ba1a3c23546ef90ca1b222f9c9a50be513ae1df86c888bf1bbc37882ac88b3383c708845908bd0b4616884ea94930cb4524832a9387126c4e14a4d904213723e2c9df10a21f12523c4950ba928ee06280c7054d27de288850b1475111e223846113da0aac47989f694870ec44fc4a3b82a6278c0a34a3592e637c22cfc59f10821e3c2844a3394920e620b6c16d01e128be4f684bd086128ae4f684bd087128a630a86130551289e4f582bf0bb5288e0868a25021d2886052880c940f279c30a8a06943f1aac504c9a912ed176e4f5839d143a0e5a16fc25704ba0ed4428848505be12544fc85db06e22822503c1c70372281c4f34a1980b215aa507c3b51081251e1df8946941b27a44f1805109860d3c030855c9417013c2bb409b8136277a501c9e1093a280a504c825007e176a503c71907b61c22502c69f130a25da4d3c6ab134e25da501c0430365175617985d49403052c12c85b293ff00fc49d49fd82a608b24fbc003055927d616085ec93e71db439a49f1930625da30bc61713822762446c88d100d09361288a210499075e4f181d7142607620a7c14f13cb09e411649dd876620aa4edc153082d201e3c4880693b3277c01f83b301d1275e1d989b693ab20fc3e0879f0a11274e13f822c93a326bc23549cf805e009c0eb47218e42038401f89de939b00fc15549cb876a21441ca49c98c2e270407549c785120c624e2c881138726944bb49c1823a277a38ec7190e3a1baa4dfc14b02be1bda4dec2b5054d20c608880710219182e3058830937727bc42786d89373269c36f49b78582125419449b5836602cc37549af845a02d411849ab85760cc24d0c11f024227e20b0c14b02c21bda4cdc1490555264e4f0863b124e19ca4c8c4950b7924566fd87b50f7e144c7038e1b0ee61ddc2b48914931b01fc03c822a85a30b444f443c591f60f124c4c53b072903ee1da83bf109102fe07d80bf094d261e3e1880686171ae45fe89e313c22fa40f3830b180a30623bac42d0ee919362f2885703a221a435c864c8f5717943d5442590ae17942124771885a1dc2325c6b910ae17940e888690c9638122b9c5e50ae51dee35c877a8c9f21a432743c990d20f22324c6b903a2192464043cf90d20f3a3c9c8690f250dce35c837292ff1ae418543a583a21ae41d243098d720c221bbc1d110d21ae41bb8d6e8e9f1ae40e8874e8c831ae40e88640878f074443486b9078d0cf60e886b910d20cf46a4468983a21ae434445858d7207442c243cd8d7207441e643c58d7207441e242ed8d72074417645ff8d7207442ff8c548eff002c3bf47bf885a1efa29cc42d0a711de621687788cab10b432a4773885a1dca3d9c8570f651eb642b87ac88531794214442b8bca369c215497b90ae377a4b9c8571bc125c64f6896f82de09424b4c25f18d9259e02a82a68e1f03a4506870e92c312f40b5831892bf074c51d81da8fa7278402182790fa5257601c882492b7317c1398c6092b31aac272495785a220524aac35f007e0cba4a9c9eb013215141c9470793de1aac4d486de8b3b279c35589e70b3a1ca453f870692a3074435c8bfd0b092536195894986b60d744fc494793d2096c12c861b128b10bc165835492871e3c49fc851108124ee4ef80e5143603a249cc09304b608d22e1c9df00860ecc2e1487d8a8a21f249bc9e90d5e34f2343cc0f03ce1a1c4f0493190ae17946f28d1b13d2343c6918d3f1a9e358c6bb8d8d1b4210a46f08df1125237b46ef85731b3a36246b98d5f1a9a1abc69c4929885a382446c87bd0ef21dcc48fc5130eee15a448a490b924a24623bec09913bd002e35c877d123e2fec48e890b0015247e1b9800a923b079c5f348579baa0fc46eb46b9975a05745d7442d8d7227b442b89e283a307443a1842c922b39ec1c8490b86160c22482c4bb0861012e02580350dd9133626684bd122524064d3889112ed23ee5c68123171523e6305860f055123b615485930c8612d2475c055006d0a5e443897685270a5c149881491d3278415483230c5e087201bc0370dd9012601a80490dd921e6492887891cf12a425589e10646244a472c2cd0dfd238e0a483ad055523861b182aa91bf1554293448d891a27e246ec9a911b717e440648d99c3638742ad8df91c0521f604c887c91af380c70b48c5981e07d460846ef98be1bbc63048c197fa19b245ec16508710bb65b382ec915f34e4456cd0d1a451a0e6078683182100b6387802d01c5079e60781e7182103c64f680f1149e10e2454cded1c0521e649684ab10f22782450c3c307a5225e61a8c3c90fb056c116487b8a6e149a378cc5f0de2318243cc15b083921de496891090eb02840614871809a074a427c9a50ab227b2374c441109d088e40a822310191b8e23580e48c5318a415041358dc61ba2097cb8d171604bc09a82aa8dd31ba44fd486f9aee3632043c0870de521b66c68da090d333241618cca859f0b3c37f421d8ce6) (ReplayFast.packedGroup 6 0x183a2f1c25902ce0932281c9e906aa2854172405b80b626a427a851906f627ac0938129025a04c400085030bc6182c35589e68c1726a458a8977052e1a5c47f89070646182c56f45e38bc61aac4f345e392ee24044f685e30f420bac2fb86d513d2278c265805906960efc30684488bc727a42f189e28fdf27a42658059069518363ee8aca8bc7016458545038a0618544f34503800226a402d850312ee227c51489e680b7016c27a837b13d626044b18985000214644b28b150a0a049c094812d0262279c3098a290bc6277c306827504fa278c521815d05d2105c0c284ab162227a402c834b0fde0b92521c43113d1183635889e313d210c402c815d082e01ec2558b110c191fbe1de89488f83277c08d8ab28c1b10bc17245e3883e10640ae8b1e81df0ee4521405b89ea0dec4f58981130a000428c8965162a2c644f08129025a27a402d81b90bee1b542f189df0fde112407789e702b2277c4f485bb0c1a01644f1460d86a60d64217846b156a2a0a077c9e70b7608b202dc37b13d627a427a898112c62614000851912ca2c5458c89e10a0a049c094812d0262279c5878b1b076a277c2dd805b13d210c40ae82e9082e106403d80bd09562c44589405b85521e843e0860d02ba2c7c2f6832902362ad402280ef00b61a8c4134b0f908221143d082a90862057420b84ab16222c3a306c417042e12ac306443188620a8258fc4ab080a1254588860d08760aa458ec64305412c6e3c6893e9633049c098815b0952105a58acb1913ce198c58a89e096332c6430989e6963308644f34b178c260862584cb0913d92c5635582190bee056c2f1822d04f2277a307c60f15592c4e4f1842f00b20b92588c4d108ce245a218c1710c86278c4f684cb08612b7e56f8416961f0efc094812d069601644f14b0d8b9a0ba2585c9e9107e0efc1a584d10996130c4f68891121d2c2626584c0960f07dc51489e6960b323413f8c8a86130c245fe8c04888f383c2238e1089a313444f440c1845a03041174b03947e08aa475c9e10e32264a260c9ed0aaa130241bc9ef089a20da0ccc19911d5162e4ef83b3008619fa177ca3b05dd07962c589ee83c307940f089f896030aac2e68097150301e45588ab50185246648c8a81121d2bfe6bb8e071b1a2b6c51a48d39bf2234c6fd4afd8e921cd257dca8915f31a946c44af7846601ec05c842e95eb0c1418c476589060ab43b28814955b219441f4a4598be09bc63049738f3e1e842814861935e0aaa3c2c92710c11e063c2878118be318462b8c4b148918363d089108c13182430682ea929b032438447b38bc225323d6c78d15591eae3d587b2885710ac3d943c988561eb21c2c38507910dce1b98c1c86130c2460f47b392e61eca579c9731be50f462b98d851b3d0f3e1e7886907a2345a506c3cf1a2525ee1e78d108ae715cc4bd44299b4610a2268c4d113c509fe13f89de8d431a8433187190e11169e50685a695a300545684a9383f62a4a43ac02110e9261e4ef811d147603a2473c1fb130d182e24a88e68bcf179c3054ac783f62b1a578c9eb0a8a1f3a4ddc555137525c64d489a5109e25c24acc95913cd23ae06388ea92c3066c4b047c78d3a179c3e347f58fea279a3e4c2f90f91199e4f685550ccd0bbe00682ee91cb0bf44724abd841e2af201bc053006d295e1f68a56888f118c223495f92be278a413c82713cd2bbe34d862f0cba0a821abc2c306ad1a1e3438c108e471dec391476b8ed6277a55fc78d15d22ab234bc697157d2bb63d0879f05512bae4d286da95d3129425089f895cf261436c4ae58d3e1b5a571c3f30dfd2b864c089ee95bf056c4f04add934a27b2472c3e911c921b64368df095b7368421444bf93de227c25f428385520a0c40a4ad98bea12c256bc0570dd92b564ef803901d12b4e4f787a105d61b7a568c7d511c92b3e3f682a6959b221c4c086da959726a440846338c660a82564c89113dd2b1e0e3876d15252b164ca86e68d330bac34c4ac38832107c0ae84ab0ce51a664c2869914112b0655e82a887c70f8c1f282a6957f179c52c4abd83ee06ec34a88ec94271d0c33940c98192277a089c1131426045254cc7ab0f5901c654c807102b6278201bc0c7032200da55dc5b913d90eb61d686a513d52ae64328844956f044c50a8116956b01bc03a82309567277c049838c95573624544c97b1b3a15ca13dc9e7004200642c4870905222a242e780a0844b008400c85cd014220a2038c27b15322acc11284f909de14344f3866300e22aaa13dcab31532089427c84ef0a1a279c331827a956713bc2868ab10a1a13bc03c8aab0126277a558c07d010608c203fc129054d01e603c807f04612abe0f880069507279c554882705222a0a556c7a3066225244f446cd981e304434186cc9557008400c85cd0142030a554c6a90d4e0aa213dc9e7010601dc13d407193ce01fc038827b846209ec5464aa7848e0ab254ec021003e00642e6887494bb029452e43ad9afe0eb46c04a9b8042007c09789de953313bc2868021003217342d989de952f279c13d8a958b122a24384486d92e635dc436842895271814548c74d0e691d8e3b18424951f1e7c10c4a8d93ce162438482911512093a2d0c78f0b412a2e6f28dec95071ca44f18059021d29f630a86130b2529ee3348895121d29de4f6844502ce)) (q (ReplayFast.packedGroup 6 0x283e5078328975b31a45d6436b86d6049a5d9c66d0b212ec61028207054d2ebe1df8848975b348c63f83851a19092e51f824a97232e447084bab8b2230fa54eca9d1225174e45988b10ba52ea62c88746974f1dc45d2c6c10ad12e8e6878d2297431d1c5a14b9f951234346c48d231ae6117e69c8b751abd0d8e69783631a610016137800508bd2e766b98aaa973731fc1c2408981121bca5ccc04106be0cb25cbce1b123f1dcc48f451f87e2224428f490b90fe242a457c8af16e928461988a11065d2e5629b815b09520f8c20b4b9389522daa5c8c46108c60aaa5c7c6430c652e3602980c70f912e2e14381108faf08243eb4b898f8210ba019c039006515f613e83b90af9276e29b89da932b21443c6884a931f26544c789fa8f8f0aa42fac5f50f8d2e1e44889a514092e162a68b838a5a148a3adc7590eb52e063a489f296ff084424185ef0af12df64ef8665071a05142354ae593de26145724b7b93ce198c34f870896f30f1c3528762969f0284155499993321b6a37bc1530ded2ca622980a5101926764ce89fa960b279c33187088fef21fc3fb4a4184061c22457cd1b13d2341435788ae90e7195448f46e190e61b8250cc25704a5254642785550db509be62f826f18c124c648486d69253190c2c14047806a011a48ac8ef11e227ea450c9ed14820aa23b3c9ed1bf2380c3b347778eee15a2434c9ef0a52153429146b98a5214bc4fc45738a92260420b43c596520f12212ca191a8a22821f5cd45169e2ca42b941d19a8a2ca45a78b05084a21a40e886b907d6366242bca191229194650c89288c9b28646a289308c8b2d3c59489508bcb2d3c5948d45160a1932216cd45169e2ca4582842d0d72215c2f2886903a21944322464b9a8a2d3c5948b050c951d6e6a2875a8c932ca45a786488f3335143cc45759a8a15d21d2cb2907490dde6a28b29169e2c141bb474f96522d3c3a7464196522d3c32043c79a8a2d3c5948b05078d1a2659486888b0b2ca45a7858485db2ca41764591969e16422ffcb4f165217fa3bfcb4f0efd002e5a7800b1866311a289ca190a2515a650c856896eb35146a64b73969e30c25b8cb4f185d2dbe6a28d4e96db152429b86d69483164c3218710808f011c376452593de1494520851c82a3054437b4b6b82b614dc20b433d969e35145948d1b0679247e50c8779123d2a9e5b28aa696d3249c331891096cb260404c89ea96c72d3c59486890b2224742c24b6190be28ba3a8c751070906ce4f0804303652d7e255891096bb294419342b1855610bc158832e836727840a884a903652d6e0a98aca96b305245abc0bd05552d5639486930ffd017e040805f14dd2d4e3ab8b2296a312a41934a19943227b473189b31cc9286673185591cc91a1662c868484e728644f4426f84e609bc15547d782a21f5a5a7cc250406309a4b4cc4b18ae25a25a6c41f1462106a5a5c5cd0d75017602e82aa969328d47034a538766294a5a3c3b316752d16160821696871d4c3274b418c72291e155803f148d2cfe1608535083d2cf61608330967700fc1994b39986a097c61e8a6a966f277c04a83b30e1d24e60ad827912712cd613c89e0879b2ca45bb88fb07992cce39a82a8966327a426182f306952cbe0a98146965b17341294b2b878a2ca65a880c916a529ee61f8c5314f52c9e4bd8d2690bb2b6c42e47918f161e441544b258d361a741544269885e09a44a44b2393d621442c64b218cd20a821d4c2bd075228c420f4b1f85560afc264436f9a5e0dbc6984b19870a31a463f4b1581720aaa589c151082d01f61ca807d073915ce58285730d7221a40e883eb1b3d0e1658283848c9f2c1432743b7960a0eda3c3cb050f0d0ce65828338867b2c1419e46e393be26d43714b0f8a921b6a298c4e9092a122a295c52b0a6207822d1c78f0b4501a62ac897680cb01940348248961705bc21e4b07911618ca56fc159088a107244bcc6d0d0a1ab444b4acb8a8a08b2553c549130608b254ec4ab114a0fc420b4a83876a210223fc52108fe136a345cc0f0d16304253dc25f18d1238610e8aa70cf115f6299857c884737e42118dfa843f207c10f881091432c146fc89ed0e8a31a463f83851a1a348c69c8d4d1abe35cc6c48a8915e6381c3de87470ea6193c3ac875b0ebe1d8c6f78e031c3a1dcc29c8513114215a436087710ecf385c70c85b91bca1d9a223ce0f1c2223d422340cb9a5e34c406588e094e326044e24a438b3e1acc514467b8cf629c433c4a2f8e2e1c7c4fd4a15824e0ba24b2c3b510a220aa4b1c005055901e603c8ab2920f036c06e8328920b17ac22745f189061d942f884b09203085c24a888e84670964119488f816e107a307c0931539177e48289ec862f223c2c14313862e0c4c08d809301c104c64f4842f0ac104b64f6816f145d049e12e825713f1016e4ef860f0262224402d85050a32049c094812d0002177c4f1828913d2279c58382250ba2086421785030cca12ac58848ff81422ada2efc9df0c1e04c4448805b0a0a14640938129025a278c4f4828900b2279c11285d111fe10bc22485030cca15841da84d109560cbc2b185de91ff0a244f48059044a17442db460f8f1a0dec4f5885110920efc49f813113d204a4096800113c601641a584d10986279c306ca7b145104c6094813113d22c244f1460b8f42) (ReplayFast.packedGroup 6 0x6c00e8a4688ff219430886c9108a20fc02c82df08fe008c010860a88ff18443cf87a118d223f42e6856f0ae20ed4100853705d216cc0ad8159055601c431c847f04fe09d42a6867312921d0c4124c6b8aaa31860b78248961715545854237861e252413a80e1046e04ac630496f8aaa25ba634c719164a1c22630c1590555317e099813d0bb129ae61e8a6b17350d4624e83508afb12642be48c18e4623045614c5183d2001a16fc3dd0cc60b7a600c49b13e51a660568c008b3b21442d08bae85bf0b7c02c84c30b3a317c06486150c26277c17987c918c21aac4d48c510a6e292c15e8531040e023434c8c6708d60e3413f86dd0522044455b83bf014a0274406842f05a2140a633c1590b6602f420e4c6185e6277c16f84c305123184632c28900b21f2417984c3057a14c423580a3156d318e0cd820502d61bda47fc11b11fd317e4ef82df0b3a0a2417984c3171a318c3558a970e121c6429b82bd0a62302c10380c502b201e462f4c63971a0bcc261820118c608942828c090a61318e15e84c305be0bcc1448c6118be2e3417984c3018a14c2630c201171a096425c80a30a61317e02c846b0556044401f8449076a24ea3d9c27505e6048423580dd01b605643d9845d0839315662a89ec98bb04cc09e834c98b70ba458e4c5582ca11140784c518d561f0c5044b4184b23132314c63f0c5121ee099813d0a05182e09981308b3b144428789f713be30242ce406393be28ec153808500c626bc235838c8b3b0adc201cb8d054d0b7e33182df09ea141428c850f0c220bcc261859d08060b7c27a85050a3221ea201c6670de221944ef88450282130c20189d50c16122a43dc6110b3a2d044ef460b876a1fac2dd82c510f50b7e30882c30986198c16f84fd09e21444243859d13be2d044f68667161205bc0a082d10f0e182c28487eb04a2314418c42df85e6130c16f4c5180a217325a0c663057a237e3088bc5155a2e1c30588130f3e14241da87eb0b7621ee2e88b4085bf184433185371496122c0ce85310fea081c43d88df0aa6213c4f68aad170e2194409889113be240c4ea857d011a15944bb85bb12f20b7c35d4531856e14c4627c19b054d31360ac85b2846b09d411a4c4983d207bc1554c478d3e1c6453c4aa58db22a9436b4a798e1229e436e4c4598d20eda361c2190d8530ee1f8890e95632ac415541cb839604421e6c9df16ce0f3261ccd3d0f312a7654e890e9407278413c8a0280770bd401d4bcb93d2346c3578bca87970f2c1c84beb8c222faa3a9c2030d3e146a1c2c7510ea60e12613ca0d1a4d30964288c248417082c39f4801903e2002299c533184d30de40b8807055130ce30a86131452205c618c74d13e518b606487c087a718b415043c387860f4a504c981141130be176866c985b34f45b84c2b9ad61d7a5e9cbd31abd30a629d80990461309e29689a09707152c5c1463d91161a9c316863d164130965388a430f121db44734afb8ec22bea611c04f00e52f2661a8c3d0e8a2f22610cd791b19267e4cf82e0983f0b4c5144c1b986a19045a1825e9647082c23b4a7390a22c8c381ca730e052bf60508a2290272194308884486e3207c4094269824e0dc41b5426784d2099c4a4491f8142173a23bc28908ed181e5798e070ab6386c3de891e85df0ab424186068027004c00a82ee94cf1e2457e4787838e07ec53343cf8f0e0f3a19cc339079d1e4e3c3879296df0ce43c943cb8a260f2a1e1c51307851e665b7879896e72dbc6b24b7196de358a1b9c37316e50c261848b72876f32141db4ac398362dc2516ca2d15852fc65f889ee81cf09fc07346758cea279a5c2cb8513dd30764f483bf00b20d3a549c1c715252b460088ad090eb007c43a48e7838e239a3ebc3e50fad1a5644286948067031c0194b1189562c424b0c96113c5306635388850c86208a5acc08316b1305e01e8c15823a078c02680729827116c22e846a97cb164c5f24b8b93422e2c4fc4a0b823a282a606c0a3054d302e103808d04593026046873e922b24547084c07854e300e16386fe980311ac0884bff84fe1c22044c09d011118ae144862a97f706440c782a697f32b1c10c4b919722383a5fbc24900ea09425e8cc690ea129ee5e88a7a86d70dac2e64bf59ad635ca5f9c0a5096119262848a70870b19241c24bf18a6a11342924bef93d210bc15582c706a52fb64f187d313bd2fae432899497cb1e445c082a896d70f8c5b54be38b221d122ebc8550766175a5bfc21516fd2f86428878d109115a63b9856897bf10bc1974bdd8f3e2b1a185c30b16e12dd669d8b7497b70a4436e4bd993de0bac5724bd787e20f5c5724bd58c262bb25e9cd0d17952f463a98c688d830ecc6aa45698a721dc428986c1079615a41c84b97885e1992516c41f145a1062361c5930d851d4e3568c4a8c9f1d4c32747d7831e1f5a5c7c289021900ee01d832c8b73381c32887bd1bda37942dc8b968ceb1ca433a4a6195e6381a3a9cba90ea51a5634a8b8e8837106c5308414979f34144f48d1b0d5e1d6a5e6cbe913c22ece4f18bfd03ce2eca5e5cd23176d2f2612f8c68978f03241e04bc590a21e344204bc389562d325e0c9a112750da61428368977f320c1db43c5878a19b25decc1916e12a7e4898a9f121d2eee1ac89aa977301c42174bb79a722dd25dac093085d)))) (q (q (ReplayFast.packedGroup 6 0xadc20883f107c20ff41ff86db0c4a080c5a085b30b9a01442988b8d147611ac2c782a6882301ac18882b7057a27bc4d287b308222cbc2e0806b0622184443284ae8b8301641448b8d14760a9c051857f023a11ac2e68b4109721aac2f4458f814615fa298c4c3040616cc2e680511682096c2178a5d134a163c3ed8611157112be4f789d50c311046101861888171a0c3458764880f01441a7431193da0f54188828900b201ac4f789ed0986101c34f898515ca1ecc4dd873b18aa2bf460e840b0c2a184c175440b926220fa203c4c30a620c445c6828900b201ac4f789ed02de0adc2fd8b2f14760a9c051857f08d609645a0897104a6152435586d8862301ac3088865107e210c52582bd13da0f5403589ef0c22219442283b5107e0c440b7840713da0f540b7840b1302104451582031375101e20389ed07aa05bc26185490fb62b7c523809304b617042578a2b0ab2255a203c40713da27bc4848950880f31540788a47080e024c12d85c0908727bc34f89851261170620485c10456080c2dd45c18812111420385c0882310442098b410b8316cc12d8a46850b0a1450c431189860c4460e8be08b57206424185c10b55208609984328f6727bc34f8ae68e072c0c4e946978146057a2f9c5f313dd14c60a08133095d13ee56689ee89cf27e40938275046112be4f6816f086d10fe5ed810c81bb03744d743218ab6385a18ec69f14e10c3e14484c6861b210c41380a50d450b7e3098696829b0a2402c84c3019228ec0a3814d15da20fc1df8c1d15fa0d2a16cc9f303ab0b4458441ab8326075405684a708d60aac0d5811700de0e3216ac8650c221b22136c88b178a222451441e593da37ec2ad88d6839f21943088a79107e1a6c57641c58af6120c381415f833a313a035c2f307ba277c15b8b8d176201ac51d8b2e80d70794035815f056e277c5c68bb107ba198c15e856f0ae214dc02c82df039e0adc4ef8b8d176201ac27c81c51811073e26d826d011a019c644810d022a0a4408e846b02b209cc4ef830d061e073c07181c10dba1a4c2d9426d856e277c5c68bb107ba0a9c597420782e20c620e7c30d1781071615b89df171a2ec41ee82a7165d057e15b89df171a2ec41ee815f14762cba0afc3dd05be079403582070a6e0adc4ef8b8d1762136c15e8059095e0f7416f806b0986081c29b82b713be2e345d884db077e01640af80a500ce03dc15381eb18c627b44d88a1282bf0f7419081e50a6e01ac2b8856f056e277c5c68bb10986292c3318207039e0b7c26d83bb077e0af41608059038a1e7c48189090f422aa40af82c9011a2bb418e82e505a209b421f8c7913d909b622b81710c8628aa0afc9df171a2ec41ee8381054e0e0c1698c630dee0b64514815f05aa16ec3e08130838b0f740f2853700d615c42b782b713be2e345d88a4b0cc6081c0e783bb077e0af402c82c301f620fc0e283dd05a6318c51489ed112627ca0e2c2a7011a09b40e28560895f32245978067054d115e150882302ba107221fc43f088211420e2c83f0c261854424884d0ade15c429b83dd05a2161c40e882109ce0b443098615038a31bc2138a7d083a2ccc0ae8456838b277c62a846b148e0e3455b80c304ea09c4374845101e2071425744e793da26c453e8b3313e61a9c450893d1282121451787250db9115e353864316410c86243806a863b0adc4ef8b8d17620af4525856f0ae214dc1ee830d061e0d7c64081eb178219fc4d8846b03821ecc0ac845d0b661a54526828284db0af452589df0ade15c429b83dd061e32040f5867f18de1eca0e7c3bb077e0af452589df00b21b240e78c7f0c2603dc23585a11912056462a8c19083a115c22e8450840f0adc4ef83dd09f613e42ab820714762cba103c3dd165e0f7415b89df057a2e344df81eb077e0164639856083d70c34187893a839f0c74190893a838309c413682aa83031a0421a406b89860f74525848b033a14c416f8537040e1474033806b0a460af40f2805913be15f40c089df0afa130c1ee8a4b09160b7c29b819d0a62081c0f284c314960eec1de89df09160674298851d00ce01ac02c8869051231940f584508303288c08a828f050e073c0e0812108d605640c08b8b1292115c273418182fa06040c64c8b90a2322a228c9a113f20a1c55b444b88961142645c78d10912e0e1f38b8288a311445c54c89905215fc08e85cc990f0a246354c71918224745de452d8a5a153426d4afd866a2bf421749bf81ee11ac63882a7033608144df4c858e4a1b72641c9df08d624ec3a1803f0ce60aac04980e6990327b44ef856f14ca15c4186830f178224ec2a5846b02ca11445154c7f862221445d7856a98fb05945154c7b83da257a63cc9b1114116ae2d5860298e70b44083880d054e0294638c20701092f064ef830f06ba2f02637cc19186507960f289de9503024c5404b8584ea3142509ca5d101911fe1da86391682291a11bcc4d055507961ee82f30cc60792071c27f01c5079643280590c22211436483b503ca008c0108133026107960f280190036291a0f2c2df08fe219430886c9108a0ed441f85cd06a215f41008b850986079429b8b2f14960adc2a9848b11fa1e7c3d0819d18d20a9c174808d0d7608dc13f8a131049297616882e48c1720342c7882114b911fe43286110d9221141da847f0032) (q (ReplayFast.packedGroup 6 0x58403189df0e321c2430986dd140e29e44a6856f0ae2265c31d83dd00d6064c23681c5114a229c45187c3102e087433986790e8619f4562826d00d6018c38c8161033a0f742b8856f0e12184c50381c5102e066c36e88a508da18ec0c986730e8619f4562867904d627b410e87c3114e265c29b820100561cac0c0844d09b61552136c48f0cca0ca41ad83b30b1a120c29b82010d0209b20c0ca73030215ea0e2c1c500d60584236806313be19941ad848f03261c6453c86dd0522281c384894d0ade15c44cb83dd0a6e29c41008247126624bc45588b304da0a54309872b0e4a30646378313136210d4141429591fe251a136c19b033a27b423b872b0e4a10d414a8059089a28ac26d817f04da152a14ac58d0e02121435e899e84db0efc5c54247932e18ec38c821d0ce619e43a1867d06520ecc123874d0eaa28a45778243120a0ab2123c997117220042c6881b11c107160c9816100c61c6436e856f0ae2265c31d83dd0eae24d417188b90cf209ac0c98679053a091c10e88510eae265c400848311c21fec14a88f7005612242c3416193be130c1ee826d00c60b1450386130c0a058403187190c760f7449388350cf2265c3ab88b9048e21440cd819d043a14dc5c281c5040220da0b0c06b00c618ec26183dd124e1c6441a86730e86125419483b3140e08741a285c709aa19f40b086dd05220b1430980c900b219e44cb8537170a0804291851d0aae246c1df80fb15da2bbc1218483089e20442f586c7068d09b624a848a82c3018c38c8a7880c701ac261840d02c215c44ef826d00b2018c2068bc50c2618543024063891e12545c6866510fe2424444888b06b227b45148533117a0d2c166806284db277c29b806b14f209fc10082d516a505865aa840d13be0584136840c82c301ac24a866510fe2424444888b13da28a429988bd02c21fba5aacb5514f11036493840c943f0294407440d881a15c42b78b8307ba287a5c1c40d0ade15c45c180590a6e01ac2618c0b189e10342b785710a6e01ac13f89df18c6277c13f840d0ade15c45c1853710a21e34296850d178a2ebc3168c3104e5318e24a8bb50401313e4a686dd0e120a4430989df040e208c51488070f3e1254332820106b2099c34c81ab05d202b407d8c8294e315bc2b883dd143f260450f8a710055201e42885a1100e2ebc626c2d10695081e1488206986310bc1338c4c8a5b15bc2b883dd0986214402c8c8b178a2ebc60e80c904020d741ad852d1715302e243840c976b199413385b30d7605645da4bc183360164261882708920a444c5c34b1236157e0948a3a881b14dc1ee84c30abe262c1ee84c304fe277c5e0898112ee155c29b83dd09860804293805b02be302c538840d0ccd2f0624a848a93172e1424a848a8abf0f742618bc11706157c1ee80590a6e01ac26187090dba032414889df040214744c584950afa199448d83bd04ce16cc0ac842f11fd2f0624a848a970b26044bb85570dba0804148852700b6057c0518a1f14e231ac4f6498b87ba14dc28e80c900b2130c48d83bf1915246e086834b00ce04a40af455f87ba130c5c289df04fe14dc0358bc1033606741ee87170e3e080441b898b0abe27b4645878d123612225e0cb5304012e1624a848a8ddb031c376491b927a246a5c1ca7916ab277c13f853700d6080416a8b5396821254332835f06b221a2225c44b08d52cbe4ef88bd14452b9e03a8a18959b058c63d4ac78512032451489df0002123c33288ff02be0d6c21780a302c609242a68450957318445aa4a8193de1b5c36d820312e12936235893a948f15d43cd4a098d5629c2092c28904020894050854d021e04944fc448f891e25861ae86648afb15bc2be4947851208044a3424f84021534127494786ba0d7c1ac842f0b9a17442a68553129226845c248bd877e20fa299c2890402130c4b78947107d093e12e824e862720f4637426786b20d7c1334063952e2ec438483c10e320a445118961054e28ec0468067071a14cc0314161971a0b345d8835b06ba01642618663117a130c1f38663152e2e341668bb106be0d6c1ae80590d56291c0628a3b02be0584189848a917b0f0445e829112c228ec4438a46917b2e345d883c114120a445238961147511de4f683e7171a130c10084c1051205bc23b82cb059a25bc3fe85cd0436088401f89c8889727b422588bc948f15f45c18b8b0aa20a3c1c44a2b8a7602641d9844d073d152e2ab854b1022029422841bf8e5206fa4a8c9ed13de04b439d89510db21ad43e1402b8512080402c84c313da130416682cb02de11dc4b7815f0b9a077401581f309c20eec0934a1983260a2e3e881dc850b066415341bf8d52209a095c7190c7619e204fc201013e20a42a9854d13f20a2c13a8285025606fc0034a138a9216ca133c1c104cd274e39284349317262c40e8b52937f0a243654957910630c2498cb2b11811c0e13f87028b5720742d549038fca203a0eaca93158e07520b0c1610e6b0b2c15542d98e920b6439a48d792921784198406b85e601aa450c9ef0d3e261455248698b9a2a041554843934a1892410c1fd165d1d9604980c28b830a9c2fd8b2e8b4b1ba421b406b8cc601aa298c5a5051101ae03589de88e3057c1538057098d10460f682aa87fb05044104311851211c2035c06b13de0c444d287b3057a) (ReplayFast.packedGroup 6 0x136c28e85530a9a15bc4a489a103d20cd437f815f029a163a0f4c28900b2130c1a58a2315fa09140f481d2846f15c42a98752824b0a2402c857d128e007c092422780b21254332819b033a080c1ee802b0a6e15f413f82270afa14dc1ac835f04060f7435586a7152a147451485710002099c14e8236844f251c1448b41024b022457e86fe813f184424a866506b20d7c1ad848f04060f7429b857d005609fc50d8a97120e162414885cd168210bc04f886502be0b3c21e860b014a155c2e7402b8a6e080c5a94007800e066c16a8059098600ac1a581291476246c144402b877e322a003c85100120b5402c80070d361a742d08289108221240648a29077e04340008696800f002416a805910a2080c1ee806b098614dc00383dd0a6e214410183bf089203241448c091682057c601802b0879001e0c08273051230245a08a2302be11ac05080010556290c1b2806106ce136c28e85530a9a08ec2b784e713f2286c003402b88d6029455b400993be049438c800901922c12004c663044e00240928719048e00ac1ee806b09860c3411381250e32091c02c82ad077e322a156c43f038a03d4156430d892a1994245835906be13bc36e890105220aac47f428780b2130c0c042278a6e00ac123828700d6125433283590bfa049438c86dd05220f744808217083e11ac2178ab700de089c5be42c588aa116c4d04287824a002426182470bfa1c6436e829100b2246c1df8c8a8013049438c800901922c12004c00900d61254332835f06b2130c1ee8663091e049438c824700b200ac143800900d61254332835907ba198c24781250e32091c02c802b0dba0a441c4835b06be0d6424a805907ba130c1de83350dfe057c16289010d7207a418681d287130444235853712010a1e24585710ade1b7414880bf052a0e2423586ff066a071205fc35b00b214a435c8451134202fc217844f03d20a1c20d40bf80de02fc1c64389971a01642618295042e0b1432f82a6861b02c4055841a858b11ac155809d156d0ab608d85a6852b113c20c80b3050f02ac0ee4063911e105a004c1250e32016400480c9058a1c2432e806280130a541ee802b048e14dc14380a50012016403584c303020ab407a846b02b2113c20c42ad852a091c02c8111024a1c6414886630db9002629b812505c61c64123805900560f7403584c3032617f436e81c50522047c090834b03020b4423582db02b205f420b80090ae20e2424f85570b56203a143c05900d6130c511828f050e060214ac3bf191505f60ac8417083211742464125848e00ac1ee806b098614dc0be8125061a0ab414a80c917890a56092843100ce0c340be82470a6e016401583dd00d6130c1a5818102520a5414884ad0a1a11bc33189db18ce1b74153827f009611da256c3dd092a122a156c4951202198c2458665085e046c03880c9055911de55a82aa88630c34123853700b200ac1ee806b0986288c148828f104e03241438180861b04940be853700560f7403584c3077e0eec1de830d077e322a186c4951202085c2be8b4d0cc6122c332815d09f21434217835f066a2ed4038822504ea2524374826d13da029453e89b1086212cc514412582fa091c29b805900560f7403584c3024a11dc0648bc4824b123c24a89010afa2e345a686630916276c332857106b210bc1ad836108d6022456886ff059e27b419a82ad024a2f1c4a6830d05221cac392871f1446129c052880d101e216c40e843510ce16a449e88ef0e65022604482a688ef091c23b8059098606041ee806b0a6e00ac2568417169a02dc2358576895b11bc25642879446044c1438121023a11ac0ac8417083209b424644ad89860f740be8495091506060c0827288ef0efc645444f817602c40ee443d8dfe0b3c256880d0aae136c100440d874e0e7a136c45d030a060c22d846b0eca0aaa0bec537048e016401583dd00d6130c0cd85fd04da05f4206817d04da091c0ce85fd0a6e01642618851178209cc1a580c9025204dc48d815f17620a4404680670dba044c13f89d0881b12544808b4d0cca0514217846b055a28ec094834a82fb09b40be83bf191505f6243806b005614dc1ee8901092a19942178093048e2d340a2846b077a15f4133821702ba0eec1df85fd032610342be80c90c5a09fc13a820d0dba2524148817d156e148c033805b02bd10362dd8827178220fc5be8291076a19f447e80fd0e86030c33b8183155e235a202c49b16390c4e20281850b650c362ab89a91362136c4f68ad1176109b603583dd048e17f429b805900560c3413680c9178909b6123806b07ba09b4139805909860d2c09b85fd0a6e00ac14a82910dba09fc4808b88861b12544808b4d0cca0514217846b053a1bfc19a82ad0192209c1488afc855b1f0413f81c4853b066c0ce815f01132ec451d8088852b14dc1ee811108d6056420c80bb0162257a136c3bf1915091e30882470e322c12123c61100d614dc10082d516a6198c2dd420791360a820e2c05917b604420d5c34f030304dc1a54161859610f2015c6630055018e428882710821b2414885a1077e0c3408d85a6805701ac26180630e32253436e8a790e12281c148861313be01640c084c300c61c6402c86dd0056081c3848613140e18140b04181892a1994493860506b206ac12341618c26208c4038a288057))) (q (q (ReplayFast.packedGroup 6 0x173443481550b6514366fc8def1c061d9c70e8568801300244f744ef908a1f7c40a44dd93c6130c02c89be895f09fc38c858b13c112b64f484d1060a0d2c243ca51069911fe5518910872f27ac519839688ef1dec4f18bfd180a31c2237cc3d12d2316444b445d80de01dc1cb445583da278a227c27f04061c2221fc2c1073d05460b58150887b2cac3bd8c05177a30fc2ff8a7b047510c64938910870b19041c24389922a383a0e6c0a3171d072e0e681ca86d7023405f436796ee23ec344431b89d2170218ac9e9069a29541a9430d981e30444f188c508210b8e4f786ab13710b6605580b303ad0ab635586de853b27bc4d286de852b07d4301428d83c601442ca428793be026413c858a84e72d9c4ef8b7711f6306a136cc351896097c5d042479bf6181c4f6423b96561dec6028bbd0cda16445e48c350c82097c3a841e583ca1952003c2f3000d07a617980068057051409d834c8013155426d4007800e002401583f115c900ae00380091142001c4f780090e3200ac5bd406b87ea0b2c21d402b93be03244f68009000e27bc261816f0f66213c39d8c5514b60b34015800713de00243048ae480570164235857f0146057c2984009800e01ac261823b00b200ac14481e907e20f7c1ea83e114be27b44ef89ef1476002447f89a50cca10bc31286db02b209641018a1283d3277c261800704760164015828903d2002403584950cca17cc5a68247000e00ac0f483bf095d091e1a58afd02c602ec0e9400993de26944a1885109d6167c1a58a23154a002416880a512061b520f4c9df13da208411d828900b201ac26181e900561e3449f41e9892a2e3433282470056001c4f784c3077e22f419a873b03d1091e1a58a23059a3032030c159088a1062015c23b000e27bc03580c90c2618544ef802b07e20f5452f89ed051223fc00489a50406142436d876d0a92299c5a08b968057277c30a8613019208ec00389ef00d6125414488ff048e185430989ef04da277c064828911fe016424a84c313da00ac5a6844500c2089c3c680fa848f19941af8359085e17340ac85731502126c3e1824713d909b624d80090a121db4533402b8c2a184c4f789810f8600ac4a8850905a2299a015c9ef130200aa123c3f5169908ee3318611000e219411d83d5095e27b211dc611000e2194257823b000e0b5403589df0c2227bc43284950cca2ab426183350e7607a211dc00705aa01ac4ef861113de219424a8665155a130c4f6823b066e1cec0f4423b85aa12544ef866506b20d7c2e6861113de2194422867d0072130c11d84950cca0d641af85cd05221fac385820304fe2d4c35d8b311462023416687fc84770d2c16882cd11ba17ec4b88b2883d327bc4ea89090c49075629e84dc824b2d0443440bf82b62792030c445085e2cec1fa402b8f861b5a004c9ef0936210a003c9df00120f7403584c3000e00ac02c80610d361a7414480bf09860024003802b00b20184144869d0d361c641ee806b125a0b8c2d088511082212406487050c2a28a41df886311fe1d2416c8287044e0a3416d8163089e286433385ab186e29cc29a8294817f123c24a866509162bb42b8856f024a0a2402c80c9145223fc0ea842f017e0a52092c8bd144602842d340618056001c004820307ba01ac261853703d20a244108b41024a00ac00482030a6e2d041ee882105120164261885100c208ec01584c30012080c29b8b41051201640648227077e322a11dc4490696157c1134125892a2e34332848b024a0d641af842f09f2247a030c02b10a20024101853716820a2402c800707ba130c0308007005621441448059019223fc3c68baf0b4d0186224859f144606041a784db01420914155806103b9089e088818108d507a60158537000e002410183dd00d6130c35386a9044e002435486a7000e0f7442885a303d2212442080c90c2a08ec27c83bf00b2130c60e8be503020c6c18a8c55149908ee1ee84c3092a122a113c495171a15f4331866509162bb41af8571176a099c13a8907152e16cc4a480c9145205640a98001085e0a9c044806709f2044c1368335083e31bc21d41e98012080c355853707ba14742d1802b0a5905360a985b28057002401587190d3a198c0e7402b8c2200ac003800904060f7403584c30a6e2d0416a84950cca2ee4245409f82a60a9a015c00900561c6434e8663039d00ae003800904060f7403584c30a6e184416a848f005612542be827f04ea198c332848b152e16241af83590ae20a441b5894912de15344f688df09b5001e004809f029a07a434d869d044e053400481e90d260a2434d809f000e01ac24a866506b20d7c10180c9145223fc00082ab02be058c033825904a5089e14480590986089c57688bc844f066c4c541e9829a01ac00384950cca0024101853705122d4c5a0842f11fe034406a8328829b001c0358495032617f4004861110ca20fc422867d0e86053434d869d15d9053624a866506b20d7c101853708fe173413f82e911fa19ca04fc00700d61254332835b091e17f4004820307ba130c0a6800700d600242fe809f0d3a1c640e7414d844e1c64349869b029a14a42978237158e1ae44d08589090e1a7434d828900b219943a98aed141e20fc45e86a3069615dc11d8afd01a231420a6c2270d3a1a6c34f8059092a1994247820307ba) (ReplayFast.packedGroup 6 0x1b92199c9e9077e176450b83528663198c4f041b7815a129c0db82aa82db27b42aa816c86431d2c4f942078cba081a18ac9e910f60d6433240138026278a17bc9e909760b341a541d186ee1d8c0e882858d4a355a035c9ed00d60aaa134c5cd055616cc055824c81cb0aac15e84c88103277c01f811d01c900d621e8b9a802700d44f5801313c202020f4c2731686256c186408193ce07a44f44047974a14343b483210ee100d628784f113ce15bc2b88a65006a011c30a80c90c26126c4ef87c313da0ecc04c80890c2e0b0424a843f083e2c7c04083a30ed609d4374404793be026418a89f713be0ecc5c6801313c2143c27889e7008e0b2415382b5072a07a44f44047866227dc02389df076600d427884fd14ca09a419889df076600d44b5801313c213c428889e70cc2281c384827f135e19fc01f8285055509a624d87c313da0224160849504d22c7c17b803f130d0cc64ef83b30a1e13c4198801313c2279c0f489e886630b0403e43158766143c278843e84d312544fa8331006222040a1836c808f277c023850f011e082a023c9f7002627844f3804703d227a2023c9df09e2143c0098333006a25ac4f08375008e0e5c4f486d3098601640a8828904d2169c18a82b908b90e5e0af82b907660e521bac09913bd0db64f682ab07ea31f2199c01313c2279c1b689eb006a227c199436d83d227a2199c9e7077e1b24514889d13ce0efc36486130b3a00d44f5431d9442045a18aca3b054e014c34c42d984fe1df411642af88aa0aaa023c9e70c221b2430f8826806b277c28880350132011c4f180eb851225c2023c51113be14b4287856f0ae229944fb848104ae096412e80eb008e004415a86ff145604e42e68495168d09064ef82b5057628ec155846b13b1011e24089df076628ec1538ad50072048423585e105760cca01ac04713d214444ef84f113ce2d1406085b3006a096a060c69f13e100d64fb89df01320ecc2788b450a1e14444f3856f0ae2299410580c1072a0ad4153803500660964236822f0cae1a7c4bb40c181320bcc1d98981140a25dc2d980c10d6a1acc12c825d01d6090435982f3076611e42328033054e0ad400082af0a1228a44a142418a06015416883bf0776167427785e11356185c15540558a060d3c027805505560b1c153421b8f72381c286403584160e641ca82a7027e0aac01a898683af0cd403940f5851223fa044c2c11201011e0ac89e905b2277c07a850f09fa14440448c09043627dc153805503ae011c275814302720c52023c9df13ee28ec288850f181213f4023421b84360224120404793c61374112815f054e1b4c02382aa8483277c04c850f09e213f428889e70766185c120828913c5022616c89df0132086c07a801313c2143c27889e70d560c741d98395027e11ac1b689df08d6026414889e300b22e3432f808914762764155436d904e032407386630db90c7626189e285b3277c04c821b0a1e13c41cb4285850a01644f44285828604e44f482f30ac109a64f480591446277a120c397072a04fc155801900ee173a10dc01313c2279c4f481e913c5075e4ef80c701320ecc0c0803900662b5410d846d0236093405585d48303277c1d980390cfd03d600989e101ea279c4f481e913c503d615a850f09e2277c1d987ce81e70ae420b40eb84b2096c134836d06ea0aaa042c9e90bc601e6155842f0596140a009c9f700260bcc4f440138026064c4f140138a22004c4ef804309e209e418e850f147601e404289df006627a2042c2a7011a021407580f701e603d42d3415190f6176c0a181390a05044e16c86468027004c4f44087812a1c3a009c9e3010e130c00989e70d3e13f42888a65022627b40a882c1002505464f5898502a21cec099816f1352130c02c828904922b9c4b8415192ee242444e889f145220fa089c9e7170e1962043c01313ce021c4d28891140a0b044f5409d8da60a12043c5110026277c26183bf10ca016462e8a6509fa143c0c9831d0ade15c41798199010e27b40c9851114ca0542043c2a71476021c3e8809d0226044412081d6813b0484225401393d2004c0c089eb013a277a0c0c013076a27a418e850f09e2277c04e8395011e27dc3698199054d02761798964802714bc42289df10ca0604297868d00262104422831d14760b4c4c189e70d3e1e3414b8aed13ba202c04e41818a5e1a3442283bf108227a44f3869f13c6064c261805903021a64148890d0781027639b89ea802729944f4852f10821a344ef84f1092e2c4c422831d0a1e1444009831d14ca13c424b8b1313d2066415380a28027066451d82a713ce1a7c00986f313d6026c4c286fd121220144bb4087813a021a297c9e9063a13c453289df0a62066429982a70a7a279c4ef89e90a62066418e8533054e0b4c51486130c2a1a7c297854b0e9a2bb43c388091091152e4f589dd0b42239c40488488a7b125c589453393be0324287851101460212298c2f313d114be4c187c312ed14b605180128a5301f42f6426393062712130c87504c2098c4fc431d863a27ac294809913bd14a618e89eb0a1e13c429482b513d514a61ca83b313bd0a364f1819309860a3218ec2b714ca143c4f384f10a521444296831d13bd14b65328b928a53143c4f688e513d10c7600b8015184a0c744f4849d0902300c5cc852384f2)) (q (ReplayFast.packedGroup 6 0x136a46fc01900422c020ecc1d913c514061f885590a02198246ec76d1665236e254866313c1235e4f682cb088610da048c9eb06fa02423cac7951a36349a462c05909860d2a336cb2b0cd90ebe4f5809507460ebc1cd48b993c605bc4e348a7980a2ef21fcc3f91c1d229604c823118522c3a451c8810539225e2a28b4085f30be452944c5898a316a09ec05f08d604f41c941d5934a25da0d3c1a7024e0752449cc5718d9223e30284308aaf24942ab48838e4a27ea43ec7250e2521ee1f9835090ef0ad44154875876a2112410cb6918322bb23d4c78d121513de49384f68ac7249c2b147518f460bcc54f41df8ea20f0a0ecc16303be07622cfc3a105760e4a2abc4ef0956155a297c16f0a5e25bc63580750b3d1dc60b78c6b0492156436f43c39a3628346938795126e15d45b88d770f522a643da8d8d15b628d47038e1b0ee614e41e18ba50ee2385c7018ded151236244108d728fdf12ac24e89168e1727a416687ee8b5321942d4463f93c605ac26583188aaf2d742ab43758002269428486490e1627ac1ba8b0105670acc60143d38c7e0f4a234c3f108d22d7a387c9e9085e132c203870e900310bc16582e48b370d644004557895613bc194438793d6026429d8556819727a468d80cb0f2d0b6e6bf83ad0b360e1c16d8bde90e727bc359829c90b327bc35a8618909f243c26883189043343441048438f1a249423f46fb8e9e097c3a846958cd21a52370c9ad0e5a2504370425385c21bec12944f189e218ca2a3c54713dd20de2688af490432f2c6af423382b208ca40dc979145d205e38c877d16b51d9e496876690170c141a748078956125448b47cd8766010c3e647fd892a130c245470b80b61b7a380c49b0e01187e4f788910c3d176643386be8b1f14dc4fe443993c60d4433189e08343074c0d0831882cf059c21c44e9853a27b21efc9b7092a00e404a870a84272cac5e6412d93c604b44f5821313c6279c00389e884271f4c4ef412d825a1ff4160849513c607f40ff8481042613a452989de8427279c2ec89e1000e27a2096c12d13ce18444848aac825b1ff44f182010406202c1ef89910426201c2c781290dbe156414e812c90170b0424a81fd03fe12042fd8a5313bd201e1d989de90030aec197467194fe19c23fec88713c608044f3861104061b7c14e8aad0ab227b44f487fd059a0fa409647fd83fe07f41018471121a1faa187c9e3033a014c18747fb8872156436f47cf819220fa3e1c153002e2ec429b807a8977008401189e905e610bc16584bb0a051ba61eb86e908391f0600389e68ed7224c5c047678f1a1d5a02ec0bb00b902c64f489e3051e02c20ecc9e303b2285c0ed4765840216ca3abc66308fd0c8e1918593122d1d564f386630ce91b5604d86d48163278c2678059077a0d3c21780bb0162074a3a9cc131341151e44385468e9b277c08d8b368e97166c00185728b3f167c0b282aa8e9327840c98a028e87126c14e454793061b5a0dec5590a8d055e0ef815703791cde15f82e707251cce4f6855507ae29da387c94505551c36003835113c11c2e27489f48497092c12446e584061b92380c9a50c3e2a1c36f46fd951230ac6c546f384d6180a372c5170dbd1b6e148852c8d8f0d1c40640d3819a034c1ca46bd93c20f6c33946b985d60e5a351c00713c11a66144805903b90e162aa8384810f277c235808705551a5e13c887c8cbb277c51d87c080c32b7c52580608bdb1c2438689e30522016418c85fd032a27822acc559136627b22f4c5370bd227ba1b9c373181e0c244bf8be917ce28f4608434593be01141a245a185e6235a02ac05513d1115e32e84568b0b2a3c2f643858b4227ba11dc385047511c623889e2887b0cdc57e44058b0a10f2200c1bb080900d62c2803483f707ec60042078d66081a187c30f13c50c86441832085b31c6416c431388020c4a346cc4713cd123e179848e8d032b344f141bf837e279a1a8c2f306a1134e26884d28adb13444a5451b93de15b428d452d8a5a279a330c97513dd082e1be820a88cb1e8c23243e187c2208232fc3bf1899196654a89e68ca329e44f3464783fe30220ccc2ff033115ce2b98d7e8c3f2bac4f7460b93de26944b64609803a006418646078046007c18645f3808606c22f6ca910431159643589410ac917660ad84a90b7906c60d889e0806312540184429885236246c586a51aae1d7a2abc55713d517064408aea855b0ab44f745bb93ce198c63445ab98d2279a2d4c9b111b5168e26889168b43213c4dd8aa10dbd167e0ec852f162916764f48353142e0d522cbc9a51029163e4f582c10b2d15f64f383db18d110ee70b8e4f10e510de4f6843b146e10da2bdc01307ba20d229fc1270a7e0ba22b9cd81075a21622b4c30d183515860c989e08abf27ac1608af08aaf0ad41ca454b82361daa14ac1e3052914ce24e8a4886d308041b4444b889627b2298c359065e0c9c3d182f5095611fc22a4255810601dc12a452f83b200a418c452d8b122a141e0447f88fe244a286ca3903a513c60b8831889df249c02189e0890f27a42658059090e1fba253c88716d1125e4c086d688f32b8c153420b811e082a232c2d10695117624a8b3c88a7029422942479c9e091c57985f31516194222ac9ed0faa112e1658b08872f198c43b437797ea363a1bac5490a76) (ReplayFast.packedGroup 6 0x12ac41e8b6712ee36542a4847718861e045fe8b63187e1a143c9810d1bca020428583d707c637e463a8bbf043627ac6aa86a5170e2f245cd83c31c1e38441fc83fb08c219942d9835f0b99020644886b312ee152425587a305a602045c386570e8227ac20483b314a61134294408191221acc4bb854909561e8c169805918ce087c44886b312ee15242558c670cd21f4c314874b1ad6346c3578d0516ee0bb43bd8309001623ec5b3847718861e043d18bfd16c630fc34287930f2e2f241db897b1a4e34f43cc879b006600e401b8c7517ce2e6c4578b73011a0b4440680a50102057411c866f0839020633486b311222c7410381710512092427e87a30402279c331878d13be35ac6bb8b6717fa23ec0e389e70cc60a244ef86750b9618443fa873d10ca09fc38f872d0c3a02042ac85050aaa20442af89ed103a001c40c843511221762040c86500b21744112842f03d6089421788650c2201644ef8663099627b44d28891101a2c4416886650b6e0af443a81090216040c04085ce83d7140c1a782d1021220346358adc838f2ddc5b18c7504da2f3c6b08d731b1e312c68d8d050ab2141427685550a9a154c4f6889112ee365456d842b038e1e8c10089e70cc61e344ef8d6b1aee31d41368bcf1ac235cc6c78d9515b627b44488c4b04be30d43578d1b1a0a1e7c0648a2901ea0b4c31481eb04ea09f450d855f000e1a9471184251682355412083b30c2e0e7c48f8abe83d703244ef8d1b18ea279c0f586a50e96239c4f541eb83d6388c261800713d6054404c8c290c2e17320f5cd771ac235cc6c789df1b2a2b6c323825f186a1abc21282331aaa0ecc04c82410302301c2ee41c7904e1c240e382650abe218c42d800712f2176451741c79b2a097c61a86af13ce31d4422855f0fe2001c3528d551c461092046cde50d5e346c6828b7705da1dec18488fb16ce11dc6218b63187e1a145e483b712f6349c69e8c75173622bc5b98d771b1a2b6c51a800b0f021e4c3cb87990f362a643e986b312ee15246338c3500b202343e98c6700b2057411c81c7082e115c36e846b052207ac55b85030c46070c4a2408d963a081c625826d01ea0a2412f8bcf085e35842818a49065a35cc0e189eb1aaa0af46c48c0f16f211ac544808d0639087e153805b056e300c33286ff08d60cd42bb421b8582294a086c20f0376192449389eb0b862782046c8c311aa38446fc821a802b37b470488d8801b082c4f58615021a087c30880c9001a0efc4f481df13c5003600a800d041627ac4d282c90c2a126c5028bb1011a1cfc27a836b17ce27845a0810d165611dc3438c4b167214540518c351aaa143c4248853050627a430a849b0d66270c4bc823b13c50a0e514876d03f61f642cb421f92ae19220efc05903990436595877b061218445b384771886082c4f589a50592185424d8a05186a11bc00587810d0e312c59c83b7079e143c064883d1076278c6258015001a27ac164849b1762023439f84f50a0a145405188fb16ee35546b58225190e0a244148249049e095c0b889e900b22adc39c81df021a048440f821f077a0a0c1bc86b316420b0c0ae8ae9082d077e6fc8d950592126c50286a504be30d4164836b088e27845f3878d15da16043e086451a0a3794711874703bd1ce63cf86488d0f184400a800d041627ac4d282c90c2a126c5028bb1011a1cfc27a80a301921aac1b58b4113c21ce43d189e913c60a243e08059156e1d9c0868aed151e048408f846b077a190c26282bd06b20974343473993d2082c4f589a50592185424d8a051656184447d8b7716ce11dc00a800d1762023439f84f514120dac5f38645179227845a089a712fa25e428a80a3186a355428789e304751a1e5748664842b085410885f084772cac3bd83090c2223ec5bb8b6708ee310c237800b0f020edc1e78de51b2a1a946b580c9051203d43e08ab71c460e5c3ab873913822ff468284ab0d0e03945c8823b120d252e1da884886d700540068bb106d5196e4f583b30cb5144649086be8a1f143c04685110e7d1ce63318739121e25044a3c485091221224a2c073055523663de80468e230bd426c83e313b5192e05e85b2808f37946f688d90ee614e402383ca8bcb192c2f28e188cdf109c388445788ae050420b41c784fe057433781c692870a44413493f800e27aa438c9e303ea21c2346c6630d1914364f184cb02de245414480590a1921c64f1828910e124de02280430ce524d64ef8a3b08d6025456a487d8d261c5443e44c78bfa131a499c1e713c524be4f7853707ae080400445278a76148400983e70a4d1d665ba8d1b0eb1247e1d082aa91cf02644d742af896a05c4317871913c601645c3826313d60ecc3e682c10a5225542558b110cf2054415781d2887f239c4f540058c121a2c00240e993be00e404c83b3087e03a402f895c8abf27ac1d9855e923727ac4738bb0922b278c02c84cb1171242e4f682cd1611241e6fc83c28d7b005415b8b948ce319c433b45f393ce2aa433a455d80b215720e3c5f313c106e64f081c7037224d42df86bc920b0b0424a83d500c613242178b469207143418c48fd9a3627a4357879691ef0af4155459589a20c142ca834b13c60d3c09b87d090172c4440548ef82aa1d92473c3b3070d039e04680e691cb28ec07648e188de2efa290c52114ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec0d08849005a1ebc3318672809704545118121023e047408d828f02fa0aac4a58736806f27a400a89e3021203cc309861509360b0c1ee8013001a0324514850905a6270c01b86d3116a15ec06e89e113d6198c0a781bb02ba18bc20c80990096272c3c68848829f27a416981a10da615ec4f08663125a19dc4f482d30da6004c26183dd0af62784331892d01ba27ac02c82c302ba18bc20c8417029e05ec249859709620b4452e80a5021a05d41de84510626060c28c85da81bf0ef43a9404b93d60264369805b0a3211340af85b31596012c56b8b5901be254a0ddc9e905a61b4c4f184c300b20a840b8828901ea21c418c86810556057c02d815083431e943d88848829f27843f1814f109208043d282d90c05053e4f082c3076a1ec40168602824708045a0410d918a27a2085c53d013904261df801507ba27a4009800d0212000407b89e2821300541ee89e905e6184c30a849b0586032428489c3006e22d448089e300b2130c144822681ef0bcc0af87fc81e7184c30a849b058600541ee89e9001a032424a82f30cca0d7c1ac80f3077e04344e18037116a2404155812281e7042c4f482c3002a0bcc24a866506be0f740098439001a03241da8839065200e408482c31056278424a832907ba1f644f5802d0a6a03cc45b80f68213165c168876d14520b4c084410b93d20b0c00a82f3092a19941ac835f07ba004c21c86150c2600340a7810b0a120a04424414f934a0a4c309861509360b0c1ee859709621db45148509138600dc45a8357042e24043ae815d0556135420082d7068d048e4f180f4821b080c34f8509000214dc2e6812516821d94347815312ce15da085c49509360b0c1ee89c3006e1f8445a89eb076603ca084c2a700b611e207bc8b3126d03ce4f58901167e0f7c4718392805b27ac29a827f0e321df42a58737072a00b428c886081bb20d43514047813214ec0234015802a27a205ec8b11389023608883bf0639005600a87d313c5011e102814e802b011c331801511222f5421840478cc60054448804709562f544884047802a278c30888910192011c101869f0d6a14dc07a8b41011a0054006842f14521db43c382c30e221992023c891002a198c02380371282134444886630a2200544f18611001a269406480bd0a2e0f941f1897709b2184c5768a290ece18d43b68787062a086c161803913d60ca45c38979128e03ec06e8717038902f600a800d017a1364514876d0f0e0b0c4ed40bd802a18444f180c90c2618545768a290ece07ec161866500c610bc07a408d8f220e5a040c3e513b5011e5ea890e806f15240ea401593c60164448800d019206ec0fb82d30d6619a404084d1002a2444255803704020b4c00684d90192003430889e303760b4c00a88910cd224442558b87041e192435981d50a9225e414f8081127a250426889a5128e0a9402383bf17c21f4c05e8a2f0e4a1b72023c2a505a601641a5834f026e011c4f08a2f038a11ac5a0403793d614d407b8263006e0b4c26c4037811a0b4c01b80f2811b278435c808d0436287404a83e313e903de4f582d30a6a13644488669122212ac16981f7037604344f58099011a278434b8037008e145c28c8ace81e70a9c1f180f301d30574150817105120682046c9eb0d72196c10d844c808f00dc153810716d5005600a82010102083c0dd89e30c22388c00689a50192145441e80470c92157a023c50b0a2a2244359897709e637941eb83e31bf231d42af8b7705da1dec1848477188623ec5fe8b6716c630fc3428bbf0f1a00e4682800b0f021e4c3d18d9509a201646b586a5170e2f245cd804700b2383c70883f907f60fdc23188bf08c2199419485b308d60ee418e828f04cd011e1e18d5507661f9c16080e9043602644aa893b0b2e008c0ac84a5094208bc0e089a1077a119200ac2010f4618445bb82ed0ef60c24005808108ee310c3c08bfd1a3624f44a084d10cd21acc16981f713c623ec4488e23001a35ac4d280c90d5e1e3441e883b16ce25dc6828d9516c6152461f86850f261e5c00a88910d6619a410781bb0c9227ac2e189e10b06157c46685050c56203200acde5011a1a945c38bc90fa60edc314897b1a4e34f43cc879b153200543e9897d12f21a946f288fb16ee2d9c5b18d6b0a0a016c153803718ea2f9c5cd88af16e635dc6c68adb146a011c01c854907660e3c3f380990b9225544ae8ad50dba0d841ac812302361be44418268808f35546af8d731b122a246f68e090f7a011c3b1875f179e09b4139868b0be1005605e8643098a10042f8815d000600546aa83b3058202641cf8b59083100563528de51ad62dc443686b30fa618a44bb86a50a920b4c6b58643098a08542f8840b000603dc6f2803718ea2f9c5cd8273115e2f3c6af87610ebe2be43b18a89002903de15382b718061732046c8910d6625dc2a48669041e07dc0dd89eb0f9a27840468aef11da05c4466880d01ea0a2405285af055d02364f587cd13c20b041d9895505a6157c04c8505089a257456a8359023604f413481590c86023426240dd88d6036406e40bd80b203d41448b41085e297402a831d077a0eec07b811f08d6093c5748314811b02f420c40818cd21acc10781f70376278c3088b7705da1dec184800b11f62244711800d1ad6269406486c3121e245c68287a30402) (q (ReplayFast.packedGroup 6 0x1c6443489de86ef2a6c18643738cd224421b1c7a3077e20fa18ec4cb13c5091e3d183b51081078e0f1805100e50736686831c8383082c15341b59a1e194a029c0530fe5067e5a78b2c829f067c4f140fb93c2064c24e81b481d70a9c1ec81530b7900be1b98d1b1a45009e017802703a5003606486b50d662bb4308800d0a4227a2006c9e913c61acc35a8aed0e0a185417589df0c22032402c80f501d6008c2b9800d0862149a006c9e313be1f4c30889e300b20a2435986b515da1c1430a82eb122212ac48784d1145200044ef80c9072e060c1ac82bd05ea00345f3849b008605a419382a701f60732006c6b30d6a2bb430a82eb072e1c144ef8d951bca1aac308890f13c635ac1b1869f186a2ddc0dd830902f61dfc0e08c75177e0f3c12f8c4b16ce053c2318c3d18a62c641a38d051a1a0cb461c879b1532008c26888fb05b22d0c3298bcb06c235dc6c68adb0a1e0034682810b0642198c2188e4f0c222ddc5b388fb054a0b6461e8b4318a62c64686832d0ca60d5c5e5836106ee36546f28e230d4a1e7454c82471ac22f3a123cd791b1a2b6c1238a891b1235ac6b943779b2a379471189eb1aae026430b8d5f1ad615cc6bc83770f360f2432640eb93c60a2448784d10d3e080c2e682ab01d6058c0e980b301ba16ca293c7d313bd14864ef8a0b023a03ec01f893a8a1f27b47118de50ab6235c51a83d71c9e215a285c27913c20e5c4f344fd9aaa1fc46ab44f58146016423580c50afd13c63088aac89db123420b44c5976e2f44456418386b2060a25fc5fd117112ce1ea8b4c859f0b3c5618bfd0cd9126e48189e2892f198c3e989e2892715342a9894888f310bc23bc03f104911965f18b1904bd118e5de891d0549118657985b888af2ea448e82d888a30294407443989a2130c48b442587d20b342ef43718bde0dc2205c7f3190d04ae09589e0880b0c4c4b4440393d21b4c30082a688031554100852687f712f450c43f9883a292c20c43f793ce00b435583c087bf2cfc031899a87a7312c12f83c398a631121dbc9ed02de199c3fd42a5854a2b0c5fe8c2e874b0b5c5d5893317cd07ee3bf81fa840f0c2c189878112d2081a074c0e913c50de644284f086eb06ec1d243739a7e2dc21b0cd3f16e50d5e69f8798868f28343ca432d941a34a2190c97b0f290c764bd8d2886370dcc620400b86e6002a184c30918810c4e1848c4286170c2400542ed8c8a1d1216cc6450e8d0b5e3228c3e859f2cac39142af96561dea152c2ed0e45073e2fa81ce834f0bcc48241a38346069a150c52f13c50a7e20286fa85271c044f7428f8e8627ba121c29b048615b43138541129d0a0e2ae89e2850317044f7426d803e237a133c8a313dd099624b89ee849309fc40b423b9122269a11cc8870ac5012e02589e684671a344f3422f8a4227ba112c0110d79085644283d2841f0fc437241db801e1f0a0bec78b0ed505d65b38175165611dc63a8b2b0ef60c240ed8693041e1c64331865082eb31d4595877b061211dc0ba8339177e08540be421f96ee23ec2ff42178f120c820edc17503b508565fe89e316ee23ec5b1421393ce278c0858d05165611dc1098bfd0de22ddc47d8b6716c5084e5fe837302ea05f41e78c75177d083e5fe8373061605d463a8339177e084c0be41fb8f0207ea0edc33903b62efa103cbbf067107ee470833883d724b43c6891083b7310c4b441c7897e227451441c19896097c3c141bb85da1dea0becc43187e1a120bdcc4b04be224a085c10b12fe0c240bd810b12fe0c24005817d186a31043c0879308de2cac460417b989605ec12f879318da315c6218b2b118105f60dd89e102fa23ec085897f06122ae45bb82ed118205d462187930d0a30fc5b386448377042c4bf8309165623040ba8c430f261a145d98c3e83070af4332417d821625fc1848c7716de05d459588c08217042c4f1417b9896002c12f878282eb002c62187808217042c5f38be903ce2cac3bd8309001611dc62187810f2611bc4b48685186a30fc2c88bfd15722d9c1b3414f96ee23ec1d2410b96561dec184800b18ee2dbc3c08477188504261b98c35001631043c040df8ce2278206ec5490a6e1982060c553024d02f6003856080cb09fc328405d831e05a40ed402580ca0094153404b8e322dea01bc67b13c100b601689de802b0c1426889e303a628e441b400d8d6628a400a89e9000200344f184dd080500b6308801507ba27a4009800d134a0324016803713c60164261857b01ba27844f586630a6a184c30a849b00961acc02e80c10b0218c405e809902e206ec33c867704020a2413f804516820c644e4837502bd01760068015002627a41ee802d019200dc4f180dd13d6184c30a849b00961acc29a84c30af627843318059134a01740068015002627a41ee802d006e278c06e89eb0a6a05745a2405d854205c414480f503a60c6406f815f00b60b3c0a8808d08d60174059841881e7184c5148aed13e5037e06e815f057227aa025c615145223743098aec806f18543d186d303f6307a016c2c3002a0f744f4800d134a03243098615093603cc084803700021db43c484b3111a299c2cb80a513d614d4085802d13c627a41ee82c313d614d402c80c902ba106420b817b09260c6c36280df0afd00b64f5853513d2278c02c82c307ba026402589e10586) (ReplayFast.packedGroup 6 0xbfc376408793da0c3c26e820b010d023e02c828913da023c089c16f1645023e22a89ed010e05bc2aa84cb031e0824145405d811e044c7118d9500ba198c334866b13c227a409586a5039e219430885f514e9073e28689ed04c639445b3821d050e3552095c05d0cc60a6c4f0408793da1f5448582a680bb044c04389e90f3e1e8459287a3011e388c6ca812b0a1a27b41318e5100ba18440e78b6713d63554352821c80bb044c04389e9025614344f6887f00860a243cf87a1164a1e8c5ff822300ba27ac3e38813160e0ed40b8867f002a13dc3f782290361088e0478113010e27a4095850d13da098c728879f0f422c943d18e231b2a073c4f58d550d4a2d9c10e405d8086151c1d9805d0236025425785c301d9087668d8d05021627a435787970aea35ac3cd81e717fa2ddc0dd8c05177a14346fc89ed11f60d9c2e78b27185a35dc6c68adb0f5611845448d891ae6357c4578c750a41073e144854700ba23fc04a826080bb010c1d9859b041614344f6887f0066016414487d100ba0904153855712aa0ac448b8163002904ae08980870f3e1e8459287a3011e278447587190c76249c095821d039e27b443f84f704d61844309883d17aa0d1458385c7119a232426a82230d8d09ae04389e10f3e1e842dd41ed84d61cbc39882fb0689073e59287190b8627a402c828902de132c0e9887103da16ec30888ff00f1021e043808f0226073c28689e8810f27b4089887f0862278454f89e908fe13bc25584d10a8e0a241828033002a05c40b48163056a184406488ff085e3054155831509b2021c1ad869b0b050ad64f4828909de21041da8557107e22f44328a2318ba028419f4241841626f20e7c2890a8e15540b78a9f09a2278438c892716d204ac23f83f11112222c438866714b628a4520824d17ee2d5a047c241011e073c0478241032a27a448a41cf93da073c14dc28713d5023e047824113d21432047c9ed0d2a0904349808f15da2f5416f8a5917fe27ac04d858a811f27b4089847f12462a7c4a0893d10fe10c44f489b10d2a0904349805906ba12ac43f804307660a6c2ab82c305760ad407987d117fe1bac2c5808f17f50d764f5835b107e22f443e86db10ca12b4511843505a2114219fc46b0c650a6e04a874d04c312bc2e142418226278433187190d261c24120861314fa2082120c9e10e32249c31d8663043a04ac4c98693140e1c2436e83450c261cac2e3860509ae0a6c48b41138a8e044c4f6826113d2064c48a4087808627ac1d9874d089a023c0438241064e050c1cd426193c2044c4f683e713d2001c48589eb0416057c48a41cf85be17f2089c9e900b2098c4f7857d093a010c0c984c30512179c2b8856f04c227ac00381130cd224342df85fd18661a7419f80a5165d044e089827f150a1c744da837906ba0d6c299411384c627bc4f4857d0bce15c42b7826113d62e3408981cf09ba12044f54113800e0a2424e804303260bcc261828d03b217c406480f502260c522f8c28900b21c2418a869b0d3a044c2358aed014222f40874533851201645c6849d0086064c17984c3062a1f4423584f50142043c22487e90cf90d7643286110bea2bb441f435b97aa30ca130c28900b22e3402182f309860ecc4ee859b0a66120415a835d06b605a43228a1903c202541d582608bcf15f413189ef13d21274021819305e6130c2f882c9018a082c4f580070bfa19240e78813062a09fc2f3464984c627bc2be89e90be2028c06280f50512016424e819305e6130c0db83148bcf0ed437145bf8c222194486883e8afb27a44f0800713d618ec38c82f3124e198c49b89d6883f281c30885e70af910465fd869885f30b0417c42c5857e0b1420f43fb809a0fea089c9e105561f4408943db85520f6c2df82950822180a0e3cae5038e012a323ca291609191626181930bb605a434c448184160ecc2408877054d190e5fe80348bff1a0c34585fe8b6b22242da463586be305a314c663125611fa072c5370c520392319c42f03c60aaa315cd0f1795018629b80608c5314dc56f46278e2a3212311c02300420dba30ec01900360dba300c29112b1151e4f7869f0a8d17fe4b1830c8a5727ac102844d123506464f581e10a561f4404a83ab073100ce0c880328bfb2a3c5fc45f1971a21ea2f7c04307660b043e68a5116a1146e1f888870a35177e50385ba85172fdc14545dd8eb2357a231cc0508c5176e105809c8a43312c29045cf837610142e781e717ce0b5c1e942638d3e098a296c6630a5917662e786ad1889173e5d583d285470a8c4ce45cb9aae30b22e4cbb706c1170e06487088b83249430289108adb315403543ef89d20b5c629402587de009214dc29b0ad901f6160853500f914a6613852888bb1e8c26c8169109d00be686802e873b27ac160839d08ba00c403e8a6e8a432eac29045b997562f8a1e1cc3d078500be196802e847b08f411745b798ea2c622d7cb1917a516463948bf6873b27ac16085350739160e44286328b032214411439593d60b0429a83948af71cac392898e8ac70324582456187c6107a2aec5cd12e1152e24a84ab11b624422a0c28918c112ce1fa84b28a7b312c12f864e8a5f14dc09245298d5e30b2293c25f14d5148662984e984be2c62232cc3508c90f561f883d509d1143e04c89888937008400f801904fe))) (q (q (ReplayFast.packedGroup 6 0x1341ee80490c22020c1d9849501120be44f482f30cc60e744fa837d06f6113407b87f302d2162427c819081070b54024c9ef00ba01341ee89eb0a6a1c644f48059010627a402c8289009202840d48a23077e1b22024c049010e1a7434d820301a601744f5871913de01344f4820b07ba14d42928237045e15bc2a6828900b2130c4f586cb015a0a0c18c86d3048a24b451183bb03c2025400082b307b5025651d814f051215fc16281b681070ecc24a82c1168a02245c682f317760e744fa846b06fa0dec226809501ee022c054839309f2020c03b81170d260932043c049009a27bc06989e9098627ac105805905121b2c369892d063205c414180ad0e3214d404386630ac62c14104815114fa0aac25a80f303420a52024c9ef13d60dec069805d009a27a4105828900b2130c1ee85350d9602b422686d31476176c0958049008a0aac15f892d0506016438c86630c0619cc51685a703e2057422d83bd077613b20a7c6d313d628ec153812b0092011415582bf144e05241d383a1083212340ae81f101bd034e02e89eb13de01344f4820b05120f7429a819d0336053c0af844d17e21b4c00082b908da0acc0318255009a053c38c819300ba27ac4f7820b02be0ae41ee8535033a066c5f8846d082e057401b806313d2113436982b308d61fb41448059098607d411e8203045e21c4122857f1446034c0eb423d829e170c2bf8871048a08f212ac2ab012a06a44e585ab0f1e21020f6cc750c85033615a83ca810f27bc02689eb010e27a2026c04d0c22219438c883f0f421e7c5928b04809b27ac4f785350e320ecc160804d012a046c1c9807713d2016408b869b0d3a2bb4144857f14460efc3e7404d93d601343b389ef00ba0cd410589e90bde033412a81ed01f1045e331856307de045a12ac7a30ece01742f783b30a6a27d40f6c4ab0e321e843cf8b250ece198c58286dd0c262f5419188e90c5e250433981ed0cf1033602c828913d6082c3b382c10766198c29a847f095603e412a89f506fe0e4c52884d9064e05a405380cd01ae213c0888a7d06c5095616083b30a6a095219ac9eb009a1d9c33189ef0d262af42af837d13d20cd4255847f0f3e2f542ef433593d601741d9853501f227d41bf815309b1095607c83df038b00fc1af832681f30b041f283e309b2294a029cbd514b22bb2026c66313d627bc29a871913da157c1bd816f0aaa0a2402989ef13da27ac2af837b0cc61c6402680a108160712026c9ef13da0f5c331878d125a133433389eb0abe0dec1fa804d0cc61e3449684cd02de1c642e18a3b0fae21c435b8678809b1c644f789e913da0f5c331878d125a133433383f5009a11142aa816f14b611ac2608577077e0cd4424803f0f6e0a54039405387660b0407c8095023602841c9840b022e014c12a40f980ba27ac16083b313de0dec4f68535085a28942e18a3b08161a6c34e87d701fa03e45768425003600fc38789e914a20c9c03984ab03ea1adc33c442d93d60b041d989ef13da15541eb89e909961ccc584806b12aa0d04505442593da0f5c1fa84c90cce12ac266440b818e032432c840a838b03d44f4416b80b227b4265835f007e255408e8073064e13640e281ef094a05ac1de83bb068216921f9c2a5123a06521f7c2910db90fae16b886f0796217415a43d58f760d742ad8df887a337b41ad43af867e35cc54c83150f6a2b6c17f8b490796386c3b982ec87370f1c6c583ea872336241e8437995e61ee21bacaf31c110d7651a87b886b728d470443459af2363a19fcd770f4d0c566bb8d8e86170c2c3c0430f8efe1e0217fce4f0f7d0bee727877885db393c3bb42d79ca21efa161ce510ef10ad67288776853320fc14c884085630efc1488690801710b418d897f180a19b45618c3d0d0a2efc5938c2d1aee363456d8a351c0e314c58c8d0d1a462edc6af8d731b122a246f68e031c3a19545d2800b0f021e4c19085750f362a643dd85390722144c73d429b802224d20d2c8dd0551068e0d281a285171a4c313407d80fa27aa135c3dd07a9098e28789ea84c310944f64241844e0bb2114c52913d1089e16782d6844700544f0421b93da1ecc5eb85590331076610d80ea839f2ddc5f382a516ce0fba01ac5ff0069023608e804d011906b66b58afe833327b4265856c832b0dd45de419185221642083c5750f3903864f683ed121502763c685c080bb073c02e8289032a0a240e7805d032606b40e7819305120174111826313de082c4f4828d03b2066426e82830da602741f9844d05660aac235809503521e3442084c3032621441da80e1091615c42b78107032106b64f5885105aa27a402c81d909ba1e340d641958f1a27a4286805913da1ea44218217002a065410c8b1702d20b5441f82c9077e288c05084d90b2906b62618841109203241df81df0da608220d4c611019223fa083c3bb075e041c08640e1835a06a40704223839e27b428689e8843b18443948826839f278438c863b00ba198c3c681b90446278438c805d0c7606e410e8217164a0a2433185c3006e27a400389eb0986264c02285470416016426e812b07e61b4c34082a7089a0acc0e782d51452082436442238b821a743098b04843b27844f4800713d6021c2a34209877e089a0e7c0590d02170c261858302e221c4328818f81ea0aaa095c059033a) (ReplayFast.packedGroup 6 0xc65d4837708ad00ae2078664802b2bb43c240018fa60004018800713d100063e9803100022194308883f0f3e1e8459285f5151e2bb400a87eb0b261b844098853109a2ae435087ff15de144439385c5086a0a8c4c781710af2205405288c304a50056018800110ca184441f879f0f422c942fa8bd9151e1e8c409885513d22fac4f68bd709960054018800110ca184441f879f0f422c9420f401593c212a40218065065206c42048666800300c4000801f004227a402c80f501420a2427a80c9018e288c5e288bd08920d8c3cf87a110aa2c942dd89e10952010c194832b056e0cec1538bfb02d206cc13f85ec800300c400089ef114227a410d8635038e2782000cb77037623ec71180310d4a01746f2803700962e1c3eb89e91ad636540158d050bde05d425486af0c6a00cc6aa8b9100021e8c0c18d1b05561e5c2ba8c750f362a6400a803100e61f4a00ac01509522f5c089882d0b6100566fc87b505ae0f2c15a87731c362d2456d886f185a2c9c5df840516ce0fca000c05d006e00c402589e9005618d45c885ef1aaa00cc3578043095205d46828d951ad601643eb82890d4a379468d87970aea1e6c54c8049077e288c05184d9054e00045f782b702c6283c00a860c80932ddc0dd81e711f600c45b38195062636546b58b871c461a9402e8de517fa14341b38df917561ed434282d707960ad43b98e1b16922b6c4378c2d164e0f4c2ec804917d2087a015c05d006200dc02589e900b20a240be8be1178a0efc30a8613019229f458b8a2914162c9436184a909a20054074816305563174015841a809700c44f68bd7006e27a426580e10e66112c0b787d109ea104201bc9e10cc6012c01b883d0f3e1e842d5403793d2278401b87670d5e05d40258d1b0f2e0a2402c83bf1446028c052886310b636546b58d0500622e1c5bb8be7054a23ec71186a500ba37943ab84ab16ce0f3404185cf164e30e43cd8a99009a365402e8de513d235ac01886a513c200dc3b386af02ea012c68d87971a0a23ec5bb8be7054a0f345b3805905120efc51180830b9e2c9c61c879b15321d5c2558b871c46156c5eb84870596109c1868b3f1aaa30b44378adb06ba0b5c1e582b50ee6386c1ad8ded155635cc6af81ed115d01366fc80870192282c5c887b505ae0f2c15a87731c362d2456d886f185a1b0402640879b2a379435287670d5e05d468d879718721e6c54c8757095618a45c38e2310822154026886f15b62d243dd82d707960ad43b98e1b1c1e3844223838911ea23cc10885eb0dea0bbc13b852c809b1abc6168d5501f201341bf815309b1020e3ab89210c520294431866313622af40438a290eda020c40740878eae2484314886310b604d44d886930cc61ffc43e857b091210d4170880f117622fc48c4083851610d2025cd9513d235ac14489e1006e1d9c35781751a0a00c45c3805916ee2f9c15286630e3223ec71186a500ba379402587a30f3e1e8468d8b250f2e170c0398c4b010e29f45ea8b67079a2bbc2e78bfd02e22c9c61c879b1532020c052857f1446047408f8121077a2e440448555049502266fc87b505ae0f2c15a87731c362d2456d886f185a35541d9820b009a093c57440839a3635ac68286a50962207c3668447053e34344578d2306c221bc56d835d05ae0f2c15a87731c362d246fc88d30105021e4f0804b0cc61e843cf85aa8107235440640738f421e7c16f8ac0809736544f48d6b0512278401b87670d5e05d46828031170e01645bb8be7054a198c47d8e230d4a01746f287cf0eae20fc42484ab16ce0f3453e88551232346c3cb80490b9e2c9c61c879b153201cc052857f023a2e440258a7d1196233c468881515de1f64079404b9bf21ed416b83cb056a1dcc70d8b4915b621bc6168d55041603e4025837f09b2029c22e407394fa12c43ec80f315de2324466880c809320fc3098abd0091013607c804b8a6a27d2024c83f1092185453e8a29034a1db43ec8586806f27a45bb8be7054a27840dd88fb1c4600c4352805d1bca27b46fd855b17ae132c5848733089605bc2aa866705a20dbc155846b1ad612dc22080370512198c38c86930b86023436886dc806f312c2028d951a3600dc1df8a0b019231d40258bc5177e081c68288fd164e30e43cd81cf1532343445787b51a460d841f54037851201645f0843d007e01cc0f78037077a0eec1a089f90772209201bca0b0e1e1e8c3e740318fa600c411980488063012434f80310c3200b4025403193da01744f5803705820ecc024869f0e32013413584bd051205bc4f482f311ae17b401881a9034e06f41b6404d98ea01744f6855b1bf627ac01b82c10092084c1d98d0516ee06ec47d869f0e32355c6f28e230cc6158c272808305222d9c1f9831313d217bc47f8be71ad6089c3428bbf064215d402683d70e0e312c0e7802f1b2a0ebc6af88ae809b27b426583b711ae11141fa84f502d500de02480370d3e281c0258613010d00de026804913d2025438c869f04d6130c02c89ed097e0a242e188ff11ae05bc50c8a070bda184c01b808902bd025648a89ec806f27b40b78001059a0aa421b862f07ea21c401b40898d3e27b4261826b11ae13d42228083076d021e016829281071a7c503804b0c260baa026c0490cc624b40f58599113e28a402540498e3227ac02e89ef0a6a)) (q (ReplayFast.packedGroup 6 0x28ec02a8403066e0d121e9c3d313d627a4200837d00b60f521edc9e7093609ea1eac9e309ba0a2423843d393ce27a41f380130e1a278a1e8c00113bd0d161a2857687871e8c1688502870f016c1c343b78402080c13389ed070a05bc4ef81ff03fa27a41308b8d054d0ebe4f6826108e10eae28489ee829b07f40a643a5823a27fa1cec5cd04f223bc434439b84061aac2f143918032007c0108868825b04b44f74297930226a414b437f85e6255219ec92706790dde4f5844d087d0dd635d822b0a92080c36c4373987621e209fc13f04c50dae6f282e686c327b426588d6868b06ac23542978d560a5a137c02f185a09bc5e840f78a6e30bc61a8c4b0a7a048c07b42ad8b720cfa103c19702b20fe20b2c5550bc502ee4f789a9055902ce12f8c4b186a06ec184817b068902be4f380ab93c61aac4d489df0132151405584cb13da22441ba82ac81571aac05c854513be01641b08663015609fc1038601015e1aac0b289ed005a1862057c1d301760db40168373016502ae02c80b906c2198c355854513be02644d783410156074c148836b015d0dd64ef80b9005a0d6c4d7820086e7145c28380f086db184c30a82eb13520ab2057c9df0132060433189a9055a0fdc5d88a5713d902ae05580ae86d7227444f8a2907810d864ef809913c209e42c540af817202bc2a2822a817300044ef40b3816602e42d9435b84f20cc4103434181660d021abcd050d5e042c3cb4345854a0f0a1a0c0b904550cfe622825e867b278413c84ab09de06c219dc3b313ce047430b8721160908c629b836a832f02dc325417f813209f42a1823082e705fc0cb8172866b2e8c194432d8452346a194c6af0b910c8e357822686272a4c51442e7948e30b417342ff894225820b3c9ed088a059a056caab175202b20b9c17313f1000600089e285c327b42aa83d714ee11e417042fb80b60adc56842f9948e00bc173ca9910de0b9a177ca9905cf2b6c16fc9ed1bf6156c02542c3985a0b7a14fc5c905260a7c161404d913a227c484804c81f3010c2548183057a03e2172c4ab03050ace6b98de5045e0d1454c82b2857336543cb8229045e21bc15c42e3823a0b8a142cd731aaa27ac6ca822f068a2a6456d808916922aac3dd8d7f1b020eb41258833050a0f2a15cca9905710b8e01f835f18450b7e149845f05bd0b8653b806a85bf047c16142dd87120b7422c42d78d4a3082019cbe712fe2784437829f1afe36041d688ad105e17fc019400596320014151c5b909d109be311861d04dd0a6e14d82a2815b02b46b94015924e21fc3ab885910e61e7c00a429f90de047c352829e858b084408f8d730851022656d842b01110ae63da8adb05710b0e54c8adb00950ae65a4824b04e20ad41e542778b9208dc0668a991aae1ed435282768113022415c42bf836a177215ccde5006d0ace56d8036843f1a9410f404b96920d74025403787a20f54125803707950a16223828480970914138804a8553245c48987a10b250a8e6c08aaa806f0ad413880370ab637e445440cd8b92117c149811f01990a7e6ab845e85372aac0d28d7f075a2f3c1738568852735ac119428b855e0794189821d177e00bc437811f1afe36041d6845f105e17fc60d81b4806b0abc0f28313061608743c98bbf0642291c1178d7f1b020eb4017882f0069033654c8adb0199022653087bb04960f2c15a808904e109de437824b15b60a2c1e540cd96920d7413b827101990a2e5a4828584e20ad2007c01f001e0a6a141c9e30376118a01bce1d006d09de70d82c284e3386c01b42559bda1da2129cd0f0659093e7118ba68497388c16b42459c460bfa11ece230ee908de61c833e84670d5c19f422f8aea0cfa113cc390f35087e1ab879c843b089c342421b8eb20d82109c7591ac108465db8d60840f09fc38441d7840e075a0cec19d13dd045e08b89ee841308744f341af88ae278a0d1c1af0345081e0f283a483e307945fe8689074a278c5f1891d048107be2198149072507b6265873a83cf0b2c24341e587e6278a0f0c7a30a05075e23281e702b906f64f781bd0dbd073e4f788870dbd02a605489ee834300740d041c793de269444089810cc106f655086d8812b1d8c6f78a61012906de5558285034906ce4458372834b1d8437e411f97ea0d12005cdef001501ee0ad853700f6047c5c941a180320fea0cec6b50dbd00c661a8c4b04be00c45a1419b8032006c387419593d20b3417882e4818727a440082aa812f025c13883ab0185064e24a84b280f301e44f4416187ea0584155419193d2016424388310e6905d64b98ad282d7054c20a415d986a2f9c1208b1904bd01061af804103c5053e04084d8826b080c1008618822b2974406406f931a01bc08a407582720d32037c07500de08aa08fc11f11ed04ae57b80af03a5047e0ac86b107f1045e4bc89988227159c4f740f7986a1d6c311861d06de09bc07b40f9848e0c9a07bca9b067903ce4398aec81c3311412f40d38c56357a056c4c51abd021e70d80868153220417140959bf61eec7018e1d05f60f2c0f282ec811b37bc1ba40898ab62aea000c00113cd021e1ae843a81070d7c5a34073910e10c2032cb7711f6090202ec391073618242b9404d91f22ab2025c2ed079500ae209802a80171794005404992762acc4e640379c461dca019c8a714d5) (ReplayFast.packedGroup 6 0x45c3fa848500d227ec42f884b0f421e7c284861880d325f4495871f0dcd00b60058663112201a406489e9134a187c0ce861910e600b457689e3077e243c420828900b212b43ed8b2f05a2287a034c89100d2246400589a5033a03ca034c00b1122277c268830513d2278c05c80f5134a071c0ce813500d2037436f8b410d662bb42a588bd1416077c256834505561364099813b02d501ae4f4818306b2202a034c9ef11220034312405d82de132c0928b410042058202dc97f114e211c6ca8d6b0d4a19b4056402d801a2752014cd6b0d4a2e72009c9af1561002e4f3802907a2004c4ef800b13d602642af805b0a320df434b89e10cc607ac01e896b113a227c13f8646805300a41e8801313be002c4f580990a6e157c1d9805b0a2a14641be869713c2129c103802d14760a9c01c89e909b2257409e893a805b004c1e88537001627ac4ef855f0a320ecc16089530052145434b89e1094e02640a9808107f216cc2a58b5912d60cea014c00b13d6004c4ef878d07660f4416089530abe0df4282851500b608043cf87a10a121e8c04c8537005200f41ad8613005a0bac4f489df05820ecc4aa89ed00ba277c3e689e10cc61344588823903b1017603580ab010900f60c08b5b054d00a6010800f013e1882005c9e70052184c009861505d6003400589ed07ae00f400e802113c601744c08069033227a202ec9e913c600f44f380290c261854175800b13da132c165844307ae0ea41ac81e10a9500f60e089e3002601bc4f48059001627b426587a307a214dc4f380290192184c30a82eb047600f41eb89df0aaa0a240b780f50cce12dc0e9805d088202c462480ee80df279c00983d113c6277c29b81c100520324309861505d608ec01e87d317fa3654352800b13da156c6fd8c750a96129c6f28b6713be23ec5bb836703ae30d40dd830903ca11bc5df8d05039a07ec1a3846b13d2346c35788ad1ad61724113886f15322b6c3da8b4904e208f41e5824f1c2e22a45558d7308be355404c8a5707662b5407584f4807b277c5f0878d072e142c1df89e900b2277c4f0815b00de0aac01e84a9036100a601489e8811f15541008537051a09a2014c00b13da156c63a89e703820f4400989df025608ec14c87a305e229440148d951636210404789a9052e37944f18bfd0512016451180a51a0a30d45bb81bb0612277c47d8b6703ca11bc5df836703ae073408583210d5e346c24388ad1ad60b4416585c9043e1a94437880f061a0aac2358a9915b616b401f81e308be2f9c6b9827315562f3c158408f85322c6c63a83d103821e8c4f38d9505e200a417a800b13da0c7468289df021630d45bb81bb061223ec5b381e508de2efc19086af04be312c4238b19039a346c45685c9043e27b41eb88d7061a35ac352886f15b610ac4f186af186a2ddc0dd83090026277c47d8b6703ca11bc5df825f1896211c58c81cd115a17244378adb13da156c3e9808f094e2ff45f38de50e9e07a407b81d104262e740ea42b18ebe1d8c0ea4029801627b44f383d113be00640144299801627b417d823b0256279c1e889df0532002c4f684cb13c50a6612a81db00530a34355835b00510a3601089e70a6e08042aa89390662048211dc3d10a6e277c09141db84aa01e2095c00b13da279c1e889df077e0d8c275887513aa0bec1ad802900ba132c4f1405d8016277c170402983b61972005c9e703820f4429b801313be2244016828d0562198c4f48511001600a43d187a10f3e0804284835b160a209c38b82910246049424d842f0306201c588894100ba0f0c1df8597103a171202ec9e913c60164511834f156a10bc0ac812b0b6500a6005801313be224415889e7005a0f440e084a71232152c45e89e309a212b41828289144627a429b81230142028c21e82ab069e0af40a7400b851a004c44882b113d21abc4f386630a22346c682802d18ea277c0e088fb16ee0f4429b8c350036182401f811d06be0b8c0148d95001627a40f189e280172f9c15289e317fa0a2461782a3115a002c4ef87a30402209443a83bf069e04440e181c91622031c062866507c60adc37b8a3a8017129c14c8a831232152c45e8de516ce09cc1d281c5065612b44a0875b018e031416084d904260f8c6aa8153083a1d842138df90476312c12f8b79078e35ac02e86a5001508ee4f386630476206c32c42b193be1f4c4f1428d93ce00b458d42558032007430d41c18382279a0eac35d011a09541388e17047a093c1e541c187a214dc4ef81230402278c5f5861113d2219441f89d510ea1e8c1ad8639085e209401f812503820fc4448844a8383004c4ef89e90c2220fc3d18beb07a208044ea835b0a6e21d40918639085e209401f8125030612ac021804513c61f4c3318b11100e0b844a0893d03aa25e40e085c50de60d0a0e0c7170cc618442b2851116c2171209fc13f0731004e4f4801313bd017e1df8c1d00be043a08acc1d00be0ac206dc059014a02842178c1d022902f64f184dd171a0702009c01313d6278c26e820b07662e3419b401393c6279c1e989ed005a001c4f0828d178a0f444f3800713c209e405e82f3098608040098a03093a0d440aa84f310d2036c3328c5e866f0e1c153412184020e7413483db13c1036e100835f06b20e7206bc9df01b6035c09081270d75075644881d480ab)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc4d0854d034501ce03789e100e62f1407c4073809a0f44100869713d501be4f489e300e601341e885cd040214dc0378b41029a09fc13e8275055613d413d80f501aa034451d804d092613640088bc5104901ce02683d104de01ba02ac2010a6e044c0ef8b4100a901be100852e80ab01c4155404d8002278a025cd05179e084c6b9831515b62d2404381b71151011600089e2804f0a4c08f82ee802b0114071400193d201644ef806913c2000433189e905120054101844f03fa28fc09a89ed099605bc01383b5048e211440983bf144606ac3858255047e02841558a3b07ea06640ac8111031a0fc406c8b6d0681009e4f4806913c200040268289002a198c227813513da05bc26589df00aa1e3458d86ef0d9207ac42089eb077e0fc43e285450cfe288c1b081d3004e0284025405580d2000400a813513d201341018d6b18ea30d45f3897f06120b3c2378bbf056a277c6ca8d1b1a0a1abc5938055013227ac6aa87cb0d4a0daa02ac9e900d2278400080150406198c2278a3f026a27b42658b0513be01540ac870306ea2db42ac83f102cd015600a8c7500d227840008c3517ce25fc18482cf08de2efc68d8d05164e27a40fe81ff09b21abc09a804d0406198c22789ed1ad60ad426589df1b2a19fc01f80390ae617ec1ec82cd069607b41df86d9037a211427e836a80970d0415540158512277c00089e9002a0efc1b186c9107e05ac422835b0c320ed44f684cb02de012c0fb80950d76026c36a805308a5012e4f484cb02ea2b4c2ac85d117ee01ca00ac06913c2000412f804d13be2f9c4bf8c3506120c2c6ca8d1b13d200546f28055010203dc26f816b15da312c0bd886510822ddc51183b511f602cc6b580a1079e23f463a8b67079a05740d78c2700de2d0c00e80231746052c5c88573046621bc54c8adb0096079c6fc406f8d5e00c45d1806f13be2b2401687670a9627ac44b82c1038a0aaa037c9ed1bf6156c005405593d218646b589ed099601a44f08001009a277c1ad80151bca30d45f3897f0612365468d86af00de015400d819b025e1e8c2788b7709ea31d4582893109b20ad45b3846f049201940ae80e113d6355461386a505cd02564f4825b04b201ce2178477018501be4f482cb06b20d3202ac1e10bd2049200ac66301ba01cc49380150f461e843cf85a313da06ac1d5819b03c2073a026c9df13d201a44f080070002013402a820302d627ac4f484c305e6307444b842e80ab013403489e1000227a400389eb0132130c1ad85450c3227b4037861913da01a44f0800113d2001c4f5854506b6013404c86ef0d920c0414483bf144627a4261816f01460f8436982f702be01541a081dc80df0ecc0d381cf0ab2250c0b783b703de26bc0f08051007e1754239831880bf27a417e870a809b01bc4f4806913c2001c4f5800100be0134432816b06b61fe4096826c80bf27a403489e1000e355c1d68d1b00de0d5c6b58a4705e61abc682800112b6008400f84c3186a2f9c6ca8b7700b20a24152805f13d2016403489e1000e27ac1d982f3003e130c33184df01762424160883f12a60f0403b811480bf312c05980a10c1e211c593809510ca017a04acc75185a2d9c1e6816b163221bc018861915b6034c5e78dfb085606943af809480df1e3427883010d920efc08d8289021e0282034c9df00d20a1c4f540698086278c05c82791b2a0bac04080f715da21041da84df04be312c0b589e90d5e30d468d8b1b1a0a0d5c5b3806f1ad61a942788b77051223ec143867f03ca35544238c45164e0a3406e8ae109f62a0440482210b0a0cf40348910851b37940ad87d300d20a3417342eb8c3227a428689ec83df27ac4f682bb059607ba137c66304f2278202dcc3512fe0c240bd86a51ad6365412f8c4b0cda016c45382ad175202244238b2704de21ba170c6110b110b0e42a8812853f07cc077429b973a022214bc04304f227ac00880990766011c47242099552082213bc59f13d5091614c829a81f30d6407c401785c2277a008c011002e0dda107c297041e0912005c29f001609da066c2c300160332024c04913bd00c605c8030834f069c4ef425580360952125c3a513bd05d6125817485730c8c4f442b7910a24a20ebc1d713c5003e010800e83b3147c56440af815e27ba04fc09f10e504ae095860a82970cd44f441478172052c0a38a010a920762156cc3505590ad60fd88fc85671ed41078271052f0a5c1e5405780ae1f22084cbfd01720422158cbfd017230d418d40018002277a14cc00113bd0a5e176800b056900b601689ee851b00b44f74285873627ba055c0ab13dd093e1b689ee82eb05d44f7424b935227ba026c04d13dd08f600582b28477002c142423980160ae2039c07313dd02260058088841f002c1254037801600da0f6c1ed13dd044e0058112840f129c4f741e18aba27ba006c00d13dd077e005892e83b314044f741d5847227ba0e8c20f13dd071e2cb89ee8013002c00441c196ca27ba0d8caa713dd067618b89ee82d727544f741618016138a09ec89d13dd04ae44c89ee822f268c4f740f78d6a27ba079c88113dd037644389ee815b002c28e40a58016136a04fc89b13dd021644f89ee81031acc4f7406f855e05ec18480b9186901a60038748805b00b44f4800713c500b6005802d1122198c28885650c22) (ReplayFast.packedGroup 6 0x14ec1cc813f0026277c4f58099007e19fa056c3f110fe02b2066cd5713da37ec2ad80cc81a72bfc15940ad801227b2013cde51aae034c0134085827a0214514804c810f0a1c4f5407d82c6093202dcdf9009a14dc01c804d07a2016c02683d1040200e429189e10cc61734174806f00a62fac161854d0aa627a424d839104fa09d44f18949000e01f443f892716d224dc3d1882480fb27a4029804d07a2080401c852313c201bc24d89e3000e31d461a8be712fe0c24331865902f62efc2a983910a9a2fac2c487270b9a0ba416186e110ca20fc6f28d6b0d4a27a468d83570d5e3414593822704ea09f44a487a3104a24dc255892b0f5a0b741608d5501b1016e09182aa80a700e402683d10b9a08044f5853b185216cc13789e300a6016c27f89eb07660ffc1314053809a0f444f5853b007208045a082ab00fa01341e88201007217344f58c2900de14ec5a089e907660aac0a6886504ea05fc029883e80fb058403880a480b70f4410085cd13d614ec04c8c2904fe16241488a970b662a342e882ab076601dc1ff839280a727ac3d1878d00fa124c4ae844c808f0a44394896e8073021c3c689e9007203e44f04039807227ac4f48087008e039c161805313d21e341ac8be7008612a4195405393d20204073804d007227ac02380870f1a02b44f180e300a627a41ac82cb0996140a029cdf917fa1a946aa8d1b06ae35ac523802116fe17fc3708663077e1e34682879f0f42188c02683d1108a016c4268853155226c439485f90e26204438b881d0fba10d44338053112a1afa073c07313c5038e4f489ed07ae112a06cc78d1a0a2c9c616886f07920acc5a48d9515b5035e16584cb08862c2a040c04d0072011c04380ad010203641e889e91a3627ac6aa878d0aaa27b46fc89e301ae0d642ce82d117ce1a941ab8d6b148e3414311802117fa01cc43285a906e217fc02d40dd92fe229c63a879f0f422c641518847185e312c2f98b7681b327844f180d7807227ac043878d13d20d64023859d026628441618072810327a402380d7007227ac05689e9010e1e341ac8047009a080426880d9149e04cc1a4813b058e27b43328bed095605dc33185a305520fc443f81d9059214dc252816101ba062c1c082a70706257419283b50586134c040884481b327a41ac80470b3a278a06bc1ab00b2278a05ecc75163102b6043878d13d202f401c80ad13d502f607c89e0815b27a400389e2810f011c01c89eb010e27a41ac80ad13c2001c4f140ad8ede2102043c047007227ac0438bc509a227a424b80ac810f00e44f58047010d02b61728912810f02b433189e3017a26541df8087026e307205ec9e113d20d6462f8a11076a2102056c9e9015a04dc099813b017a19944f18c1d132902b604383bf107d021e4f4835906a9011e3d189e9107e278c4328072807327a40438039027605142818363069a01644f14039814201344f483b307a22f141ac82bb015a011c4f08039000e278a01cc04d07a227a41d980a1010e2f141ac82bb015a011c4f08039009a14ec3d182f505e2082c15380dd16d2244425585608073166c5dd8039017a140c02683b30a76026415d8359059604e44f6839f089a0b4c57689e300e6307440987df15b102f6255846908fe27b41658436808f0aec1ac80990a76011c0218a11064e1e8c17a84a308d2113406c839e815b198c4f189e114221e8c41f886500e5021e050804d13d20ecc1e880990a7608042688087014201344f483b307a2026429d8d1b0f461e342cd8bbb1a0a0d5c05e803900860c7c0bb89e117ce35ac3318b1107e203641cf844d1b2a037421180ad10fe112c4f140ad986a25fc18480990c46008412f82011bca2e442c78a9718ea312c0bd8bbf059e038a043c08709a2013429d814902820e7c1be8bc5017a0a1c4f08663153e244c255814f1775021e04384d1071e2f1405e80d7050e0cc2043c0f701ce021c23a847b015903de26880bd0576125c06b40e78cc61a5c4f040e3964e211c5d6800a81bb0fc40b6887f01b9036604c853b04020e841d3838b015a02940c4818709cd028602689e907660f4404c853b04020aec1c983a102720e9c06c83bf06c61b2405089e281b301341d980990a760aec1c98139028603643d1859d13c503664f4883f10ca036206ec15307f1036603989e281af244c54f8c3b178502f6233847d1775021e1b9891280eb31741c9814300e901ce037804d00e6021c26180070179021e0398663051201bc02683d10402021c037804d01b201bc03980590512013415e80d70f460d8c3ab8a230956249c051814e81af01bc010804d07a22ddc47d80230c4601cc5e28d1b06ae2e4429b86630ae635ac10081830956035c21c887f099637e46f28d0507a230d40dd830917fa0a0c2378d9504be2d9c0f88c45164e089c54c82b316922b6c43785c90b6e22b206bc183094a0af417f835900b2140c60e834f058e21141de83bb076a049c50a832f12ba053449b8a3b054e035c07340d993da0f5c225408793d614ec04c820b010e1d9c00883b3057609dc29883930072052409c83a7054e05a405087a3060e158443f8a9f16d2088a05ec4dd13d6082c369853b02a20dec05e40a187660d6404c8bbb0a0605dc26784a509cd021e4f683d70895020629b802100460efc1998bef027604e41fc81531476)) (q (ReplayFast.packedGroup 6 0x2c9c45682b9179e0ca4009c21310de004a020c35f10fe0104268834f13c60bcc0f18b6913c101063fb89e10082278a034c04f06be007400d80190f461e341a7832b0c36134423389ed10fe278c27b81e313c100f604c83b301d900ce01c806e804f008400c82790c5a024c08d806907a20a5c03782c314c500561df8be0801722b4005401380520222008c227046e1a942e5400f9896149a000c9e9002a27ac01382c113be0ecc00080910022081429584d912ba003c2174011810e27844f38663002a009c000829913be27ac1d982c112a6151400888650c2220fc3d1895501420aac02a85cd00ee126c4f6805b151900460438c75004e0a644ef8d0502162f9c4bf8c350612355c5bb88fb054a11bc5df83210066009c4ef8d05021631d40438be712fe278414c8c3506122ddc152846f177e0c8447d89e70cc6005400980011b2a27ac16083b3012200446b586af013237946ab8b67007a057454b802f0c2e08bc2b98a9910de2b6c01b8aab1ae6117c4568d1a8067312c12f8847163200bc0198b4316ce0b62019c013004e00046ca8d6b1a0a355c15f823d034a2f3a00ac00113be27ac14c85450245000604389e10532277c0138d05021627ac5f3897f186a0c242a280991aae00043038a4502b202bc625817b112e04d43818203160a279c63a89310c222efc42383cd06422c6429e802f039a346c6ca80148003021c00989df004e35ac2af8d05021627ac16083b31bca355c000806d03fa279c26c804d12aa18442b980728003000401989e68003021c00989df004e27ac16083b3000225542b98d6b1bca355c4ef8d05021601ca000c07513c60bd417880130f4601c44f589e70a96000405180ea80eb27b430c89e7001a0112039cbe712fe0a6461a830916ee0a9423789df11f636544f38c75008a00345df861906422d9c0ae82f88003000405d800d05121dc2038c08513cd009e04389e1004e279c029c78d010a0e5a013c9e30f1a021c4f0892d13ce1d5c1cb83f106c2021c4f080270f1a24b44f3875713da0e5c1f8805315360eb40438be712fe278414c8c350612279c5b382cf08de31d45df81fb00261e34496875713da156c6fd8d951bca355c6b582d516ee05741a38a47065a011a029c01300c20aaa023ca9901a5009e5fe808717ce25fc30488a7053230d4336802718ea0a8a013cc7516ce277c00d801d025e18245fe878d010e27844968299186a2f9c013808713c2198c4f3402788fe279c16a8b770c82021c5f3897f053230d41848bfd0c12229c237830f0cda0ab41e78347003a36540f482531a36004c6f28ba30d5e033200ac0131746009a009c0870026277c4f58099076600544f3403593d20d7c203401593c207541038663124e277c02680c9049e00345ea81cf033a18c408b8491048619e400a80de80671844026401789d6076a009c01313d6278c04389e113ce198c49389df13d200cc0438be717fa27ac4f089e713c602e40098663002e2d9c33682cf13d2011c35789df0766341463a8d1b186a355c3d0879f0be62aa45bb806511f6092c0028d6b006a0a2c456845f1ae6365403982451452022415b8dfa806711fc48881b313da2224019404793d6021c4f089e713c6004c4f48663124e16d44ef878d108606cc4f680339452011c028883e802f31d408480b9056205ec5df833913d6021c4f089e711fa346c4f4825f189614ec61a8bfd0cc6249c5f389df1aae365402989e3010e27844f389e90cc6249c00b887f0eae245c46587a309961554100816501b6150200bc9e313d6021c4f089e713d2132c0b7855518ea080429d89df0132005c6fd89e302de15546ca810901720ac40bd8bbf067227ac04389e7002623f468d89e904be0804625853b186a2ff45f3897f13be355c1f88889111602b428d80f1089628a46b5819700e20dbc18682ab114e000c4238b19045208bc028883f0d920ecc3d18d05007e22b401982db08be0a6a00bcb69076607bc03a89eb13d21e344ef83b30f46006400b40758b9a0932029c9ed1bf21d9c3ab8d051ad61abc5938c2d006608bc044855f024601d42b98053155618446b98b6700ca16ba023c9df007202e410089df0b9a01bc614804704fe0b8203ac78d0d5e27ac4ef83b31a0a1e8c6ca80b9186a2ff40438be71aae000c304803f01ba0b6c5cf4051877e2194505401393d2279c06489df13d6021c4f08927002627b43b387570f460ecc160895500a5009605c8c3505622f9c167846e802702544ef89eb0766277c4f589e30172014429d8099045a00941bd84cb0116009402880b913be27ac29d8099045a0dec03a801308260e4a04ac20513be004451d408b947619fc04580a7139d01d64f184cb13be27ac04c8059012a040403a409593c628ec02c80a70c7d01464f38d9518ea03244f1808713c2198c4ef827f152e1624148855502de25bc2e88bf700a2007401c405193c602e4158817b177e04241e7825f186a021c5f382cf1896211c58c834706de05bc5fe866d13ce35ac26589e10cc6249c4ef8d570b9a0c34028853d03a6094c0fa8295185a19e411786370e9621bc04a878d0f6e210204acd05057e35cc55580891bf61d5c3d18094804b278c26589e7019227ac29d89df0132021c4f08663027e036413f8a970b120a44004855502de0a841f6802481b302e44ef89eb0132) (ReplayFast.packedGroup 6 0x16cc1dd84a1094a0302034c05b004e0aac02e80130c2600044ef85fd17ba28a4030800d00220a2443f820100d2097412b89df00d6060c1dd83bd15d101a612881710b021f4a030c05910fe277c3d1875108fe2da4268833d01d2278202ec02700b6003410089df13da1554265816f06d20174064861100b20934188825d00c2282c171824b077a0a7a030c2ab08aa0bd4061405d93da016c00682010002277c01c8c8700ba091c034405d8336112407e88550495016e006820100ba00341e889df10fe016c0098b6d0245016e12c801b00b501764f685550bc5016e4f1800d0402016c2aa807c80b7278c4ef805b00f900e601389df00720aaa009c00d07a230d400089df0e0a184430a861316ce2ddc3028c75055e23ec0f2830908de07ec5df809d1a0a0c840048df913c62ff44f48d1b0fa60d9c3578b2716d2075c6ca879f115a2aa42e4821f1896097c0d78d6b16861a94009400d8002013400687ca808b2f9c1674027804e008400c89df00de03244f180f513d1009e4ef8611008a00244f6802713c2198c1e885370042006402e802713c218443aa81bf0d4e2bb4432883e80bb016c090400b984e002a013c02713bd00de4f1800113be00b43e94011800205f4008803680ab28bc3938588808f172410f403d82b609e458180be806f278c10c878d08fe24b43e989de806700041b786a5044e17240234013979e004a017c6110099005604c82c101062d2a008c0010c262f12004c20100120f441eb803300c227a429b89df0022355404c83b30582295c5ad81810cfe197451d844d007e0394155838d014a1294250840d0aa22682008c0111a0a277c47d89e7006637944f486af0a6e00041eb802f007e0104171811d0192184449d801507620ee40ad8b93095207e418186e9077a0952017c3d113be0044682800911f6279c0198de513d21abc1eb807b002a184402a40159b2a35ac00086a513be042c63a83d1186a2d9c157830917ce0b3c2378bbf0642291c54c8b7702ba00bc4378adb006e00a422f88ad1a35004600489df07a227a4000853707ae2f845e280c90aaa014402e89e28013277c47d83d113ce31d41eb803300c237944f486af00021a946b58c350ab609e450d89e117ce25fc1848009178a00545f587671a3603245b38b771bf60b3c032815d043a07ec19f82391aaa185c4f18191051100261e88c3513be09e45f3897f0612286c47d89e718ea0f5c01980611bca27a435780010d4a35ac29b8d951a0a002468d803d06ae18445bb8b6702ba08744568bbf164e00442e48a9910de2b6c01b802908be355430b838b13c6183c06b82aa807b00044ef804100a900ce4f3803d000227a40368bd5107a01c4001835f006618f424185870786132c4f140339ad627a435789df007a1e34682810b1a361e5c00086a507a200cc036861100e2092c1d98d55148e0d7c61a8b7703760c2447d8b6703ca11bc6ca855b1896097c4238c45164e30b44378adb0f5631d400086a51ad6341468d825f16ee06ec18489df11f62d9c0f2846f1896211c6228b27185a21bc56d8609163222b422f802906f2083c138808d0ec61d7c5e7853d079a278c60b8be680e30f44036861113be00f401989e90f4614dc091807101ea278a038c31d00f101b64ef8001008201561e8805513bd00ce06489df07a2125c01e87a10f3e000402080330be6040c040808e8067277c0648001008200ca02ac03900a900f64f3803d13be01b44f389df092e184c30a888f0fa6278a036c83f10ca00ca01ec9df092e01b406486130c2a270401e888f166900f64ef803f003a006c000838d007a012404d83b50bae174c4248841100606cc189406d800201044ef406980d200fc08e806d008101a600082f313d1010603b87a3048e01a402689e9077e013c171835f048e0bd41788bb10496031451d83e3010a2f146828d1b13d2091c3d1824b18ea01341e88c3510ca2ddc0dd830911f62d9c0f2846f177e2c9c1788a3b02a60bcc24b853706ae36541af86a5007e047430e8071178a341468d89e9048e1e8c1258c75009a0f4461a886516ee06ec18488fb16ce07942378bbf164e0bc451d815305ea03141f182f30a6e0d5c6ca83bf06be1a9401f811d0c3a18240208de507f2278c0f187d317ce057445685c9043e2a6403984270eae37e42558bfd0b7a306c6aa8bcf057e01d2038ca9f153a379416089e31aaa078c616815d020e22b454c8070810b0d344f181c303921bda03bc497009a27a468d8bc506ae341402782e306be00fc08e801d0036006441283b5058621142248b7706a6186c1a782d1010a01dc2b589e280ef0b8c0bc84d11bf227b41da83b300ee21fc2d188b3116222ac2c688050e3501de30e83b31aaa346c63a83d1186a06ec18488fb16ce07942378bbf164e30b406380c507c614dc17180191bca021c0ad815d115a35ac03b4087819e03541e8822b07f204140c280b101dd02160e589e280ef117c11d407595f60b5c044407393da37ec2ad81ad056501c66ca8537153a0b046aa845f05ae2b6c014803680db032449d40698f9e092a020c04f06be13441a78d9505e6000408e803f009e01a40208dfb06be18244f18bfd056202e40f18c3513c22f9c493820716d225fc0d98889114e28a4237883f1a3635ac352866d10ca2f1463a85b901c20a8c682835704e6))) (q (q (ReplayFast.packedGroup 6 0x944f6400993be000c0068003097a05bc004804713be0e1452d800b07e20ecc02289ea801b27b40068047092a0af400789df0fa6000c00389e8801f254c1358149169900364ef83b313d600b43e9400b93be296c1fe83f1008a002c2a4802b0726052409c84328013008400e82bd0325000600089e9008201ac4f340018082277c02580b9186a27a402c8d1b171a279c17984c300d2001c4f58d570132000400489e909ba277c4f389e9009601a4003801300a227ac13e8275091e0dfc04c828900b2013c1db85490726008c2e6800d03520132006c9df13d201640118b8d01720aac13484b902e6019c03f8b308013277c4f4806900260dfc00689e7000e27ac04c80590172019402783b7114a15242e68023072500066f28953092a151401e8d6b00ca010c011808317ce36544bf8309002a080c2fd8039005e00dc63a81290cc62d344c88063145204341e088e314da08342358b6700920efc275805d059e00240198d0506ae1b3c237800f16ee0f3446388bb148e2efc11488ad006237e47088a99000100564ef82f3092a020c2e684c313ce0a2402c80b9002a225c0bf8275004e11ac155809703520e8c01482d5006900a64ef89d70b420344014406b93be0b0449f87d28083000c4f3403589d6288a014c3bd0231009e03280da804727a41798023004204e4098401393be00344f389e9000e27ac26182f300b202e4014827f04f201940278043042e009c1db85491452004c27581b9035600d4586402993ce277c00689e909860bcc05c8065009e010c10b83b7114a00a451480b504b6010436440698fa6277a025c9df13d2279c001804b000e1f4a025caf113bd0006000804a80cb0004248404d80020132030c001009900b6000802c80b700040a3405580020a12029c0010155014600080a8809f000414040478002099a022c00104c9010e000809e8077000414740398002074201bc001025500ce00081c6805f000414e402b80020702014c0010361009e00086de804b000430c401380020eaa008c00109bd003600080f28017000436b400981fe040c1a5400193be27a400589eb07a20264006800107ba14dc24a82c10a560bcc1d9839501060024226400d801600044f18b8d13bd002e4ef89e30fa6278c4f38003000e27a2004c39302a616cc5ac8420800b0d9402783bb09c1000e00580050006009c4ef83d1001208c44f6827902b614dc00889e3008608942548bfb02ae29a415582bd16d610540a2803b13d1002e002803713da14344f4400580063794013800113be27845f38299186a0034682810b00260dbc00289ed00120134017824f16ee2d9c62588fb0166019416c825f06422f440e68d951a3622b402385c90d4a2a6416f8adb1ad621ba002cc75004a2efc0028d1b17fa27840068d05053230d45f3897f004e2e4430488a7001622b41e282a28017278400689df004e383c70888f1001624ac49084ab1a3634143318025177e2c9c085801301960dbc00080470b9200ac3d180290c2220fc435885f00aa0e22014c0011a3627840068d05004a2efc593802700260dbc4ef810b0196011c2e48b911b2a182414c8037001237e45fe8be7005100160198bfd16ce0012019c9e1001a341468d88ad164e009c4ef810b0026032c0018037001237e46f28d951ad600ca002c01313c20a6461a8be713be0b3c336800f000a0a8c03286090c2200e2014c00104e62f3c10882d700520222015c9e913c200344ef80271722365401f8609002610bc01b80091bf22ff41b7829917ce00044128a4910aa355422f82d701122bec4098273179d002e68d89e1001a34143318025177e2c9c013801313d210bc4ef810b0196000c01b80091bf22ff41b78299186a2f9c6f287570f46002c5c8825f0c1200fc06e8825115a0ecc2e48d5508be35ac11d400b8f421e7c4f08025177e009c4ef800d1a0a042c00980cb1a36000c01b80091bf20dbc14c8c3517ce379412f802b189601141048b67079a35ac6ca8065000a002a015cd1b13c200346828025177e2c9c01389df0216004c0658003006e00246fc8299186a2f9c6f28001005617fc6b58b7f16ee0a9442380bd115a3654019402b9a3627840068d050cc600945df8b27004e004c4ef810b0196000c01b80091bf22ff41b78299186a2f9c00080dd115a011c2e4802b179e2d0c3368ba880570dbc6f2800104220b5c1e482b3169235ac16240138532004c01b853713be048a009c003004e006c5c889e10532291430389df001a30d45f389ed00120134017824f16ee0f345b380b311f6090405e8c750a7a34144ef810b064200040da81cd0436087c4f680091bf637946ca8a991ad6012a006c01100a600244f6400393c600ac4f4800300020144331892700b600344f6887f0026144427b86130d52250402c89b10bee296402e87dd103220743f28a2f0dce274c389405d8962197c407400d8012003202dc00d00a2249c3d18757001227b2028c7d313bd01064f4842f183900ae4f184d113d2277c26589ed10fe13dc3e94013924e30645768756800727a44f1805b000600e44ef80410001000e02e800113be03243088613002601645ee85fd145208540158003138201442418bf30afd00ae02e80130c2600044ef85fd17ba28a4030800d07a2004443f802700b610bc10082ab00d22db4015806b0306) (ReplayFast.packedGroup 3 0x178429f86788017277c4f4805913da12ec0b784bd017202645c682890022080c005819f0b9a0fa402f82cd04c206540bf83bd086e153c05b8235129100064ef800713d60ecc000400793be000c4f480070fa5002e4ef816f05120044101819f165a0154051805b054d00264f489df0012000c00589e10e92055407d82ab04f218b4030400b801605bc001800713d6003400f801313be000c00389eb001a014c00f800b02de032430a861300ae0a2401d800f04c217ec2e84013801e00944a1800713d6014c2e881fd03fe0eba007c003070a26ec2a481a6801b277c001800713d6026400480610192184430b818e8017)) (q (ReplayFast.packedGroup 1 0x2641d9800113da12f40b789e909760bcc02c800b0032006c01f80fb023a068412a80050c2e1c84171835f002e131c1de8c4903ea07cc524849f0932) (ReplayFast.packedGroup 0 0x9e713c6277c00482030172000c144800713d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800088440000000400010000000000000200440200004a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800088440000000400010000000000000200440200004a0000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800088440000000400010000000000000200440200004a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 58, 77, 86, 90, 101, 156, 174, 206, 210, 215, 219, 235, 250] 0x4000800088440000000400010000000000000200440200004a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
