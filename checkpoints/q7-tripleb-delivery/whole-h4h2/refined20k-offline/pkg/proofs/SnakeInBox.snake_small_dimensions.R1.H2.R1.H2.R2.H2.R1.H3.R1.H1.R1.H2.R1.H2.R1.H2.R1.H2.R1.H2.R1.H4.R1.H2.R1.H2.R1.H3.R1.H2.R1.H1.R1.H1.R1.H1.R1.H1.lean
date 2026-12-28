import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e234466891)) (.fork (leaf 0xee1d439833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdcdb224a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d88a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d82a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be35c678c7)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe75c738c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x16a2a452825) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4e89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe25bd24e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5a034)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfcdf23e2)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5d64234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xee5d53a8)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1101e9)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd5da4246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x132834)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235469895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc33863)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb824c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc2d7e23c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12e8ac)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb1d5c2b6)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xeadce252)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c244)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1318b2)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1131e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c23646a859)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb9d6c236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf25dd256)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16a2744a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd95ab248)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10a16f) (leaf 0x10a60d418)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee35c3b857)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf85e925a)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43a86d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1b235c6a8d3)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1298a2)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x122814)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10216d) (leaf 0x1035ff3fc)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [43, 59, 107, 123] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19e2bc4888f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x73066)) (.fork (leaf 0x1c629451883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xfedf625e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646b859)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xb7d68236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf05d9256)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124898)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x10960b414)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622b45288d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe0dba24c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4581300)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x4e01c)) (.fork (leaf 0x1822844f821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfbdf025c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11a804)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47b8f5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xecdd2254)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x123896)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1161a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x106605262)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac5d8ab)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b23544c859)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf45e1258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10c611266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4b817) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b324a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbfd782ee)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021e43a839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac668cb)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a2544681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xced96242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x105175) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc758723e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x6d05a)) (.fork (leaf 0x15629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12f8ae)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0x13224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb6d66234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12b826)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd65a5348)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35469895)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfb5ef25c)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb2d5e2ba)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12a824)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x105e04262)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622bc568ab)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a26c4681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239471865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1005f925e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646a899)) (.fork (leaf 0x15623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12c8a8)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12581a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10ae0e41a)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11e80c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c470881)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf95eb25a)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe9dcc252)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd0d9a244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1341680d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x10716d) (leaf 0x103e003fe)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17e2ec4f89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x11419b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10f1e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x120810)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb8d6a236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf15db256)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd85a9248)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10716f) (leaf 0x109e0c416)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2744d893) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12781e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x116a2b)) (.fork (leaf 0x11318d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfc5f13e0)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeddd4254)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd4da2246)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x107607262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba354668c5)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe6dc638a)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121892)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x101dfc260)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1101d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44486))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf55e3258)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b124a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x10ce12422)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc31833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12d8aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1a233c668cb)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xce595242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x102dfe260)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3544a855)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc6d8623e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6a054)) (.fork (leaf 0x14e29451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12f82e)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6565234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd5da4346)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1328b4)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235469855)) (.fork (leaf 0xf21d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023c440871)) (.fork (leaf 0x10f1ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdfdb836e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc357f23c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfadee25c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021fc3783f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1111f7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x16625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd259d338)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x105603262)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17e2dc578a7)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x114a27)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1161e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xca58d240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235464859)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba56d236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1121fb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12c828)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd9dac248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10c16f) (leaf 0x10ae0e264)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1141d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134838))) (.fork (.fork (leaf 0x10b13f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf8dea25a)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f43a85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe95cb252)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x122894)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x10e1a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10616d) (leaf 0x103e00260)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33857) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c4e89b)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10d1e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xfedf63ea)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4c859)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb8569236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x13e26c4781f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf0dda256)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd7da8248)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10116f) (leaf 0x109e0c264)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa34c62895)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11218d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xfbdf03de)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb4561234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xed5d3254)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239464869)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd45a1246)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe6dc6250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca38c52865)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121812)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19626c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf4de2258)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x10ce12266)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec578ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12681c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc05792f0)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f89d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf7de825a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x102a03) (leaf 0x13783e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac678cb)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x129822)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcf597242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1035ff260)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d639471863)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc758730c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x72064)) (.fork (leaf 0x16629451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfe5f525e)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10914b) (leaf 0x11b806)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x148860))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12b8a6)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a25449815) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124818)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x152874))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10960b264)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22844c889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe05b9370)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e18d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xfb5ef3dc)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1161f7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12a8a4)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123816)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbe15c0f817)) (.fork (leaf 0x1101a7) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x105e04406)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac578ab)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea394718c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1f23646a859)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbc5712e0)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf3de0258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x133836)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b2354698c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac33863)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11e88c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20238460881)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12e82c)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10d1f7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd159b244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x10a16d) (leaf 0x131832)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x11519b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1111e3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120890)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x610a212422843084)) (.fork (leaf 0x1c62cc51883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646a899)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb956b236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x10f1fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf1ddc256)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd8daa248)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10a60d264)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ea1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12789e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023846e8a1)) (.fork (leaf 0x11518d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11f88e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5702e)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4d88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xee5d5254)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd55a3246)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda19416825)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10760740c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x106a0b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394668c5)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe75c7250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcd593242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1025fd260)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1151d9)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d80a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf5de4258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b1360)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d443d843d9933a123448f862487ab090c1e487630fc101d603a84f3134509664cf811307ba0c82128c25904a10f4e16482c504810f460c0899e879b1b441e4c7ed0fce090a1e1c48b0fda1ed21e0c55513310ef62198404876b21741da43b7934a0bec1734207840e20ac1dac86104850ece2ac899884a3094411b407180e21a5a1d7c433086a1ad21d3c0d901b609021d2c43708090e8e40288070475081e4d18827040e20aa1cfc41f0d2d0e7603780a687172694129832e871326641818075014d0e1e70c8e2886530ca46374385865231b21c1c32918d50dd61948c6886e30ca4633428185022dfa1b7c28116f90db61408b7a86cf0a045bc436385022dda160c2c116e10d861608b6e86bf0b045b6435d85822daa1adc2c116d10b461688b5286b30b445a8435785a22d3a1aac2d116990d4e1688b4a86a3002c5a142d785ae2bc21a7c2d715dd0d3616b8aec86970b5c57542ab85562b42166c2cd15810d261668abe859f0b3c55942a3859e2ac2145caa305160a8c54a434785162a4219bc9970ed10cd64cb85d48667265c25b433193261252197c2f305cd0cb62c98595136d00ce01982368657033c4cd432998c6000463243278d761af435f86c104861ffc40089b6864b0bfc174432182fa267a18dc99b01960074068430b80de01aa171cac915960b6627889a085a32d1c1248b4885832d945b38115933e04544d442b796aa27845ab42a597022e0c146c13d133d0a065b9825716e909fe5998b31160e276c584400b95ea002c16982d7165a09fc5708af11602002c16b82ab165a09fc5978b15162e2c1c5848afd15de0b6456f427f963e2c7456b89d915b1002e171830b05ae2bcc1698ae505a22b541668ac705820a0414682a5056e09fc0058e271c4a295a005c00b14c909fe13f8a72856f0adc53e42a5854a2a2a146c28d15350a061408aaa85830b0455c430b95ea2c12171c2d705a60aac58c8b1b160e2c2457a8b0115e22b8c16ccad11592274c565428b851629fc1228a8085170a2c54142d795ce092c57442d385560b4456942ab85a60b5c15582a305162a945538a9f15262a545478a8301922a0216bc2cf15690b4e1668ac285a30b4416782c1156d0b461668ac4859f2ab40018aae859b2aec1238abc85830a041558aa885030a341408a98851b0a941468a88854b0adc1528a7a856f0adc1608e251c462952160c00b14c50ade13f8a7085570a041518a9685030a341408a86851b0a941468a78854b0a941558e231c42294a155c00b14c10a9613f8a6e85470a041458a8485030a341408a76851b0a341518e211c3e2942151c00b14bd0a3613f8a6c85170a0453a828b051a387470d8a4c851b002c52d428b84fe29a2140c2810516387c70e8a4e8517002c52e428194d609fe4ca8a668017264452c400980122864005427d8012285c005427b8012285400542798012284c00542758012282c0054007801227dc0054005800a271c0034257800a2714003424b800a270c0034003800a27040034001800226fc0014249800226f40014247800226ec0014245800226e40014243932e264c4d94241932a26444d8423b9326265c4d74237932226544d642358016263c004423180162634004422f8016262c004422d80162624004422b8016261400442278016260c004422592fa002a111c9790015087e4bb800a843b25d4005421b92c2002a10cc95f0015085e4ad800a842b24dc0054213926a002a108c89f0015083e3c18006841b1e04003420b8efe001a104c77d000d081e3bd800683fb1de400341f78eee001a0fac775000d06fe3b88006837b1d3400141ab8e96000a0d4c7490005069e3a28002834b1d0c00141a38e82000a0d0c73d0015067e2f68006833b17ac00341978bd2001a0c4c5e7000d05ee2f2800682f3178c00341758bc2001a0b8c5df000d05b62ee800682d3176c00341658b5a000a0afc5ab0005056e2d3800282ab169400141438b46000a0a0c517000d04fe28a80068267144c003411f8a22001a08ec50f000d046e28680068233142c00341178a12001a086c507000d042e26c800282131354001410789a2000a082c4cd000d0406265800681ff132400340fd898e001a07dc4c5000d03e6261800681eb12fc00340ed897a001a075c4bb000d03a623d800281cf11e400140e388ee000a06bc4750005034e2398002819311c400140c5800e11bc00240c3800e11b400240c1800e11ac00240bf800e11a400240b7800e119c00240b3800e119400240a58006118c00040a38006118400040a18006117c000409f80061174000409b8006116400040998012115c005409788a2002204ac44d0011024e224800881231114004408f88820022046c3fd0011022e1fd800881130fd40044079864a002203bc24b000901a6124800480cb091c0024063848a0012030c2430009017e120800480bb087c000405b843a000202cc21b0001015e10b8008809f08540044047841e0022022c11b000900de08b8004806b0404000403381fe0002018c0fb000100b607c80008057024c002402981220012013c08d0009009603480008047018c002402180be001200fc05d0009007602d8004803700b400040198056000200bc029000100560028021000d004e002801f000d00460028019000d003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0x170620789aa86ef0ddc4d445b58d3626822d9c699134116c6316899c85330a644d145af80021d3a2d6c8c5134d16ae0028784889f09f422740ab815626622d4c2e9134915462a889988a9f153c4cc45538aa6266228dc24b0a35169e41489a2866b045419a4221800208822d2c82b1345133e00184ce84eb09d4450429b8536268a14ec29d13450a8615089a2853f0a7c4d143ff848e01aa057c0af1331029e0538998815302a44cc40ad815a2662017c245005d060e0c1899e86f30de44d44381870226a21bfc37f13510df61be89a88243095c090427984f20ffa0bfc17f133d05660ac899c82a7054c4ce40678006019a0a7c14f1339055e0ab899c8b4709242d8459d918e269a2cac8c9134d164e314899c8aff188c4ce457d8c5626722bdc625133915e646589a68aef09f44bd4009801226022bac697134115ce46089a6819b03344cd40cb8196266a203c407135515c62bd899a89bb091c26e456f8afe266a2b6c5751335124e2be899a88ab15dc4cd43938af2266a1c6c00908a90d5e1c6839313690d364d3892508da117a021c04309262672167c357069a2cec59e8b33166209fc2b6834d167609fc5988b33167a162c58f8b23161a2bd4167456d9332038458e8b23161a2bd4167434d869a15b42b7834d15ea0b3c5878af7069613241718349054614141a38a8d13962a3a2b7c34d16122c3457a82ce8adb2c1c5868af5059d114e69384531a5105460a8899c8acf266438584ef078115964cd8201009a032a068c0d1133515864cc80df015115764378875136d14162828aa089ab13546f6455989aa37aa1a6c34d16510b8e1718acc8993132456d455793461d7444488268aab2684276854d93421afc34d453993460bfc3ae882e8a6f302c3618c0c8a63268435e85bd0d3d14be69388631a51147e62481ff188d146660c8c0b13ea303228bccd50fde335a28ac871136d0b9617289a48967044c1bf405580aa12cc4cd4513923612da288c4ed1112143e1e484c3048506160c2899e89cf139427384e11346266417b80a68a1b0ba44ff82e48a17217c42d89b6877b0ef44d545098bf217fc11d41ff83fe1cec4cd450783be074223ec1b5036608da1a8c5030ae90b8607c81010f5d0b4e170886313450b46306860f04750b1e122847c85871e2448c87b88583268434f8a310d350ade2dd8696806b00d402e82368557266c19589d701a90a0616382c31369002e15b850705020b041668b6305a2002c57a82ab15fa0d4413f8b1080170d4413f82d3162a2cac0058b448a0f0a945c642b797422e7c2838b8f056e2e42283c2cd16be0d841b78359854a2e2a166c3590a0e0d3459582cd05a62c5a283cb41069a2c9c58e8b1f167e2ccc4ee8b30869b0b345898af5059f0a2c57c42cd85160aac57f428b869a141c28482cd059e1414145450985c62b3a283c4c915b91416282899b153a12cc54f4505953a015454f44f398aa001c62b44f19922001464944db993e1e3465044d989b2266c6ae831f1ab513666ad889b1ab9135e6df89211b8113566f484731bcd0d3e704827d1c150b5e70880091c250b4e1558b0305ae13241698ae085570d3c26a82e3055513562648ade85c72b244d08acb05c601d44cc44d3990a26a411f8c8289a3170c34b44cd821e062c0c244cb933e063c02483d089932b5c0438ad8898f2cc459985a10b3a090a0c0cccf19c6339466a8cd71992280c660417d933e05f401b8180898b090c1258240837f269c0fb81bf1181130e3ab87b88983221444089b6897f11cc20744bd8d7e1af41e444bb9252245448444b79216291c48244b58d3a2682258c5c30d3912be48d89088957147c241847c895322743b744a58f122464484449b8f2e0ff224bcda30722369224ac9a102e205a434c4179934204141218179032e1a620a0c99b023605042bb448f88ee1b4c1f6447b904a268a23cc695134111de36a86d9079111d66938d29059621dc4d1447388da269a205c40b1355018615a8061057511c645188a5047511be313899c88db250c4d0446b933615e408b84698b0a090a233c70b0e121c3c4cc899d008202a2111c557133108463c987950475015602a899e834308440d08223136d0d0e1a28343046d11961d883b91369118e44d899a822f266c2bc81170ae9118641389a288bf230c4d3445d90e621e4121445b83f2116609281d286f70e044f2837a88af19dc33a89b688a721ac433824283471f040d187b488a3278c0c1444d8f1e1ec2225c3c90f6511265df8bd4888f13dc35a4445943e15fa221c82f134510d621a89988883267c0c389e507a110d62b185690aa510ae6e982791ba90fce0f983f28597349c1658d288853090c3ab882e88430b944d24087810e14144cd441f99f2343a20ecd6704ea35a2209cdf30825033e4cd81f9019d106e17289a4882f0ce4202427b84f637f2209c27b1bf510463ae89a2836f06dc4d086bd0d7110363b089a68813147426e4401911a0ff617389a487f71ec452187ae84f737dc13d8df887f30f9c4d443f7933615d4515857687d70fac4cc415b82b6050c35c43f5821608ea1f9c1ad039d061e0c3899e87e304fc0bd824287df0b944d243ed8fd21fac4db43eb8aa228ac2a743e9934a223417343e18282083c12143df8fb6290c3ec4207840e268a1ecc99d0e2217f41ec43db8f0e) (ReplayFast.packedGroup 6 0x15c2383c495036d1bbe4d1875d1282118236ec48d124a1ec236cc4ff09b91b564cc8887091a266427787190aa11b4e0ee81ed03a51b464d3875d0b860d32366c99b03f20342364c10101fa154a08fc575023e12d2363c1b903760c822abc9a31282155a362c92912222432356c0ff0afd1a962df88dd0ae5002649680088d4706b432c4217842e26da34fc485058d1a7604380850ad91a6e18882ea8bef17ec2fb823a8d33121c163434193560d044d4469784ae0f4a34ac99909d6160c1e04687934e15e42ca87590b7e090a104c5950412117a33bc4bd079219c62df85b28cdb1d4c2d7466b8e1217f438142d985b22662228c99f08a20f42110c039024e00ba018c239044100b6018802d0b8919a639687028ccf06c40d782368ccb062c0c783d28cc70cfc19e8236829f053c4f381508cc3056432fc18b031e090232ec31105d5196e2fe891f096d19660f981df024a07621bdc37b135111b623689a68a2717f428946578a4e1372182c3051112268a32ac26104c608da329c7670b5d194669a8d370596346c67e8d0686bf266405789d101510d2e2f28609182e17ac1948c290696136c30c8c0306be32dc2f68625183213cc67085f9083e30b467a8d0906aa0d9c65c8ccd19c633dc685862d1a4218d469a86371a8e18ec1c185ef1af609ec6c483611b360b5c6d5841309b217c2327c99901de193603980aa8c97360c6cc46499b0636521bacd771aa60dd2323cd2d1a7d134e2698d1c8c8b340c68e46439a06345a2fcccdb19e10d261a48cc48bdb32c466244f39962332a1afc4f306bd136e27984da8bd7304461245e9982230aa2f3c36317f517965f38bfa8bc72f9c600435b86b62f52142c285175d17865ca8bae8bbf0a145d445dd972a2ea22edc4d30bda3462269c4d30bd63412269c3710bd233ca1b8c35d0bce33721aec3490bca331a1a4c4d306920d741b88c7889a7134c65943498bae0d242f18c3c8baf171c2f08c268b8f13142ef8c12898b0d8c2ee8bfc86c70d8c2ed8be886c70d6c2e38bd686b70c2c1b18bc086170a141ad8baa854b091c185428586a60a945cb4283850a1fd43fb8283098909f638d827d110a249c49f897a893f227424f449d9266127226bc97112a113564b888e0897325c443e443f92e21daa212c9710bad0c8e4b884b884cf0c8c1334387887e1092145c28b0bf10b8e1458b2305c6135c59c435385160d4c1c38b24885710ac26a45f3885617ca2f7c5ef0be519066d08db08c7f367c6d8463d9b4236ba31dcd9f1b5d18e66be8d8e8c6f35f46c646359a960e12319cd251a7518c66918d3a8c5b349469c462b9a4634e2314ccf91a21189e67d8d0e8c4b3344673462399a6339a310ccd119d118766698ce88c330db465e432998620ca230acc330651182e6048c1c8c13301c60e46079812307a302cbdd17e5180e5ef8bf48017002c5e6460180162f2a2fccb2306a50a2e2fc828b15f517e657b8b0e85af380416b436f9bfe0b5a1b0ce011c090d666ff8e04859b0b345d94347859a2ec2005c2cd00162eda167c34717310b362fc835906de0d8416782cd16c117e61a38b9c8beb0d1c5cd42d79c060b5a13dcdf504f513566f284d48be7378c26a45599bc215622f8cddf0ab110ae6de842a8bdf36ec21545059b72141226ccdb70a0913266da84c8870b35641c243839aae0e0a20ecd55083a13646b0441d883a35b22f6cd010bd733bc2f4ccd90bcf330c2f2c4d3195d0db6640836c86cf31fc1b3435f98fa0d7a278cc7b06bd136e63b835c89a70dc426d84f118ea134c64344f189e2325226dc4db19450ca6622832886ab310c1aa434b98820d2a28fcc3f069513ce61d834886e3178c1b884f31872147c62544f389e631622f1cc230bc3303c2efcbf90bbb2f942edcbd30b8f2ef41b1cba706b70a945c94353966e0b8a152c4d7054a0d8c1ad8b59166a0d4a152c2a51709135e590838795ee2c2a151ca8f05450d3e54682a285af0e1c16b834f1c1d0b5e16b8e16870f0e1c26b834f1c19135e16b8e14885710ac6e884d71b8d10ae2158dda8a0b14146e784d71b8914162158dd8899313246e684d71b8513262158dd6870b0e1426c8d64870b10746b84383870613646b14383883a35ba1bac37509b2357a1bac41d1ad50db61b6837509a6323a1bac4f119390db626d8caa86cf0d9c1b684d319190db62788c9a86cf136c654435f86be0d9c2698c8a86cf13c464c435f89b6329a1aec35d06be134c644435f89e2325a1aec4db19490ca6194835d0a3e314a1aec4f318c10d561c283550a3e31421aac4f318bd0d2e1c1834b0a3e313a1a5c4f318b90d261ba83490a3e31321a4c4f318b50d1e1a3836d059e2d741af4347854a2e22171c2e306ce0d741aa8b5a85c70a945c342a386961324171834905460d1c28245158b8e268218fc89b063e266a261c6bb0d7e1b0435e82430982130a255c509042208ec25684aa880b26ac218840488eb349c69484750a2914e617b853888c7269417982e886330ba418c846280d7091c03f806a8bab091c041806a834f091c037806a8207092409a81110205068e0d381a28ba7226c20d4409848e10220dbc1ad036d0af615d89fd057903564cd8023003e03522e8c02700560ae22e7c2bf13ae0ae22e5c1d113d607522e4c9a10d3e289434e440f881e26aa2e2c4051355))) (q (ReplayFast.packedGroup 6 0x11f402c829e893f24644d082970eba0b0c3da8823110e010c053849583ca077c2ba81438b86267202dc05b1341050618889a3035a12540a0405b80ea13bc11680ab002e008402d41419342266c4d189a712321d743dc87b5110e010c0fa82430d7e13b40a086b90b6612b42e18143066a0cc424f85d883eb269c48c89a30eba1ed402187b9110e268400286970e0e1f8c0df81f50d22169a383c929125a130a34bc9a10962029c11680a9005219862d985d18b8614544ce8593824a1982258c1df133a079425889a0892b26840db849509ca059202dc47d0482016c2e8443f892a139411d4007800e021c4d589a1097a05a44d282af097e10fc39982f7134e0c441fe899b09ee0f2433b825701e616fc03a84b50a8e029c0558017004211f41e9805b057110fe0b48007135612fc4d18087087e26944d584bf13460c444cd84f709fa0f240b2443f87de0ad402d847d0032087427b84fd079205921fcc9a513360c441f782b5043a016c026847c855f10c44d4422d80ea13bc05340f3934207940ef84b50b7a2672077cb33166203bc079824082cb26844d3816512321d742df89a9048a15cc23e88dd044b08e41bd421f831212d210ec593133506a60fd83e3071905964d389190eba11c42df845e82bf11c42524007935606b44d084bd0fd21fac3f38169036a06cc4d286b90d6a04544d484310b8212fc00389ab135210c425f89a505ee081a003c5a907fa0c44183830f0caa057c20c8415000e26ac0d689a1097a1ae435a89a90862269c48c85c1082a10644d285a90622266c0da81b307fa19541878307097e04543e38055095a023409e890702ca08743cc83f882cb269c48c89a50b520c444cd89ab036a06cc1fe8655035a268425e86b90d6a241c484822502ca11c40d489a1052e1d7427287b10b6a102402181e5014d06a60d489a1081a22e425a85b303ca01d427384e109be02ac14f83c900421a5a0d4c74f07920cd426f854d084a087c4b7896a800f1b343ec8007047e04f41bb86d30e0d001e4d589a90862269c48c84150fb2241c484823f044a06a41bb833707ae10fc003896f0459057e4cd89ab036a26940d9865513421c9c4d189ab035a268425e86b90d6a1f1c25682af0f3e1e6444283f9027a06b44d084bd0d72057c4d3874f07920cd427684250b66184c2e18610855f26ac15747278e4e1e7c3cc814107921d3a393c9ab055d1c1e1eb89b48d9b26a421883e706ee08e423e801b003202364d486d3136a0f5c1bf808d030505064d184ed0282169a1fcc9ab1342241c484822502ca25ac4b78425066a1d3a157c9a31342269c48c86ef0eba1d3c27683c8845b08b44b54207934626844d3855712321d743a7851082d326941fc89ab035a26840da81b3134a12f415781ad134212f417b8305040e01540b480e70f2e268c4d081ad1412215c41d84bf0e0e1ae422184e502be1c9a0b4c30505ee06b44d084bd00aa05a43cb4207860a0bdc0d689a1097a1f9c36689a3035a2684504885310ae20ec4d484bf0fb21c1c35c83e7040e110c272811506ee17343a882390f351b3635a86b7010e215427d8503022a1f64121899b04ae0c444d486cd08620f9c1d3823306ed0abe2d483fd06220c1c18782af055a19544cd85c10a0611b435a86b910a620ec08a89a906f60ddc04783e707ae1f64256879502be04f436989b50832269c4d187650eba1e8411d4795935606b44d084bd0d6a20ec4a489470b8211b43f487eb0fce001c4d181690f3e28f42d384ed04861d3a1fcc3f910aa1e5402a87e087f326ac0d689a1134a0fe44d081ad05ee0c144d187a90f590fe62d482af055a0fe44d581ad1342214c41d89a906f61f8c1f38377022a06dc35c86bf0486269c3ac87ae87f31ad435786bf0d7a04543bd83f906ed1ebe46d85aa8f5b1ad435f86bd04860ed43b188588f53268c4d08a0910a6215c41d84bf13521f8c3838443040e0f9c2728751036e173411d8115048a0ddc11c847c8f4313942d34007934211b44d58419134e26d448c80070da6241c4db8125043e12c44ce479b8476091423e47978d6a1e56043850313360c442c9c1f9019505a64d181ad134212f45048857107612fc38386b90886081c27285cd02da05a43a8879b0f3a08ec2c984ad0ed2266a3c2c6c1136d1e0e68f8d3480db01b41ff478183f204ec0e7405180a208823bfc0f901d611523bec9a505f60ff412a824f08f91dee1e482430ec61f8a3bcc2f707f91dde3ac87b481f715ec07d857c88df1424482410583ca077c4ce848b123e1d1407e81050ea2142423747758c7635ec3b687739b121dc66cd8daa85a70b4c120476f9b920f9c6e5476d8bde136413d85f106b2104c1b7476b86ae09021a5cbeb17fe0d2a3b4c1df08b51d963b38753114616ba3b0c6bf04851d7e35f851a8e9f269c0db85bf02ea15ca3a6c30507f91d2e1f7874984be096c23e4747934a16a450083fc8e8b122c48f87438f6628f43da474189ca137239fc6bf0d691cf61e482430eb20b0a39dc6bf09f61ad239bc99909121ecc36481010e6b288c1114733934a0bdc2d4473188be06242bc472b839e27a40ea47278ea208ea240c481058d1c5e0cf81750d6d0ef61de89a88e272464214c75d01fb1ec407e87b8840f268c10383b509da10a2388c4890b0a088a383c707040d1c3e4cd858309f2) (q (ReplayFast.packedGroup 6 0xf740888320850733541418cd680eb01d44d04813849e095411b42e9934a0bdc174450d8a1a2692408cb330b162cc2254c9a319fe0b2c254480f83e6075a405cdad1b26365a241c99d0906202638c857a9007368c1f38da490030a8c230835b17491ff64cf81f3022606123f2c27b0be2104c3de46b18d6228ec35747878f0e1e2c11d46818d022682359c6bf09ee1aca3e6c39b13511f0e4d2825305f60b9a3d7c9191219180638489a08017118430087c317461f043d7800a8f870d1c00547c187f22e3a3b7cd73068235d2230cb55134e14545ab434f93521dbc4cf42a3854611844cc8491069d04166a88d4f020a1efe44689988f7b381c16b47af859e0b323d6c1f903351ea64cc81df0072029a3d0c1e5028615d23cfc9a309da21e423d43e791ba236c121419987ce0f74483404b8332012c220479b827604f448246a58d4a269a162c3e707ba2432119c233058a173a3cccb3301c22cc23cbc9a109be15323cac23d061a0afa3c2c039005d1de607a80ff08a91dde3bc89a481a7034c064856c8eeb15c4076856c8ea3269c12186870eb208343dc47119332161424487110e9f288c2a9473f89ee1cfa3a5c5870b1226da388c71113311d162b48a230ce111ae4cd8243094e11aa39ac99b0b0613dc2b84727934e268405b80c10b7e1a1c0cf84b48e2b0f741d6417382ee05cc1bf47078f6e1ee4248892102a1102627e840887d7266438c848d07d519c64d086bd0ce115a64d086bd0b7e12d20fec7b303fa1ec221ac9990ac615a439a84348d9f1c8438c81d3024a26720bdc57502f616d2366c99b094e01ea1fbc03d005d01ee4cd850307ed01b603d806c8b1f163c2c689b68d97269412e86a7861a0b9234bc3c90eee090a046c3c9011905a667a8d0d1a3e05a2330c3c904861d643dc405980b21ee208cc119027e1152086c11d021a11522ecc4f707ed17465dc81991775152e60586cb1819151e5d285dc85c7268435f84ed05c512c64d087150d761722254cd07088f346c69842e3934216cc51785b485170f2425e844684ff0a2c13f82e2893f01cc32f449580861234053414383be050c4d04461869e010c151445d977219cc5dd443f9b4623746d243f99772064c5dd42db9a4e0b6c694434b933a16f4339857c866f0d641b742af97c62faa112c7ed0e89081e60586cf181907d6693845d1a5105c635a81710d5d071e221813308c1070e11c8376837f0f9c4cf41b784be096c11b41a38fba29043ef41a1894e1f720cdc1df024a074a079c9a10d7a03ca0a0cc71081a31ca082cd4f060a354203bc75d1199016e0f181dd1369001e4d5819b13562694003830d0e95001e4d58007086226a2003c99f135626842e0846d0282001c05b877d01660f240d68003134a016c3be89a505ee0c144d18713134d016e2d483fd063e0c444cd84a70fba1f84494892d135208fc1f3837b06ee045408786b70d5e1aec36080870a0613f415c83d300ee268c12084c105b6041402d85a48337171421889a882d318cc32886351a8e18dc1c1877482cb1aec3c24141800e02dc4d5877d01660f240d689a1000602fc4d282af097e050417b830513461c4c4d341418b520c7c188899b133e129c3ee87e1125a26a4429823f07ce0ddc08a810f028202dc05983c9133e266c25382af0fc226a411f87dd07ce0ddc3a2899d03be04940e9815d02ca28f44d38745134224643da80430efe08b40ac86a70a2a16ca0b2c713134d05064d183d3134e0ae448c80870d721dfc36081a3129a255c2548336820f08944d4400793562694003830d07de1d242e284311351001e4d580070efa171421889a8800f26ac00385c5086226a2046c2430a1e1d5c02cca1d0f6d001e4cf89ab000e10c44d44007800e0c7c04689ab0b8211b4003831f0e6616a402c408d93561ccc2d483050b8211b44d089a7040e155c086873c80b3268c4d089a7040e0594083855680431d741614007800e26ac4d081b5036637744d28d3d19da0abc6f785c1097e023439982f7083210544d38311060e0c3c1fe891913362c7432a8db3093e33fc0108058811b26ac15784bf000e269404689a313560abc25f800702d226841828141060a26ac0cd84f709fa06844d182af097e05920d0c73d134d066e4d582af097e081a0a0c99b07f21da4043899d123e1ee43d987570ea2121c0a089a1036e173421f41418486144435f8555145e16ca046c5a90622266c0a084f709fa02344d182af097e0592046c24303e901664d4808d0d7e1b0439e82430eb21ed4021854b00b201d43478691014e06fc10481df038e070c0ee87e30fc223ac4da83e700aa15f40cd83d080b312544d389190eb21ed42a58043000a353c16589a1186a029c05480730ba2269c48c87590f6a152c5848043069e31cc00289a90ede364c6bf89a1035a14dc5fb8be10a2e32b46608af51ae62f446108b570aea06fc104857305c61f8c474821311b617d449686cd174a06846d182cd175a043c599800b179209042ef860517b6008c5e28bef17722f6402c408d835a26844d3891909620d2c4d389191342045436687dd0fc60154256808d024a04f44ce815f0b8616cc0df84df04850d2e35c84f70e7a090c00287590f6a010c2a580a700ea01cc330405988920d2a010c9a104ae1af42df84b1096a16cc2a380750156029c010801707a6) (ReplayFast.packedGroup 6 0x1aaa471c1ab10d91b5e671818119aa335c3fb8cb50fea1b5c470c4f1182a30a2267c4cf04852376254888290370f4c11982bb00fa09023b5c54d103513c645b84f089b722dc26d4355916e0d5230ac8b70c290ca645b832886bb22dc1ae4349916e0d221b8c8b706e11aae3b5824085730aec15c831f047e1f8a354c6a90d5615c224fc1f3039d00be026802e84530a8414e8229093d234e20a84190321113e20c844e9197266401f835e8c4f32d466781810c3a33dc3138d0b0c56347c2fa8d350c76227c1d386349193148438587028f7b341c69086330bea18ec2f7827b0f7a104c2f884d91b56366c42d889f118f34d4328852f1a250abe60c85190a6e0aba462c8a50a2520864d084bd0b91207e1e4850f09161d0a099c1331042207c10548c390ae1f341204679977219e45dd47f799aa1fdc66b48c19afe3612428c7cd10a121de07d88770af916c62d88a1d0af922fe002824290a3215c42848bd9352044c42c48bb827a0fca45cc1df133a25043d048b7986e07ac61a42cd859a2e945d641bf837e26a234fc5250d3d22d62c88597048522ce4cc852113351dd62818774873b26641ce82369163267438481a68b5b269c2d68a3f0b29138e2938529047506460c8818d1369137627184dc915326dc360893b0b6921ae3c683fc90672e442f0899d17862f141fc8ba30bb920be4d28315036e108240dc17b04851c8639685210ae119de0ff81f30d6918e66988d330a5e344c32142f985f226d2305c7530db901ee4cd889700f511be48d846e8c0f182c3038c0b181a300c4fa8bf6823b154c08e85508c6f2c7457a827e883b19dc4d04385870a107228fc3850c6d13c628f84f0868f0d1c5e342cd859a2f2220ec82f0c710db64178d8a86cf10746968d4482830d9c0a0836d197d1c761b38cba8b5f0d9c65c441d883a20ca1c1cd49070507ae2d789a10e4207ac4cc45af933a1c744d040a3814616ba3b2c887115104de09b881a83cb077c0f281430af51d163a289a08d9f1c2c36747258f1e1d922c3c5210e4a161c1c946578d0a139432b44b3935210cc259442388da108a3c2c04d0f0916966d18da5092e21aa27ac5a51345137e34284f509be195a239c473081517862e385e0915f07fc39681d28c9b19344cc48ad923e07f2455c75d12321ec2454c4ef1141229e24487b691431d744a08830913f351c1c1489d934200844a086768aef24fc2bb486d934221b42ba47a193421c742e1886d0f4121c64ce89a710e2069c2ff8470913721c44d3447f88fe0b1a44cc75d0db917d62fa86368f0b049c3c2430b86160d6c22483f91745224e6d48d930c91222e69888839066350c20e487f87ce0dea43ec8d31b490396072858b1335033e4cd8053019d21de0ce8242802b00540098b33166203bc07289991022266a405cd7f1b0a367432085ef04f61ef420985f1101613622d7c4710eaa16ba323ccd51406335a1bac64706e904be4ce8159139a055a096c12d025e08da2d3c5a7133121c62e1891b08bd21b651d8478906f2fdc29b8bff182920264ce848d10111dce4cc8b09106d133626c83a7905e1dca1bfc4cd133d018e1bb806306fd0d5e4d087190a61037e06e80df06ae0e9a28ccc1b0a322fdc5ff454b805e08da103c54b040e090a435c39713691b5e60586d71819219e4ce81df02a5218e04083fe90bf34d46d58d471b360e0c42dc82f1b1121664d483dd06ed215e1cc89a890ab1c242ba4853810e137214dc9a30542274414d42d98e1613bc2a8407580ea0b62428c3e700060902427c00305aa0902423c0fd0ea1044608883769083267c0c189cf0309145608f83e687eb24643a8431b84020c82013c32b004e032a0d5c515134d034640e807505390186068831b00c20902074c0e903560fd241fc51719bd082e3dc80fd041520f63ae89190f721c4c105c20b048503464cd80d900fa0342014c0a7005202a2234c58308d101160a8804502a520ee4cd8393144e124a41cc0dd01be26d20d3c99d0b86246c2bd40838106069a41bc27f06a61e6458e476f8a5217ec2568698869b269c3a9834c8edb267c087818b03051dae12b8242806f26a41bb8381006e1daa230c75f04850d3e441888b136d05a61a78d9d0c82202c3b64105869e04143b78ce519ee337c0b442cf88c22e944cf899d17220fe41678bad178518d61a7876c8beb041431a43758ede04141ba44c9869e132220ec1050839171e23085f489b7050426d44f1828213c2151c4610546171c615436782820d9a30cc1410c310d1e2308346906b118416742858546118414242cd88c20b321aec46102820a8c1ae4349854611840a083488bcf118415185e6898b118415184c48bb70a8c0a084610bb50dc6151846102820dc467845df854611842ef45d788c20a8c2eb435b88c20a8c1ad430b88c20a8c185435388c20a8c1a9427f88c20a8c13f436388c20a8c1b18c008c0b002c30246038016180a269c46102820a8c26945ef869e17ba215c34f085517ce1a785f28a0b0d3c28244d9869e136231cc76f0c7118de3b78636870704141c14385820a35341c248338ede35e2417c76f1af520b62918525047520ae4458576905308e415a4827826a04e411b46db9222245c4db46d78db61b5c1214825934219ec411c6bf058108fe11f89a88b4f02b44e480aa8b4b169c51e85a49037)))) (q (q (ReplayFast.packedGroup 6 0x23c4d389eb12960afc20c8974843310c42e24097934210c44ce81bf06820dcc1b2833d134e24643ae8941094a27ac4a587650d0a117c48a85cf041e08642dd85bf1336025c340847d048a184430984250972135426b833511be089c118894d0d6621ea04bc431057e0c1c04b81d1008e07844cf83d7136a105420549ef87ca267a4f5c94b140a1d924e0c087057126565998b31138203ba4bac30713690fde21885c5036606d440983f712e90a0e689856f050634d466f889f12ae216c683899512b106de0db86a6856b08fc4ae4061856a018411f825707921f7a429c21d0dfa214a06dc1f903b1019e06d818f00cd195e27e865693d30c343a4841a915322a44d049e3940a0afa4f0c0051169277e0ac81ab08bd27765838999172226744cd8b1d10220c2a065c0850402032a012c025014d276e18885a893b30db46cd49018a422404286433380aa0cca4ebc1db03b1128e25189a4929f335466b87f7129d0f061e0855093ab267c5d283f90989274e31b83530ed22c1a4e8cb91133a26fe4cf8ba507f226fa41fc83f12ad273e66489c28f5f0d043d749cd88e226ea4d6ccc10a2e26b24e5c281057d07de10681f68f5f1ebc4d349c9934a0bec1734735985a0d52222c73508d21112414c431105208da4e3cbc312a5240e4838a4b120500c64098030938b35fc6898d1f0c6617d44d38d070ca2346c44f8d7f0f7a216c6d18da5087e202c1cd856f1115270e66f895690cf010443349c184ae22d24dfc5dd08911a9e35389a4937b010c02087b092c3221c4b049bb921228e448649b9862214324d9cd350bea227c4c949979a260a0c2b78ce30c5625442fa8d0b0c76347c4cb46ab88922fb22acc4490bc913266938d2905b61aaa251c3110a19104e27b84a2866f0cdc264855908251aae43c86aa936317942f549af8eba1a124d6ccc9020924c65f68930932f217c31a44c7800a131a3f2c85b1bba1f92498cbf7106e2ffc49849959b0a346c44548c1985213c22f3cb071332266c58e88110bcd1f966cd8dab09b21f922ebc9990e16230226dc5d709b5020604080ca932718ec42d87718ee218d24b0c3c912c1262624487b2926712944d342e785ce2692493cda31266369231cc5a3023d11de6848d1b0c72249c69842c789c608ec25682c682af16d42d981eb02ad0cae3ae8919131107c60f8832a879b11dc1e64323864612624c8c2fb123225042ab853909ca1e3c099498f847613fe27f8656931b269c4c5c75d1232250422f49898b7e23324c3c5ed0bf1261617d865c930719f433f823a9303218427a44d1934225042684047839e011c0e8497f9336225c281857092fb23544db469b85f61a6a255c23b048a12aa345c75d08f5137634584dc92f726844a089798b8621b21e0c0f9078125de27782b792820ada230c3b508c125d64d58431006225ce23e85c489bb140426e4971863e0c4439a46538eaa194a4b7c5050fc9252e277894a92db221c3ae87b092d70b6c12082d59a4e0b54694496592321e244874963910e213e1e480208e6b1cd4235456f9a4e34a416d884f03e907de0fb895c8947030c06084690ade287c39a447f89460b4423f823a92c31d0c244850e92bf092c12148b7916e17e20abc1ab02ad25763ef8a1f0fc5256e4a0874483af076c0f681d6881319fc204494f8fea090a49ac1db03da074a493c2cb19f91fce35f86bd02ca1fcc12145f18be2104a488c9351349230627786d5129e05421a4c91115ea2c1c4cc899b163a20441a4462799d6249c31347bd924e1ef20b4c92706da05a4460430b92222bd4185480b924e202a4acc92702d104166758927020920064888af5100118d649386348bf333ac2fc42a395ea2444151462999d618a220fcceb083d0a1657a8284916f2bd448883488bcf2bd448885e6898b2bd448884c48bb733ac4888af5116e176a2efcaf50bbd175e57a89110bad0d6e57a891106b509fe57a827e88932444224436392222bd41b1460592221812005c91100162f745fa44d399d6244457a88b709a509ee493827a8827249c209495799d633d24aac91117b5254e4888bd892a333ac67b494f910e12442a8494b910e1bba4a2c99b0e5a11a44a1c4450ae124fe44b84a70ef5123e44b84ad0fb10f3624783cd07d924ee4d585c113e6101a49bc52108d2156a3b0c6bd0ec100f601e802e926b0c4420d43719336148444b870f08d50d764888ceb15ea0d742fc864706e11f9649385f30fc924ce461824b07cd24c660b8be30bc915262a487b0917b246c2fe8904894324840a9443b887622f2240c4a1090124be2f2892b8bd213c2335c9211209008e396867b0cd5007600e80230881191e3238cc0924f26a46f7843d1be1180e4888bdb0c0514666028518923b26843f387ed079213a4489c91307670f0450d83b2843f067c10f4917810e01f42b742e185c2040452287b687e31a442b3855101f20fc248ac12b133d244e2ba83f10b6924465e7868117a1242e4d282fb07f92406188899a91df216c6cd45eb8bd6136a475c64306e91dce10881a286a72bd41a9877291cf16bc66648e59346221c277847a90e7269417b85a88f1f1e3c3c8823a8d0b269c48c8578850f0a1c15f45a38d061a1411d435386a609fc4088b1e822326a4331823d0221040e331810285f318342d142ef85de0be2355c2d510e6) (q (ReplayFast.packedGroup 6 0x4940cd8163115e056c0034765933a118448c81bf1352141c48a878912120d043c54461934a1d740308999110e118434081b5036626843c483b309de20cc179881307f911864ce8061134a266445089a10eca21744d084ef128223240f5886d0b7e1182464c5cb133d228644388a10d0206d40d989a112820ecc3b28745076a1e2443d871291431cac0fc899e90f7204c19748539422101a419c9a1128220c4338886110791a0e4d086830e1625da301c8a30c05036e0ef812501b520a613f85dc901f33343ffcce30d091b364d084ef1282267c4cd872b0b9607fc0f5807b10da12b42dd87fe88c313bc4cd850308d211844cd88970d9a07fc395480b80fe0ffa3ffc23b0422180a3d5c125101d16de03081bf0b6e26943d587890572268427f84e51336157424847df80820bec05347ab933a06fc2db87ab0f121ebc3c481df03a607fc2838681000d1eae48a878912051a2623e81d88b9b266c45a8761094e11522dbc9a900c206fc4cc88870eba24644d0894109de1d9443085b70f121ebc2e68681083a19c40d187bb01d60ed22e6c4310b8916de1f2899e856f268434182b685f3229434485b70b9a0be23d2c67b11911e2e21885c48ee326845f0853713611dbe6bf86488e8332b43494557815e02a41af80750aad1c866908d348ddf068c07587428d6708fc1bd469389e6145c4e140099292002226ec52309b904b609681d288ff368c4288da488370db44054303934a0c3420d42298a4a026c23f411193460c0c114400f801e0034088461593d22692209c4131335040e0d9800f0205050630a814086530ca40a046198c2a18621b0c3290c3109ee13d836086b309ec1ac462992a218a2346c9511a191a164a88d0a868f0d1c4aa42cd859a25521aacc2f06a919a65e28952887b10f44d442178b3616442cb8599042e1a1a329c913133118de48e8998888b11144cd43f18d1a0fc2313c9b9134906de0db89a48c271a0433445398a722692197c32f13490f6e1ed89a48c23276c4d240818102266a301c8050ca510ee21d89a88bd31c844cd40a3813e028a132c78d04c9102627084088767252c4d142e18766266207cc0f905c1173e3c5876e826f04dc4cf45878b0e266a23bc4770951157617b855683e3266c41c81f1136903be5998b3113c203ba29cc2f70e8d14063ff8274807b095401e42b7856e2682278c1af0362204a26ac5010e81133e4cd872d06e1049e0938123046d00f6093803c897319ec381449193b62692240cc1512550a8e15184f085b30b644cc4447934e24643ae845e886b347c4d9442b8c761dc2185c4490bc50b3e07082aa80c301844d54097888e0e0a030c097134219ec03042b98922240a15ac2cf12a5018603089a682af20cc4a9413399c2255a030c9191352025c21589a5086a10c44d081bf00c226a404b842b134a1d7448c89a1128210d4218899d037e195c24885c50f1226ec48188a5114611c44b3896909c612040ab84ed056a15a40ef877d026614e416380430459055e0df89191342195c248878913762294451890312d2259c2388431086a17144a0867109aa12e416088250d7627a42678889063212b426b406193360c443c489bb0b8217140308085035e06c415e8829051e091423884e502ad01866bf81bf123226844cd83110f1226ec4528d93172220d4166860312aa2f845f78607163e09fc419895317d6146430a87991bba1d744a08d13133a36cc5fb88370a6e0ae46178b0906aa0c2c0a085e50bd213c438e806109da1394248890312ce25a41928d3d10e616a4286871319fa264465688030b7e15a431385730e0a234423a40619342266c0df8431086a171448c83110f1226ec451875d1282154426a82c10d76018448c896712d20c9428684ce80c3240c16881bf13421e2441284311206267c1f286fd0396214c3a08055010e01822a8c9a10b7e15cc0cf85b28a6b045c35283c8856b24640df87050d2615cc1f3853503ee090c4cf88d706f60fb415a453587ca267a26bc3c90fb913564d084d5037e195c24887890dca240a26ac99b06220c9417486ee84ef09dc35344cf8eba22843dc820b0fd6157225cc3db058e12b43d587a50fbe1f7445086ef047e0c7c4f1449192321834307878f13990ae63ae89191342250421884ef0e16221c4f587450a9a1e543c483c9057226ec3dd8087090a14d43a08470886b06fc1a089a712321e244dd442b9352025c4d289a71332221c4d0870b09de06fc4a089eb123226ac21887950f1226ec45288a3105a154424285a308e205ec48e89c10e810f6e12686a6812f025c4d543738a6e30521aec469099d0cde4cf8ba507f20d72113c63706a61eb45834097933a025c0d6872b03e6267a10ccd8509b2365c2158da704f60cda04bc9a9134226743c480971332077c4cf81250b96066c34081b503fe058c003815b933a0d0433189a7007224643ae894113bd055e2ab85a8812f055c4d489a5012e266c18889a10862103c4d3894b052616a20abc9a9134a27bc04b89a109de102410c8681036606d44cf8227047e08e411b8245134206fc3c4895d097a1f9c3f6899d024a221c2778431081e11b43b585b303d61b3c0d588af02ee058c1fb815702b2248401c8491002e0f6c2e9823b07be10d40ad4227933a26844d48431134a025c4cf812507c60f5c1bd8935081e) (ReplayFast.packedGroup 6 0x6fc1f883250aaa15a418f84d68bf30fc42da45d7821206fc4cd837b047e25743f687e707e21daa23bcccd08ed154e05b85bf06dd08a648c8789137505ee16889a10cf61c2c27789410b6a1aec2aa817b0d0608441148903048625a44b3875b0ec61fcc3f185ab111e233c4544227837e035c09989a7044e26644d084ef0e16250443681ab0cf615544d289ab133e267448c8887113a1e244dd89a912020d043c581250392175a247c999091216142a944779a26273216cc9990a4a0b621fbc2d1114a11c4069c99b0e5a034a113c789037e035c4d58133044e26744cf89a7135210c43ae891913760d042e285c10d0211b43be83f703be24641f8899d0ad215541e481250042054440a88e287ef010c4de8743102a1fb43f3876b07e31b9436f81988693212442586b485e3010417d80a885df34f45fb8be10bca24ac65a8cc913861a3431685f50c7618d46d58d9b10b6227c69a8d211a0e1ccc67e42279356058c4d3418185e20c1c2d44133933e0f744d44121934219ec4cc86830e1613bc443882d0b6a0fc443640d79342267c4d483dd07ca035c4ce81251a7a0bbc0908789134e12944528133100e0e8c4d889990f5a141c0cd899b0d0207fc281848f095a21140d18171051504ce4d08ddd07ca2fdc5f0899d07f22e4411385e1138e2fac5ff8c210a6e20d41668bef1806306439a883711821c746608ccd195a1b5c28b8cb51992270c346800b0c12050430e862907ba36cc6898d1f0c66194444f838502d2220c23b89b30ee22742090c2ef184226845c88be1133a267c1fc82270bc2271c5f58837118226a41f283dd1b6604944d589c1134e04846bf8c21134214dc5fb8b91106a0b345f08bef1806306439a871d001618240a08cc1199a187425189dd0ee22e9465b8181199218a40994121933a267c06b89a917ee2f841fc8b91044e17844e38beb1842268441b88c10a6e20d41668bef1806306439a871d001618240a083e51982333430e89ab024a27044d3899907ba128c4ee89351afe1dc465b8181199218a4499812085df26ac0b189a685072924472417784c624720aacce30c51035e4cf89a907ba36cc1f28cc1133a0fe45c889d30bc2271c5fb8835059a2fc460182af0016181c6108735028234f44d08be117d62ffc41b88c10e3a333430e89e3134e35fc4a080d71342269c6bf89ab13c630844ce899f07f22e444e985e1138e2fdc41a82cd17e2300c157873517c22fac41b88c10e3a002c303814113520f946608ccd0c3a0f746d98125138205545d289d10ee232dc0c08cc90c5204ca0aac99d1356267c09289c1133235fc4d38c2107f22e444e985e1138e2fdc41a82cd17e2300c157873513422f845f5883711821c740058607028226a41f28cc1199a18741ee8db31a7a128c4ee8771196e060466486291bba24d409083651b26368c4ed40d7995a1d7448c87890a2e32d436b8cc90c5237744e1868d02ee14bc403862d0bea27443b889b31a12348469a889f10b625646c288831a62191467e88170f62035c1d1847102aa111a0bbcc21133a0fe45c889d30bc2271c5fb8835059a2fc460182af0e6a26845f08beb106e230438e800b0c0e05041f28cc1199a18745ff8cad0dae18a465a83dd1b6634f468986930ee227420b3c23f0fb104ce6ee88070a5e26644d289a10a6e2f846608d3d18422e444ce884909460d244cd81330bf21a34684862d1a4217d469a889f10b625646c288831a62191467e8789065e123c12a824f08e211f43664121934a37742188d13134213bc4a083dd1b660f8c1eb89e51a7a04943c583f70b821a040d981b502ee059c3a288130d9e0cbc17382c110da33f417786c303561a1404781211a3e18cc14149e9860e16a24f1c9ab02c6269a2f3c5e713c317ac29b89a08d2732b434989b30d1a11dc68f88830c6619446c285f5113e216c4ac49db8302333c30e86291a2626b22fcc5170bf127366568517196a338c31489ac90cf219c4ce47bb8eba1eea4e0c77d0a0d26ce6608517130d1fce4d0894109de1c2c3b582c10fe31fc43f9469b84a61a6a4d8c75d110e246448487b1090a11c2192c78912061b9419285690aaa213a499c341126526464d282f1061216a24c0c4ed08f525de4d286551221255e443848507f525560fa8d3092a72fac41b45ed8f1225821a4c5ed0692128c656477197ee1dc216bc4f70d7109ee13d82d692a318543c5494d88fa036a35ac67b0a061cb44ae84bd0d692476130891c90bf18ec68386351a42217a141c5f5050510d6315843482f705ec4d0416382c6267c1ee89a8929716fc2b9491d88fa141a489c4fd0ad9082e4a0820a8abb0d540a0444393361574248420b89da26020e3c1c70416110a46fcd310705232638e8ccc914334cc1c1406b836201aa0bdc4ef0e1605ea419ccb7199235fc082483194521ae2275c4eb10c220c23b9c67b0ec217223b2c4ef0e1621b22dbc5e306e50dbe33d87610d410d661ac836e89ab20dc4604461966622d459841638b6e058c51c8919037e01844ce86e50df21c0437889a1128213543c489bb1146229423882d90aaa15a423080d307921dcc4cf80c901b61df43a1446185b2269429c89910e8d034e4cd8503112e034c16342d99332221c24282d882c726a44ce846103be1d9434081b51342058c4ce8769133d058e4cd8789133e))) (q (ReplayFast.packedGroup 6 0x6d412887f48217094c1394063884e018a074c7f7133614a43f989990f4a268c4d589a90672269c37b86e3134225042b485550b26269c4a089a5021606cc0da877d0caa0ff448c875d08e20bfc22f85bb01d2211a3fcc9a504a6242a3fbc7f313321e944d189ab13520ce44d386f70dc6036c4d081b3036a250412885690aaa1d743fac9a50caa24641fe878907920bfc3dc47f3935626a4290899b134a1d963b289108fbf11b42e047b7935611f435b47af800a197a361c76513550d1e36187ae84a30eec12883468f5f01d416047a5935226943d289990a42266c488876513551eb651f87b68f4b26ac4d289a90eca1dda3c9c9a508420b9c18882f711651e2e4d084e910491dce4d2825d06051d9619c826104c611f42c941a18fda06822dcc5b9134907964d385c312360822055c999015602b402181e48c6b341c69086330bea18ec3d6863480f7073c0ff807a8e0f220c34cc2cb1a6117ee2fd86988c071e4c30146b79356214c20546af822a044c35745f7933a17dc2bd43f780aa1db21b9c7af0f710d1e094871483a307ac38581d086630d1c5dc82cd106a2e445c789ed177506264cc8043066103f607e8188838f0bec0e3435b91460fda151c35b0545016602c870684230b44108435b86b60dca2fcc0b70bf1154e06285528d3f1dcc4d0455193722692195c551134d03564a0832a814b029406a44b981361a7a0cfc4b9135105d60ba819e85e30bc44cc416382c6266a0c0c1811349173619c89328b6b1f7c4cc45938f1626aa105c20b134513fe39687a480db06d403642d990621ada12fc2d91335014612f805089bb201c26e4103900e13fa006c00d02050c6617f831885a70b4c693414392ea272a08cc9990356170c0a1899d0052164a069c0d30475017608b81190dc21bd42da4033933e04943fe401b80ba006c019414f829e267225fc43d097d16f607d821e8b7319543bb454d85a208ec3c784e30d3103564ce8509123e0352169cd2905b60b4a224cb0913322c744cd844910022ee45dd845d0eca03ba265c54d134105264cf81f90995051e35e85cc81ab16e440440bd93360c5402980268177267c09482370b7a01340a38440817305240a280a6816b036405c80bd017602d406a464d81b219323dfc3c90f12262439e47af94361ed22a6c4e90a991a7e3c882d10d3d0616206829e803f061400f832082ff279c0bf456d85920a72070c56d01c216023d6cdab1b36216c44f83d1859634d21c8c391134105f6236893a81ab05f41e880d504811dc64328869136d1ac621e85c48ccb34cc441460180ea18042ba4459933e197c120810f10810f8e089820103810446332811087a7060c08a84510e5a1ac210fc11f043e090a193c3e30ff20c9a009c72b036a004a15dc1df08b1089e2e3899f174a2eb4113412d97d63014157401383be04b2008c013002201f41e982ba8edf268438c89788ecb06544cf4717863e16a2108c211058d186e4d789a6887706ac0f580430c3605421b9c3530b8e2eb44e38bed06c60dcc4d0433b935208e419d843a8a9336ac26c85488daf1234492862e8d9b018c32f46b592362412349c9a71342087c4a544eb910e13aa344c99b0e9617a20e3c88905ee071a0c4c45f0af20624287447799821c7423b46218fda229a2fcc0bf091224da2ebcd13135917461878307032116f611b8655005d16de4cd8b1f0f32177a2a7ccad136515262f985f106b1151e1a0844689af0ce43d742ff85fe1efa268c9a109ca25ea25cc33910b1124e0118125133901a65dc8bbb133e17440344423934a0bdc1fe40a38f1e028c11d43fb9b26361c6cb8dad0be60d642f885050ede36a21f8c6a704ba26921f1c1650ff60c9a1efc999110e12342a7434b86960f421e7c1f90d110f2e39684b8878f08141c6419f833e20c438b439189ca13421c3c87706a313b41b74349910e2262192c5bd0ee50bf627784d085df21dc2ca42d9892628b422a4277910e12341fd427382760eb2034c1950481017e034805e84cf0e5c1c889b480bf017c1bc42658746263a113c17b0f82271a103c87d1b4505ee2f085470cd1058e3968350801f26a4218800e82672f845f585b71341035e3b289a081333304312862119aa335c3fb8ccd0fea16bc1038093982a0d52044c8870a9100c6018823680c31e244cf806107ca26a2030c1bf0266089c06b8061133e024c4d38d7f037e24844dd880708e220141fb8a491b6605ec4d28999011207c404c82fd092102665848353195a26644d483e31b26377429781bf1982268429b8bf7172220d41668be117de300c60c800b0c1226741fc85e1138e2fac41b83550282145c31285af199a338c31489a51322058c18889d10132169417741f184da09cc1fe4163934a2124421834907be266c02a8311132207c2090c5af101d024e4d58163134d018613b8789044e06fc06b89ab0266018449089bb068226a421885c10126171434089a10112267c4d289a7024209b413983fc82430f1c1e783cb04ce0e1c192831104ca11b40de81090ce204844d2846d1342184417f8021097a17e2090c9990242030c2f6426588e2091416c887305ca108c132808f020d0c960df89bb068226840de89a50b8211b42e2868113360c941a085c10b8a1a041f8810908da0d04412889d102e108c04785d6864b0b4423882d9095a) (q (ReplayFast.packedGroup 6 0xbf44d04205863a0812157c68b134508ae3268998844f250c4cd422389f6146a0bdc59f045505661118998814b0c040ac409f813e12e2050c0a1014900ee251817b133a26ac48f8b8f106a0b3401d86e5163a09fc11388cb17e21df415783a5086e0d0423989a7108e07942e186ff0df216f2157c8cf0d2615720bdc99f135623943518b1d04fe171c16688c1044e2fc45f0812d17d605042ae83550cb220da099c5c3131500ee4cf813300762c241a985c7059a26ac3518bf71182089c15786930ab904ce01d8b0906a62e3c5d285c7059a05ec465899d0946112446881330ab900ee251803a91cb1df406d403b93562c7413f899b133e244c3be80230b8e0b3411388cb133a274401d86a311c9244e29084a313352396498855c88932c241a9844881970c44065461d8c0e1872194c7350651187630e832880772e4441a82cd133a267c15a80db11a22c7413f89be805f00ec09c8255005d235e13f85c691a32fc45f68518919f2fdc29b88669197002c5f88606855f2fc460182ae8f33266c58f8799050923065fb800b0c12181c29b8be317dd0e7612a839c914f077c2da45b18f26266a262c4c513c110be599859b16610e7617b824f00820e721c6c5b113390816102842f07190bd64d282f50b5121a61e487ad0a81215e4d2831105d11e4e4448490811b117433c808c887310e41c6468b92821a2a3c2cd1309510fee1b68d931b360fea311c62313551d5e4b989aa8d3333fc4d186450d311c0e33d87050e05146e27686bf10c2146a3a7c9a109da25ea08ec999091a0472377cda31b4a236c42b8793133a17de1fc899e8a031fb437744eb874613aa1d6c96912ce0f321c8c6c313510d3e38584ef126d0c6e45189a108e2168c1c842df933e014c1f2831a85bb249434b42358ea608ea118c2df05ba0642117c2530759088e3a782228137267404f809b124a121c2fb422b846208bc1158235069e1402330c1bf07ba240a32ec88710d105fe0bf832084df09bc1fe462386721fda2a4c85b0a9118760968734889b24643a9844c8bf3268449e85688bbb269417f874683df07bc4eb44059332269c443875d0d2a123c3988242878b26ac19e840482b307841e2844e82af187431186471999016602c8b1d04fe055c0ac89d08b032f84096405980b226a206bc3530bb9016602c899d024a267a02cc0591341022628188970b01016645383531612267402c81eb0e16116c4cf4059933e229c4d2865d0f1226744e98353160e2c2413f8b1f01121a040e484310cc2124443982ff134613bc2fc85c10f0a11b43f3875701ae06ac02c465d933a0d4c58382fb007a11f4127865c91671c2c27789410aa5229e0ab815913a11e162e0846d0ed5027604e82aa8d6712fc2b444118d7a12f42084661862226922a0c3c9082326243304089914e267c15a81590112274218dc99f02260c6a128c9190a421a0439685810b0a14fc29d85410a8607f412882c08113267413f8b1d06a62c1c3c2878d1612269418889a701121ccc20846218c421fb424486b2915b1d4c2bc48a788fa0cf44d446f798421bdc46040899342269c340877d0e66229c4d184e90d7e246404482c0914f26844d38341134a1df439985a905fe268c48c894101f90b964d2865505c922765d689c69133266c2718913047522464d2881305f60ff21aac6f706a915e62bc89a682b326845f08133035a0562140c9a305020a6a43ec06f07fd1eae0d687aa81e3079c07888ca90d31234456400f93520f94007486798063062432c9ab0862103a42cc8d111ae26da429ccc10a2e273a391c9ab035a1fda22cc14908b11c0e39187028f2719e43c944498bba11222adc4ef0ab521062348840908f269c48c85950b862682422c99b0e5a0e4a20bc4171355210e4d584310b890e961d289aa90831c2c3f94839841a0dca418c23b0ea60dca407c75906e515ee2bd899c8f171c2c3c547fd8e5a140c0b847fb8cf61d123fcc99d091a15fa3fbc9ab08661712339c1930ce62672335c75904850e861a083a10cd516764cd8589112215c22bcc579146216723fac5c30c5d1fce27482e08fb324942e18808898f027c22080550971005600a845d098e01a22bdc48d0af515b624288aa883724942b9439193421c241c84395913e220c1c7c3850835037e06f838f072a20e21fac3f5134d01ce4d180730ad91ace51f87b28c7b1acc3f041118222054a0e1c1c3135115266cd863d0a911b8e253832d04bd08563ec82150fc116462c885970d2d14ae371852a8f4b266c44b8162882f10c420b43df93321b5438c84ef14560f7a3c9c45d12be01a224fc5fd051a127c4cf46f7835a1a4e4d08be112a50b4e4ce812510cd0256229800305a5013e0278091012a26d22abc43d0b8909463b089a082bb26a43c986c3134905665fb8537125d04c64d082c1079a24f4491882a82331cec3bd40e988e2259203cc929125a0592031c9ab134a26a407487a51346269c37b86e304a21e944d189a70eba24644d0894100c616ec452845e80c71bdc3d289a30dc6269c4d089410aaa04c44d4852113321fe448c875d0d26077c19c80e907ba138c00087890792071c3da85a907fa010c1318557045a11f403c857512f607640d5811903da07ec0a8815908ca05740314251933626844a085690aaa268c4d0833907661d744cc80db0366) (ReplayFast.packedGroup 6 0x38a0f4c9a319fe0bdc0f4899905ee18420f4c26b195a2c2413f89190f1226ec5d28bad07f2271c5f08beb0a3604b420c85371b66266c584827f09f62e945d683f9138e146c303861913320bdc1658d131a7a14e42d48cc1060e0c3c28b84a70c4a364c20f862b0bea03c4215885b0d46227c5fb8d3517fe347c04980ec83cf267438485c3023e09ba041c1130b260cfc1a086b7078a10c44008083046e09140f382f702fe049c101845113d2234a0f3c99d0e12170c137834d0c7100e611b803909cd03c6078899881c7163c2b8405787f214dc48c859306821e2420b89bb174a36cc4cc833f0d6e37746bf82a701c624642c983410f12105c4dd8db30d6e377421888010eba1b446c980570ad61e4c2a8832280af0d0430d85470b76079c0df878913320bdc20c8415052e169c3e387d108461844174899b060e0c3c27181910cda205c01085b503e209a402b82671369079e67e8ba50da2084c0d589190eba038c33d85371afe1e244cd8b1d09c6149c2af8b3306662c2413f8bad07f2271c28d8b9101ae1aac28c84fb0c0e0d8c04981411a7a266419f81f10a1a0f6c4e4806b00820c1c1878cc117ee145c0a78be10c4a0a8c26d81e903ce107c4648cb70b4a175a199c7c70fa224b425386850f721d0c2618189102a1274296852b05810a9e4d18cff05ee10645f08857054e09ac65642a7961209fc27d8bad138e146c303812d0c322fac1658d131332266c58e855f1a7a14e41748b3319820c1c18785df0a2e129c312830b1b26107c049862b01da17d468f8d35113e216c078842a84d7108c174889104d601bc43e82a7053d03c649380f10b490c8e21487b106660c8c0c442798e6217743ca84290f3e0fd2133c26704f10b860d689a7010224644d4811303e60b843c483a5082e0d044dd42f588661fdc331807f07c60d1c1ff42ef868e0702170c055037e05fa167c92713250ace44f885b02d210ac441843f12a9050e6d1849706d2050a137c9a7133a17f448d85c303ca0bba016c7450a810036016800c843b016423b420580b232d20ccc3430caa0882065c0cb1335063602a81150305052614681290af504de50d86968263030c2254123849a0c0a03ec7c70fae01f2013c6e7004d00f638583cd007a12d427485bf0791047644682f70239043e48c8471120903b63e387d7106d01f666b807c81d7090c002845881cb10b418b83c6819b32d42ad40158d5600541a9409d895a099201bc0f501d615fa018c60304c9009e39686eb00aa07fc01889a3134e02043c489190de226ac4d48431134a266c188819902fe081410e8911024a1b0c0a4810f05ea16a40138441096e206c176818d06820acc01b4081933a170c1ec407d9982273a01ec70b05820eb409840318e5a221c4d4870b00aa269c4a08919019a03b401888b309961cf2018c05503fe26944d489a712320334167899d110e03b44a0899b06220204277870b007a26ac04e866305c201f432980050cbe1104091881304de00c2066c9a503fe266c18880810a4a148c37686e908e212dc09b865507dd01f64cd807d01ca03322adc5af0bc50b3e246899b110e1b54167855a813b266c04e849090ef2f842ac4635934633fc31a485589d221da2bdc99d0b8615ea076c0ed01d6156a420c5c30dad20de66b8cc102411e1e4d58431067217022bbc70d0aed15263c38d8489e3364c2de84f11a3e0b2c3168d350bea227c2a4438f885a109c4da43839a6e34c41b38383071d1f3e30689048f93233c5f1812c8ab71c2c2ad478b8f16268220dc41b134d1ef623688648eeb04ec38a444b9082266208ec11d08950df60ff872d039d0de64d4837914220df2371c72d0ee919a645389988c8f11b435b422f877608ba2e3c1550baa171a2f1c7ff0bc617563238cc88af72674492857a8b2b1f3c3e487b8863b0c743348ba501ad162e0fc81ce89e333f44d18d930f7905fe0bf899e80d701ac4ce86a3133d08c611889a0895f32d42ac8480856f1b8415b84e2864315645d28828846314dc4704087933e0c8422882030462197a035c9a105f6094c2ea89a9086613c42e28341134e144c2d4831f12ce1e3424f84af123624a4496840b08da204c0f2846d134e170c2ca87090b1619ec25a8071043601ac1ff899b010e1b8a2c5c67b043d02c64cd80a7016214842c58226895f17144d38341095d175640984f1010617544d18075133e172c35181eb133a25ec4d3480188da102a3f8c9a10c06168c11d85bb0b911e1e44180951a611d964cd8b1d1022177a38ec9c70f8204322d8c2f705fe0faa120c5590f8211220cac65f048206541c64077924a01da08dc4ed09ee046c2d882ae8dff17044d0846d0b862152349c9a50eca26aa346c7f10ec11a2e4d084ef12821dba342c7870cd919365ff8092821b04343348ba510510a0e14189a28c53269c4ce88b11136187624384708bef0d4c35585f7171d0a0e3ae894105060eca2f2c6050c390ca627d851b0c0e233c19444118d7e1042142c8d70509178e67286848bc3339434645c799ca18a22decce30d19055e38e81568b5f1c74667459f8b5e055a2aecc0318350cc61988bee80170cc400542cd859a2fba28dc2cd17e113ee166800a897320042f14449900217921a9c80117d90c761a985e084ff0d4c2e3410d84fe178202ec10d00b90c064a889aa85fb))))) (q (q (q (ReplayFast.packedGroup 6 0x19c01280e71332266c4d287890f26244442b88ab004203243e3839102be201c0f4406780361df44cc4061883e033431685f510bd009600d81ad133200944d181af00ce129c4d4801b00aa37746bf8061007e36ca030cd1313460b2c67f8b0904fe13ec1fc8ba5175a271c28d8607195a233c30c83550b3e107c3158d3d0bea26644d282f70a2e364c4d487471982239c3ff8d1f0396049469a8441113e063c167403f934a1b0c3bb4025803606b400d80e700ce06bc3ae8941095a1a044cc872d004a061c01f8305134a26a436182e6807f1d744a08789123212b425388ab004206243e384bd0932109401f88f9088e1cc407e85bb066a08ba01fc9410f12246448780e9114a139427e86710371009600d89a9134a039c2188067035e2c2413f84fb07f22e945d689c70a36181c65688cf0c320d542cf872d1bba1d744a08919143e12b42538d131a7a364c34089991b6635fc0c38059196a16bc2e3807d19fa0bdc24880250682173425b8539125a259c0788476804b266417b89411b2626a434085c1052a0a3c030879508ee200c4938555045e063c01f81eb022a063401281b680fb35fc3ae89410a2e32b469e89a9030e016465a80cd1a3e18cc2fa80cb138601f466485cd060233020dcc3350d7106de0e18126835f006c3be8998830f0c6c44d40f192821cb46d18da5040e200c46c85550e7e08bc2c786e10d51032e6c98d07118e346c1594067934a344c69e8d9300362c2413f84fb133201544cd8b1f0f32032c24887890e3a2fdc42b891105fe0bec28d853710ce268c67e88ab00421c4c656860706aa010c3f787cb0a2e18642cf80671982107c264892711ce18ac3ff8d1f1a6a227c1c283911bba36cc215823681cf006c2fe82b5161209fc28d83f917222e9406b86ab0a320d5402c860d01ce03c401c8cff036e32b406684fb0c0e05040ab841f133232d43068ddd0e5a1e2401c8a1f094e04ac51c8d3d134a364c4d4868100aa35fc1258259037606e40d781871b66063c493863484b335fc6ee8789123234f412c873b10961c9426f82d084b3200c31a8db30d9623ec47987870ef611b412c41198ffa046212cc1750d0d092e28b89c304d233243658cc0836f006c3be8998835f028c19d866681e3344c073801b0bfa0164584827f056a146c1fc8b91174a035c355851909f6181c1aa814102ae04ac51c8d3d134a364c4d4899900aa14dc0788d1301ce129c00d85fd00b22c2413f82b50a360fe45c88ba501ae1aac28c84fb0c0e0d540a08157025634f46c989a90d0201540d7801b0efa26620d7ccad196a16bc2e38ddd049606ec0d881af037206dc0c38259031e36cc49389cd1afd092e3ae87891232250439689a90862129c0958a390bfa0a8c365833907ba23ec479861b0e6207dc121824b04d608ba151cddd0a2e1cb44d484311a26129c69e8db304d216f41338cfd1afe13c46d18803124e08bc0c7818d00c20d9414a85c081e3268c67f82f70596107c248862b163a145c078801b0efa2662078ccad196a033468f8d35113e0e1415186cb07ba33041fb86c71afe33245fb885b1386366c3c28641110636146cb8dad1bba0fec4b78be106ea369c321843f01e2153a151cd3d0f1236cc13487851bba0e52135c1150d9a0632134c517138601f466482b91982091c007c00f036d099e6ee8d9313522712073c5fd01ce26644d2899b0922215c17f82fb0f12268c45580210f3a1e8c19142379afe216a117c6bf05ad088644f8ddd1325087e1238593067e224210bc6e3133503b648d80ec81c70f7419c80e28037006c4d442038e1224942e181e68037006c4d240f181de136a076c7090bfa1fd204ec3410b89020e272808310ba0dba041c4e5100e13d202bc99d0e12170c08f826e8037015c48c84310f12164c20b8801068226ec00d875d088e16ec3e3803913361e4c31382c28073180c04e401b961209fc48c899900ae164c1a08789082e26ec5d28bad037e36cc19f84311002102c6ee867b0a6e13ec02a89a319fe0bdc20c808317c22fdc1668609119e00e44b489671a7a14e43bb85a90c220ac4183830f13362c7449484a7054a1cb438e8d930036204c5f58cad17fe186404c841f040633fc584827f059a233c5fb8ba5175a1c745f58bff012603b425389a3037e35fc4cc805507f21db4078821f16662cc40778563042e05c210fc6350bbe12bc03e42038406267201cc0551332015c48c859306821e2420b89bb037e268c218840b082a106419f83c5117a24143e7899d0072036c4cd42038e12170c0f2821f108d00e6095899905ee19ec281803910960f4c2e885a880731c9416884e3048e1b640ef803883d3268c27286570885079e2d68209043d038e094822e8147098c11040578b260d0421888010cf6079c2c98341082e266419f86b71bba35fc0f4805707f224642c983410f12105c4dd8db313321adc6ee84311002151c36881ab0b76364c051804103e2077c0a740a3961209fc5d28bad138e146c3688b9101ae1aac28c875d09f6181c48c8cad0c32028c3c987c70f71028e4cd872d01c612b43e387d10042205c32b80a281c733f44cd8cad0c36084c48c875d0e6214dc6bf84311a2634f413c8cc10a2e1f4c3e3892d094e189401081f5083e221431585f517c20c2c04980ed1a3e34d444f885b0856368c40188d90236) (q (ReplayFast.packedGroup 6 0x25ac69a803b072a34c468d8d070312136c583806d921601b4409403b8316364c23f89971afd00be4d589a517ee14dc5c8883509f618244ce89a90862364c33d8cc11bba36cc689899916120c7428d88cf005e25a44b38d3d01320b2c17b8611134e35fc5f0899b01d22fac3968bff0126050437281df0e021ddc0068733073a0c7c656803b022e0e4c28b859f11ce33fc32781550ffe11fc21a4099934e268c4d5802f12ce25a44cc89a5133a26a4218867b01d2250437886e503be1c040068099133226740ef812512820bec02084a30cd2242c28682f1102600a4116899b063e01c4338812b072502660c6803a808b266c4cc85a9014e0c7c0218591072500ee4cd891913321e244a085550ad20f240108743060a0c64440804301520e4c3ee822d0b3224a4454402f934e33045fb8537172220d427d860916120c7428d88cf005e32b430c85170c4a1e244d28999013226741fc89a91bba26ac6d98d13123212dc1a088a3114a2e9406b86ab17fe024c473815500760b2c3158045134a266401d82f70f1202644d48661135626742188125033901164cd872d03be138c074859300b201144d487bd135610c4207899905ee1d7414b87a9014e1d5c02189bd020e1ed418c8534808b34f40d7403b805e145c6608bf70a6e2e4441a84fb0c122c2418e851b119e32b430c8625133a0fe43c4809912062e9406b86ab17fe024c4738155123212dc45288a3068224a449689a90cc226644d58ddd1b66344c4d18cfd12821d743ff8d1f0c6200ec0178517195a33045c8883516120c7428d88cf0a6e2fdc4ce83f9174a035c3558bff0126239c67e87ff134613ec30486190c4a05544cc89ab1b66036c02c8cb51992270c69e82668077266c58e84e3024a1c0c1e585930e1a072c02c8be108ea0dfc65a8cc91386341c68d83830c86153c26d842f01de16fc42c8572805f269c4cc899d134a26ac4d48431005e077c006839d0eed00be4cc899d008200ec4d282fb0cf602645c8883516120c7428d88cf13560fe44d484311b2614dc5fb8cc11bba36cc4d18cfd128201144cc899d134a00bc4d5404593362c740ef822d024a126c5d280d70d562ffc0498be10ce2156424081570196107c69e877d138a17140c483a109b60114077412b835622d43d7812e8133269c09582cb1a262e4441a8b09063a146c467853717ee26741fc8ba501ae1aac5ff8093198206e465688e709f618240a080990a2e05543158ddd1b6606ec5f08559090234f40d741bb972220d4584831d0a36233c29b8bf7133a0fe45d280d70d562ffc0498cc1037232b447384fb0c12050404c89a5133204ac17b8d930cf637746d98d13128206ec4a081b90cf61b7c0c641bb93361cb469e86fd0dbe077c6bf80e905d22f842aa831f0ab20e4c240864f08fe27320dcc9ab135226744d2812b133210c43bb81df001a0e720dbccc10a2e22da095ccfd172220d4584831d0a36233c5fb899d07f22e9406b86ab17fe14dc27d8609012605040958cad0132107c28b8cc111ce1ffc4d189a91b2637746d98d3d138a270c6648cb509022f842ac418d8aaa15a43c9884e8257269c4cc899d0082269417d89a3025626ac4d48431128206dc4cd872d0dfa1b7c0ef877d045a03a42d480290152171410f8553063e0d0416883930eaa22d43d7818c836f266401789aa8197330446480ca835f33044738cff1a26032c65a8d1f199234d41ca84a90a2e270a063c0c7103501262d08158803b266c024801d055506764cc81df045608cc22c40f181e2153a0c6c4a113bd062665b8cc9107d00be0ef8125005e261412783ce830f145c45b415f8622206a088c9a3133a010408840f197c2136a074c01b1355032e28b87fe819314dc5fb86ab17fe12045f08558817332b43a084f30bc1012e4d18cff059623aa00dc04b07e202e4025802500361a044cc899d0e12269429c89a30bfa22c402180c91236170c07d87d50195012e4cc8025134a006c02580f113461ddc130826308f9012e4cc8025133a1c244d2801b0b86246c2fe88b1008603242be80fb0d02015405c8a1f1352032c4d182f7039607240e680a70052012c22080750ce603a40ca40f1933a1c242e189a501e2266c3e18789123617f42be80fb12821d740af839111e223e41738077033a07dc288836e82bf26742fe87090c26149c31440f18f862694340849110ae0bfc4d18821004103a641288be81cf184c293810e819726a421885fd1236266438487890b8625042a386ff06361a7c2e484b1104201d435a84bb00ee23544b38969041e26dc26084c304ea166c17d80ac817300944ce89a513321c242e1801b0d02266c248885705fe0bec4d188210041028e28d858106a901f64a0843f10060ed44c0406782ea035201cc96712d20c9a012c01b035a009400d89a51346266402a87770072028c130847c8073015400d8025134633fc01c84a700ce32b403e8b1d0a2e0fe4584827f174a2eb44e3851b119e0d544cc85391982239c3ff84fb0c0e18642cf841f0a6e2fdc4d282f71a7a364c4d486811b6637745f08beb17fe35fc0e581250882062c0c789270c6a270c6648cb500b2120438480b90ab201d42ef853101dd01f64cc89a505ee1242033c01b0efa266201cc999134a00944d182f70922266a012c941004a24643ae8067007216ec452845e80cf) (ReplayFast.packedGroup 6 0x3f435288ed02ce0dea060c9a900221a4c4cd402d8f1600b205fc7890f0e207c23682e2815732b466085170241026639685211166104c4b04091996a214a042c8b312c1013e28b8cc1195a2e4441a84fb0a36181c1b086251bba26ac2e28be100b204b439a8476808b1d6c23d4011802226a40278045134501b64cc8521018204c201ecd130079013e4d589a5061a10c411e86150e8e0a1c35b4045934e25044d589a508621e5418681230e8e0fbc18082890f1a0d0448c875d04f100f6328801f1a3d00be68986310c56347c1658cfd0199007e2de85d50bc1007659985a11661004600889a9135606b401789990e1600742fe83a50682269c2e1822901021b5c0df819300650076017899913520114290870b002226ac0d6811303e610dc4ce812500da25a44b386f90de226941d2840b08e60d044d3804f003a1e2448c8229007a268c39381bf06e604c40bf801f06fe1d642a080c7063211aa036c99d005e26644d480450a4226ac00882e10e1606b421b85c508160d044d3846d010a00bc4ce8011135606b421b89990b8a07cc09281d903b607841a0840b1352011429082e1134a128c286831f061e0c1c2c388450b0616142c4806d0f1211b44d389990a421c2c3628919045220ac3438405125a25f2036c9a3082a234c4da806c810b1e2448c8229105612dc162892d0de600cc01e872703260dcc09885410eb21e9c1ae404f83e606b409281d903c2269429082e1022610dc286831f061e0c1c34e81c10122013c0c883d7006501b61eb8032808b00444d581ad133619ec042870b134a0c442b282f5134d00be00889ab035a10dc32c802f0df20e94239834100ae269a017c9ab035a19644ce83a50682196a00ec521134e24643c4870b09de250444380210d2a15041d685bf08f1004629b8bf7198237744d58db31a2626a46c98431002217f44d280990596269c6bf8be10076181467f8609005e32b428b80450f16020469e83f9003a1cb427f852112d2259c05f806d016e2c7446b82cd119e1864312841f0c5617d4215885b113e34d468f87ff11ce024c5ff8beb138e2eb45d2401d8102049448d899b062207e42d4888d0f7e095c00e815e808b00444d28099005e145c6568bf70a6e26a45f086050c12269c01d8cff123635fc16585fd1b2633046ee8db31a26266458480e905ee09fc16688cf0c32189420f862b018a1cb469e88570e6617d458e831f061e0c1c0228341096e2e943808bad022e20ec38e8beb17fe024c47387ff1a3e34d444f885b0856368c6d2849708fe0e5c02d864e808b2664384867b10ae173c39682f70f12269c48d85c30bfa1ef42c985690c02072407380ab0e020112062c857133502de18885a880db1484246878912361c2444685b1023a182c27082f9042100be4d489a71236170c4d58431001a1c2433d802f1202128c4cd872d00da027432382090ad225c4231402f934e26ac2188999005e1df44004099934a00444d1803b134d01c638480b7018a0c9201dc9ab0e1226a4218867b0b86246c4a0803b12821c244d4867b05fa00ba01dc7890eba151c1a483c30b261bfc4cc81c90e9e15a403a82dd0a221252017c5c3135610c400687090cf626643be890b0b26204c1a080710cd2015a008c9a70076145c65689a5135600bc5fb8537172220d427d8609133a0fe44d48d930cf633046ee8db301320b2c6bf8be10f160b3446786190c4a34f406d8d3d1982145c29b8b91106a13ec3048cad0c3218945f08919135210c46c98311002221cc2d4847f160e223418e87bf17d61d145ff88010126087206dc99b163a1484396810d17d62ffc04980db12d2259c05f847709020c8206dcd130a2e33045fb8537106a13ec3048cad059a233c30c8625021a2fac5ff809311ce055431589190f12364c5d288290ab212044e681af087e258205fcda31b4a081c21f847f1006236c46c874b0592129c4b889170579026648c87890e1619ec4d188b3128206344b0899b0186046c29089448077269c4d2802f135624044d48431001a1c2c5fb8537172220d427d86090cf633046d9803b17c21e2c16688cf0946266c58e88110e5a04345f58bff0126050403686470ad214344b880bf129e200c5d28625135626a42188be11722128c58e810d17d62ffc69e8d7f133a0fe46c98ddd1a2620a42ac8481119205540828cc9196e136c583877d05d207c4205830f060e234c169406d836a21ea01dcb91106a26944d5809909462c74086851b119e00bc4cd8811134622cc48086f10826253c69e894109de33f44d48431001a1c2c5fb853709f618244ce83f9198237746d98d1317c221b45f581ab17fe024c0a08625083e00ec16d862b00da2c1c22484810196347c69a889f070a05a44418d311a36341c0c484db174900ee2518b1d1a7a36cc5d2847f172204345f58bff129e267409283f91b2633046ee8d131052156424088c9007604bc0ef8b0709b620ca04cc9a3128200bc45984ef19fa2694480870b17ee14dc5c8883509f618244ce83f9198236cc5d282b50a36233c251899b163a2044396882908261aac4a78bff01260504312841f172226ac2518b1d105234f467e89a3135210c4006899d024a0fe46608ddd1a262f8443685590356120406588c91a3e18c404c8cfd134626a46c98ddd03be2c1c26d818913890266097818f0316))) (q (ReplayFast.packedGroup 6 0x18bc33a84570ee2223c0bd87e1047e169c1bc802b118502262fe891b0b861c244d2801113460bdc2d4831f0112122c31780ff01ea0c4402b40898cf6080c4d289a305ee0044012867b0b520c7c2fe87890976144c4b48967123624e404489a513460bdc18885a88113266c39685030b9e1a2407484550b1e00ea041c6f50bf6168a02bc99b0a06097a01dc3d505f205d44568898803700ec00d8011133a1c2448d85c30bfa03ec4a0875d010618a201dc9a3003714e44ce803b0b86006c4a08546803700ec1a0867b00ae269401289ab134626a44ce803b0682144c323891b0bfa1e2448481bf05ee16a418f8777067a22c4384808903921df423e81cb039a00641a58495003601d441240899346215c4cd403b933a1c2401285fd0112231428988a3018202d44ce803b1349030627183ca816b266c4d289a305ee1842044c99d011200ec4d240ad912e229417c82430eb61d8c466820d00e2291c3ed40998cf61a7c2e487630d1a1f82044c9a91356268c2188088812332b40484089934a0bdc4ce87090cf616a418f878912d2259c48d85c30bfa03ec45885c10dfe11b42a28057096a03a4474868d0fb900964d58025067226a2012c9ab004a1a8c01289ab0cf6267449285c30e1205f425a811f0bfa0e3407d81970cd626a41ee85c302fa12cc28a841a80ef266c27684f90d4204fc12f4071912e1f82037c95709d6258202ec2e101d1011627482c0804b0fc4012403190c213b42ee82ae804b0044012805d135601c44cd889702061cb428189410cf626944d480310eba038c48c8789013203a422a807d008a266c396867b002216fc0ba835b119901161ea80890b1a08bc21e8949128e04540cf823f0fc208541f684c10aed00c6008805d135601c44cd88970e5a140c4a0899d00de1c242e180450a4214a40748455124a031c085807700220be401840778f120f52038c01100ba215c038886109da1e4c1574071934a01c4008867b00ba25043ae88570506246407480770e1a02b43f48705079216fc2b981750e5e2162056c1eb025226a4071878903461d0c3dc8043060a22042b0822d015202b406e89a90f120f74072833907620ee406f838f063218f2056c43b00f216ca03bc05d128219ec03b805d128219ec2b440778aaa269402e89a900e21d74071878912320f243c987b880e301c43c6891080e3017442b807700220a0c0748025133a09f4492875d0b861c244a0867b0786042c038881f07aa0f241da82431102290444a81a30b56084c0b285c880e30174038899c80ef1a6c4d2405d934614e44d5805d135226944d1833900de038c3c4891902ba00444cd88970e5a19ec3d2821712fe03a42c1853f0e16041434b406f867200444cd88970e5a140c33d89a5133a1c242e187770f1a098c1298261124a01bc29080e908aa031c23e80c080df267449285c30e1200444cd872d0cf61e944bf80e90b0614fc29d854308fa1fe40fe87b30c8e05e202ec857134500de25e82c0804b0fc4012899b015a1e24012807713361cb40088503112e19ec01b870b0a4217a4387853b0a7e150c43486bd058100de0128011134a03a43d286e10df6266c44b89a900ee0bdc396867b13560ce4082803700de12fc02e83d511e20682056c0450a4203a405689a505f6094c1fe40ad8f12268c4cd872d0cf6004448c80ad02ea23e406a40ad9336225c281872d1346097c03e894100ba0f5203ec10100f902264cd8503112e1cfc14583d500fb1dfc3a14045934625044cd872d0022140c44b87a5042e089c074853b0a7e150c459834f076a0112037c99b0f4a149c44b850304be1cb433d873f05160f543f0877f0b2e1d9c16385a7049201bc2dc4077934a094c3bb4025804a26aa032c5bf02ea15ca012c7c3134a004403289190f1223c447c807712821d741c885010eee0a0c3988025076a068c1e484ed0e9a0aba03bc857134501862978cfd0eba32b46c98cb510a601843c9842900f901964d483dd134a19ec008899d0e12170c492808111fa23fc47888f9034e03a407d81a30fce12f40328941070e01da032c043010226742e1870913460bdc4398777075612d4160846d00ea0a7414c80ad00ca02d201bc72d133a170c384867b0022041400d80e70e7d006e4ce89250b861c240088089006e006c246869681131cb41ea80fb018e1bec044410b81860d42082c6b30ff903f66ee89ab1b2626a431a8843040a214a073c4bf023d036e3f680370fc1031e4ce848b0d5903062ab873f0ffa0f52053cd931bba18d46bf409b894e1614044406397ee14dc32640499332122402440118022018c4d483391355018e4d28011018e1f0c063867b134e03042e18709002204ec49289a90f7a1b0c2c987870bfa1c5408f85750ad207243c483c9018a026c4d380e900ea03040088063029a139c05385fb05ee11c406d409b8136015c0d384710086139a06dc6d11345031624680c4818f19ec4d380c10b861c244cc80c713521ef42fe891b0aea015c24184e108e1031e00880c71356038c4d440c7934e03044928999091a19ec008878b13521ef4361874507921e24062c3e90f65030600889a907ba267406083bb02162692060c9a9135610c44d387bd0022267403189190182269434987730d86164c340878905ce174c39682ff005a2664074803f022e268c3ae84290a1e) (q (ReplayFast.packedGroup 6 0x1d4431409b800604e44cd8769133a246c04c89410b8626a40fc88270cc60f142188239020e1a0404d82e305560364428875d0ae502566c989a9114223bc31f803906b200b426c8dab1b5a368c6d2843f1b2e0e6c04a409b82d605bc1bb40959b0a025403040999346266c4d282f70c2102266c989a91b5636b46d18da5087e365c1cd854880131cbc00440878f82227203bc03900ed021601683588107014468d85f500ae020a005c10d0f82002a041c63b113e1f9203ec62b0f0617d4110407780ee0d62033c039113e019c1ac407789b200b2033c4cd0059019666085170c490186698836680bf19246d4405d86da367202bcd211a6d014668f8630808713ec30440418c0a182201dc4fb0c0d00e66ee85ee806337742f9402d9bba17c2015c2ff0b5100a61a28198801b00344d54025816e269200ac10d0029008e25c831d06a5000e00189a680371cb4290809a80170a144e340038022002c001878d0eee0a0a001c00b00060044443891911661374301878b0d060f2411d84850f75002e011800a802f1cc43a8400b802e1a9c00540178006004433d875d1232002c4d289410f1a005c306860f0746006c081872d08e2019c0e387468037006c4cd89a50016096c028894d1355005e4d28011002e0094001801b001601444d4802904b61e343ae891912820bfc17b87130f7200c401586bd0ec2071c1da820d100a11ec3478691119a229401c80c080571c4c281872d0cf61d7448c894113560ebc032875106821d5a014c7470015009600d89a51336002c12d8051129a26aa011c01b0d4626aa00bc00b134a0934353400b803626ac351800b0006004401286031282006c4d2801702061cb4281889705a2077c48c875d0f120ae4482810f125a24a44528529095a0304108870301c21c3402180af06be142c054807505fe11ea00bc0110006005c28b8cc1161209fc27d8bf70a6e182400d83f90f32271c28d8867195a186431280250f122e942db86ab00c62ffc5f08559090234f448c899b1bba36cc4d2802305ee01846bf40238922266a00bc99b134a0bec248400b9356006c3518b0904fe13ec00d83f9174a2eb44e3851b0c0e004400588970a061cb400181030cf603a451c86031982250446780170022225c281872d020603a451c860312821e24011891910ae058c06980570dc216ec03e8028802f005c008800b112e269433d80e90006180c4a0801b05f600ac4d282fb092100ae0b180570dc2138c2dd80770055005e65689190f12145c30c8625005a2e4406b86ab00c600ec01287890006246469e8ddd0022006c6d9801700c235fa01dc16300ae034c370807d0b7601dc056402d8f121d7448c81030c06250438485c30a9a0f0c014402b8c06138c2dd86e10a52040c4b48941056e1fc403a86c10d76169c2cb859b0db602b2014c10b0159008e4d280110f120bdc44b810301d225a44b38a390c06006c011801b11ca26aa011c16301a6015c15b86e10b7601d404c85970b4d002e5d2801b13561a8c584827f00360fe43cc89c70a3616dc3558519001613ec303899b004a34f46ee89a50022000c6d980630282005c0ab802305fe0bec3c488ab00421e8c0308d7e804712444cd401787f20322005c8571335000e4d185391356006c351802b195a14dc01280170f122e940058bf70c12145c6608003114a228c5258d3d1352006c1fc8db3002200ec271872d00462e4415a88350a36233c30c862500522c743d2897f105203a42c186ab0a2e33044d58011195a148438580630cf61cb447381550136200c0428cff0156029c4298cb500b2191c0168569026d00ee4d18857133500ae00d8041002e1e2400188a51146269400889ab13460bdc4d481f10056138c396803b0046077c249809d0c8e1adc0a78153085a00a40d588d306b625fc07b84e708ce21b2015c9a310ae266a00bc9a3002226ac00188a5114600ac271801700ba215c3d24017802200ac281872d002e26944d182f7135616a418f800311ea23a40d088a51146138c33d8341023212fc358803b00be1e2c1288745127d017e00889a301d2215c3d2403b8efa26aa015c9a310ae266a001c0030a72268a00bc9a513460bdc3a340039356006c3518003172220d427d8025056a146c3038ba50a2e330469e8011134633fc6c989a900360fe46d98bf7119e14dc6ee8d7f0052266c58e872d10521aac0318bff0282189420f802b0006006c00880170052266c281872d134a268c17b85a9063e1ddc33d8919008209b401d81eb0e16119c0a78389035616cc1048146807700444cd8503134a268c17b801b13361cb409281df0162054403a88e2805732b4055802b196a214c68386351a420f446d18da5087e18cc44f851f0732236c0b4899506e2220c58480f10d3100ae43b8480805326944d182f7062216a200bc9ab00361a8c0128229125224b400889a5134626a43238681127a24e43c4891905ee16a418f831113361cb4281868901d21e9402b85290b1e0cb401d4003804a144c4b489670bfa246c2e18709134a00444d589a305ee26a400d8789094a12ec0df808900ba044c00189a9022610cc2e189a305ee11b40be8647067a06c43bb8667024e005c00c81830326063c0a2814b108200a42278087032a017c15040038b5a117c20687530106180410184b5053e000c3f6848b0436) (ReplayFast.packedGroup 6 0x104656830f060e1b4c2d280fc810f2e3c01140858832102a039c3a700b501c641a88d7171e1da458e406b810e0c7201bc0391b0a0d6401acd97005a36b426c4005935200dc0028431006a1712002c003134a2f8401b85cb03be2e3c41a82cd03ba078c0028d131a7a364c4d48c21134633fc16588570a721ccc58e8307061e35fc08685a50bca04b45f5873500ca107c31585f50c7601043c1889f11de36ac02dc417006236cc26c40418006308405580cb00d6135201bc9a90862026434086150efa1e2448f8037016200d402087df0b820b8c4d386d10eba170c2b983e7020e0dec23e823f048a11c408484d1083a16cc38d895d0042220403c4041800626944d4877d0f12247c01b80350d02001c0ff81b5036610c42e0846d008236cc09d865503a60b9c0798889017d0106001877d0c2a1e2401b81ad135200d43408007174a07fc0cd8b8f0862170423682e300b61bdc28b8cad184214dc5f08bf700820d8466086250662233c39a88e702aa02c40028d3d1b26269c6bf880300cd016e41a810d113a2c743c9808c806f000c3be8cad184206b429b8be117ee01041b086151982145c31281b5036600146898d3d134633fc16588570b72107c58e8db30c56235c16688cf0e6a02ac3c1889f070a006658e88d713460b2c67f80031b26269c6bf88ef0c7e00e41ac802d09b236ac6d686ef1b2e36144458d1b1a0e024437b889d1749001600c8005135210c401a85c48033001400189a90862026434081ad0c2a1df40588503112e1e2448f8019024a077c15d88af006a001c3ef884b05c619dc0b8850f0ef62204442807880332694001877d123e02640d68503000a02c40da81b30d022f844d4843118422e3c41a82cd119e1cd401b884b010a2c2418e86f7003236cc09d818105ca0f7419c8655061e0ab41bb838104e602dc357808b00b622ba00cc0050a5e000c30a877d0a2e06b429b8be117ee01046108cad06c2330431288e702aa32d4048801f0c5a1a0469e8d930032269c67e89411a0e0b8c3908803113e0e1431d803906b200b426c8dab11de35fa01bcb8f00061e2434080051352026401b813b0672001c45781eb134e134406040378efa247c00280b11b6600644d380050a5e000c30a877d0a2e06b429b8be117ee01046108cad06c233043128835059a233c39a88e702aa33f4055862d1a7a364c10583b310062c2418e86f70122341c390889f070a18ec01c8359005a13646d588ef1afd00d61a08133134d006639982ad0d0200144d48431134e25043ae85c305c615cc2a3887e800b000c4d289a90132268c29c877705ee1ccc3c68717055a0aa400c80050a06037c00087670d0206d43be8827123e00dc0ef82bb115e00d442581a5037a19dc0b8828b0d5e0f0c4d387610fc615e446d81bf06f100de4d2800313461ddc39980d913520aa400c80df0efa247c04c82f70f1a00145d28be110ae2c74340853717ee36cc5c7810d0dee00d40d281bd134e034c44d8b0908da1c641b980d1006d00d639289a6803306b406f40058132269400189a305ee1c5c3bb878d0a721ccc06c80191092213442582a9061e0c1c4d480df0d021df401a812503be0aec457867702e20a2c39f86af134e01c43f185c300aa129c0df818305ba1d840c788d30c2e187c0028073032900d66108be1134a268c42b8b1d171e04345f584d50a7214dc5fb82f70e2e1ddc3c68849174a36cc340877d123e269c06a80d30b8614245848109091a1c641ab82c101b61afc16e4019934a000c4d187770e6603646d98857163a235c5f082cd00760aa43c6853919820b2c67f8d3d1b2626a461080ad07f2049435182bb0a0e270446781ff0d0206d465687350c32001c28b891f11ce01940558ba5006a100c0aa862d113a269c6bf801905361bdc2fa840d01220f0c6838721113e23bc31f803906b200b426c80dd1b5502b600189a9015a06b424f80ae815b02642818537000630844d28be11346215c58e8b8f021a2fac26a8bf705ee1c5c4d48431123e0384123867f08122c245d280ad13462f840d985b91b66034a056c5cb015e07ac4d3828d0b86200404e837d015a079a070c9a3000626a428480af036606d42dc8db3123e02640018be1174a035206fc9a305ee000c21885cb134e200404e87a1113601d40c240dd9b46249c1b58365031e060a06cc6c3135102be48f84310b9607ac4d381a70b86200404e848b090e02ba06ac5371842268c42b8b1d171e04345f584d517ee269c06985c310122c22069c9a3059614e46108857163a235c166810d025a1cd467f80cb0efa024468387210bca019420f862d1a7a227c1c28d93134e35fc477863f00720d6401684d91b5602246d18da5087e1bbc32288db08c206da064c7290e7226da060c9a712821d7406040c78a0a00c2060c99d1136187443840b79352109c2e0808f06f502d65fb855910522e92042c0b10e320212058c7890449021648f878909de09dc32e88190ed500c60188084815f260c0f3406b934a01ac1db40ad8ef21dfc2bf406b83e601ac09a81b3039d019e4648cb5005e33242fa89c30c7600f403340a98a9e191204cc099134d029e28b85bc8137145c0aa40998006266c3b481f9013602640e78681133a074c0f589410e9e03cc48d87890c22128c444881e8137000c4cd809903f2026c0da81d51172)))) (q (q (ReplayFast.packedGroup 6 0x26a201ac01719fe001c6608517184232b45fb8b0704fe268429b804306c2189420f89a30596344c6bf8db3133e2e941fc81250b1601ac037851b0f921aac39a84d5015602443c18d071a36237c6c988ef1a7a00fa019c75d128216ec2df84eb0485005e4cc89a11352269c44387890e26008448c875d1282164c26b83410f8a1f1c4cf801700921cac4cd81ff0bb1001e4d489a7133226840038035006602dc14140358106267400389a107be266c01a8999134e014c4d4828d05bd02de35b82930e8d020e01a899f024a0fca031c28d0b1500d64d387731342001c48c875d1332221c4cf803500c626644d0800705061d1c14986b71351018e00887890dba267439581f9133614740548595121900d66568bf7160e09fc4d085370086267c5d2806b0a361f2430c80071b661d744cc88870daa02dc4ce8b9107f2035c35580630b3e02f40088c21024a13542c58cb50bce16bc05c85c70e8200d405e89a5010626a201accfd007a344c0288d3d113e0e146c98d7f006902f64d0800713320a0c4d486b705261d1a003c007134902de4cc848901f20562046c99909121cdc36487ac800f001c186808c811726644d389a1133a267c2e18053010223ec3c0899b017a022c203846d069a02dc3b740cf85a213fa041c431047a0c3420582870e8d001e00389a6809307e42c5872b01062672003c99f135226844cc800700a6049400389a11332074448c80490cfa19fc3c789050682164a060cd0700e5014e3ec899c800f267c00388bb00a502fe33187f680a7001c09e80bf00a626a205fc58b133502f64cc848d07d6113405bc4e10a11014e4cc89a1174a191c05b89a319fe001c6108cad17ee2c1c13f89a10a6e010c1b08999102204f44d2858b163a002c28d87c90e6a167c20f8be117d6135406680ad0d6e35fc65a809b0bd61d0468380af0a3e075c20c830d086206a469e874700a601ca05bc99d01421c643b7848d0bfe138411a887080a70bb42d240499332191c48c8745099617743c48540806700444cf4007933e26644d080070102269a003c9a71346269402489a908660f940f980330816001c05b8746809324644cc89a513421c2c3c5867b009232b4583827f17c201dc4d082cd119e186429b89990f162fdc1fc89a319fe17f45c882b5174a035c5f5830b0ab2018c240859f196a033420f80ad00a6266c58e88110a42136c69e87410bba341c38880af1006227c1c28072809313fc4cd831503f2033c05e81250f12177448289071352228c45281bf0c8e20b42b4804901d501ce057889f1352364c31d8d7f00e5014e4d489a5122a268c1f280e500a607e43a386b7088202de17688d2816b183c3c889048163191438340af85961c82056c2cb0c5902a644388a3114a08ec3c7856c814b26644cd8811163a2c1c5f5800b133d022e1d483e880af346c02b88a10115026e5838b1d00de090204cc5210e5a104a047c88d004901c61848070811b0974210408b91de36ac33282188107247c3c4879a80ef0b3401d407185da0baa037cb070eca2662034c3750c96224a027cd8500ba364c01f4013815632b466088e71a26145c0488cb500ce00f46838da31b4a10fc44f8d1b0f9a15bc00940359a2600f4683889f1a36020c477843f001e07d401c888b04f6361401a40419a26341c68d888b0cca0b6c16a864300d20062014c75d124a09da00cccc1030d003e6c9863e8007000c4d54007862610e2002c8c90135000e3c48005133a1a8c0018071000a2e444ce8769163a043428d803b184200646568361119e1cd42cf853717ee001c1a0800f03be04941fc8099134a34f40cd85070c2a2f840da8059198202444648517014e0554020818b031e05844b58ba5005220a46d985590bd6261c6848721113e269c6bf898d128224643ae85bb0b7e03bc0278517195a346c2698d1300de2c22027c88b1b0a01746c9803e8083056c4d44019800600144ce81251381001e3c48006802723bc01f4007800e000c002899d024a18542834007934e2464007875d000600144ce81df01321eac09288af0a0e1a0400389a500b206d40d982bb03f61b4c28b8c2100e22e443b48b1d021a0ca428d88cf0e6a0064656859f1982239c0aa83f9135210c42e080131b6606040bb83dd05ce09cc4448465137a0102009c9a9086217046c989a7123235fc69e8cad1982239c04880a717c22e440868013134e24643ae89411afe34f44d28517195a106440e8733102e0cac18380210b4a0a2c4258066802733f4683804f19fa14dc322854f0025013e02b889f11de00fc6938d290a5e21e4406804f0852200a020c0b7011e08e40b9854a807f18b444585f51b0a18fc6cb8dad00ed00660018005133a04944e04013816a17aa007c9a9134600fc4d1853919fe000c6108071000a2e444ce8769163a043428d81df0f56233c39a8329134626a45f08beb09aa055c20f82cb001e0cf400981fb03da04942838403008232b4066862d1afe024468387210a3e269c6d9853717ee364c1fc8d3d113e23bc00c863f1a2600e41ac8ba5005a20a426c8559011217ac0544041934626740ef8125014a044413883bf0501003e6d980031352268c42181b510ca106467f8c2100e200145c8899d0ed22c74086851b03be1eac467873506522f845f584d502ae107c6bf8125134a34f400789c10e66) (q (ReplayFast.packedGroup 6 0x233c39a88e702aa004c4cc89a7050633fc055853717ee029401484d50bd602442a78d071a7a0072007c007135606cc0da8977134a004c02589ab133226844d38283000e06d40d98655184206b4583827f17c20b34467873519fe02ac01080590122341c0578d3d113e145c6608cad00ee0d8431288e702aa02b46bf851f172214dc5fb899b163a204419b899f174a191405883f90bb6361402e800f0112031c01780b308a601a2017c9190f120fa42a0402589d2208a010c9190f12001c4d581b3036a268434089990e32269432a80c5097a01141e44013933e268400389990d02004c01089a703f213bc44387891232104436782c08043267c4d58d931332001c00989a30106012c3c489a70c4206b448c89a1082235fc6108b0704fe2f8416688cf0e6a33fc05582cb004236cc6898517198232b403b83610c4a239c0aa8681004a200c69e807c804b07e427486cf058100860098007135606cc0da89768027268400386811332008400989a6804300846d98cad0096330461089a1000e26ac0d68b0704fe2f8416688cf0e6a239c05284d5196a024400f851700ee0d8431281551a7a00fa009c941002500864d589a908622684003868113320ce401285c108da269c009c88713361e243a288ab12c60084061855509ee004c43787eb0e3e14cc2228875019100964d58d93195a012c6608c211342001c0d68b0704fe2f8416688cf0e6a239c05284d5196a024401e851700ee0d843128155005e344c29b8bf7134633fc6838d7f006a147c477800f1a7a23746c28d971b5a031c02f80250a9e17ac014404d933a267c1fc8ba51332266c4088b1d172230845838be10989012e4d2800713561d24181403f934600c467f8d07006a344c68d82cb11ba013c6bf40319a260b2c3c1402b89b200c2014cba5133e26644cd881101350096689804a803b02bc44f8d930c8a02c44ec82cb1afe00fa00bc7891232117433c8696800f001c4d5401587f20052009c4e90b061d7a003c9991342001c0098017134e101c23687fa802f0d044d389991342001c009870b123226a4323867b0e4d001e4d289a9082e001c00b83410779005e4d08013000e005c4cc89a701021c2c11489a9037e267c2198647022600743c489a7123226644d0801300da006c014401d933608040bf804d017e01fc405867b05dd005e008899e800f004c4cc89a1000e02044d34007800e11b435b89a8800f001c092899e800f001c1a085931351001e4d08013000e1c0402989a7123235fc29b8b0704fe2fdc02189990e1632b44cf8ba5002e00440358bff0a36157404986190b3e018c4cd8b1f0f1207bc5f0878b006600a467f801d011a107c2ef82410056120418b80251351018e4d38919133201b4031888d10d6006c014406380da269c48c89990e16123c3c4875080a7269c4cc870b134613bc443861b0ace0abc1e083e08053269c34382430eb220e2009c013082e26a2009c9991342004c01489a700a6018c4cf40299336004c4d08999000e269c02988f7135226744d385c30e321adc323834d10da1384014401380261cac0fc899e804b269435b84191a7a32b4012884305da0a44149833f0b4a218c67f882f019a02440568d070bea01ca009c99f184232b4583827f002626644d089a7050626a45f0807706c20b3405285190e6a167c3c48431013a00cc67f841f108635fc69e899b1022049403d83f300aa129c5fb84d5174a14dc04d8cb5019a17ac05687410bea341c06e80728027004c39581f9133d004e4d4899f0e5626644cd8811163a145c61089a1195a2c1c13f812503ae002c2e581f303f6146c0f08329119e2f8439a80a50b3e135465a85af0b8e364c4d28593086235fc35b8d3d1b6632b40098415011633040a18066811726941868747047a0a1a009c9a51afe269c69e8db3134633f404580128067269c48c89410065022e48c808a8067221c3ae88ab0852263430d8373090a0834019408b93460a0c27788870eba2504157830d047a164c2188303057e0d043c688790e6220f2024c9990e16266c26785210092203a041c88d004901be48c808f0a8101264cc87e7079211a43f94029933a02842554007800e105c4d44017933e2c1c13f8ba500d62f845f540079332001c3c4801713421c2c4d389191352164c3238341016a1f3c48289a713321bf437586f30e4e18dc1b987590ea60dc411d80250f2e22342a040179342001c008899e802b2f841854007933226844d38017133e014c610828d0b1622ec4cc89a7000e26740148cff160e09fc5c7831d0a362c744d08ba500de005428c87350156266c5fb84d50122341c4cc89a7000e267401489a319fe330428b8cad160e09fc5c7831d0a3600ec1b08625083e02b46bf80af0a3e268429b8811174a022c6d98d3d1b26227c03982cb11de1bbc5f084d3007d00d668982cb012d005e4d38017006a188c4d440179352105c00b403592321e244d48433013a241445d899e802f26a40038035002e33fc4d089a30c8e1adc02487891842266440880830e5607e44cf40839982145c6568bf7160e09fc29b804306c2189420f8be1059a233c39a80ab015a36cc6bf89a713322c74052899f174a13541fc809b012217ac683854f015e191428f80950bb62e442c985c30ede0d041a684e108dd01264cd872b03f2267a01ac035082e) (ReplayFast.packedGroup 5 0xc3c00885cb03d6269c32380851a7a344c165862b1afe17d46d98d93006201f444f8da31b4a169400f88db008e2674146891b0b8621543b74017934e344c583827f001e2c744cc899b1022002c28d8ba50bbe17dc28c899f0022308439a803b003a001467e80cb00a2268c66088c913562f8429b8d3d1b260004345899d172201341fc8cb7031200f4683889f070a007c0d68bf7036e010400b864313b2349c69482db0c7e35fc43c847f00ad008e0da8813065d00866608b0704fe2c744cc899b1022002c28d8ba50bbe17dc28c8c210e6a232406580a719fe0624345804c803f04944d489a51b26075c6bf88ef0b96143431f81e1061e0c1c02d85a51b5500760a0806480330c2c3e08022802f2e944cf8d130022346c61088df00320e14321806113b218fc6bf8036802b191c1374013848e11c40d8864704dd001e4b48006801f128c000400b8016267a004cc21001100166608004801300541184007912a0022000c001000e06b44d54001802626644d080010506269a000c04b0a2e32b44d08537160e09fc5fb8043133e2e94035851b0f92186400389ab0146167c66088e702aa2664007801300021e2400e8cff015602b44d38d93123235fc6d98681003e1af421f8d3d0bea18ec0158dab11de227c0578d070122016424680ed0cde05b416c872f004e027c00b401f801e26844d389190f12004c02489990f1601ba00ec9a709ba02a401940019342266400789a7010226ac4cc89a1001e001c0008012802f1c2c35e85690bf20be4160893909c20fb441840019352269c34081cb036a06cc3858025133e05243c489190672269432a877508020ee43df84110ad20be4160846d097e13842e087fd084e10b44cd80bb00e200040c884c70475004e00789a10022267a007c04b0a2e33046108cad160e09fc00389ab17c201dc1b08625134206b416688cf0e6a239c0aa899f174a01ac37b8091196a007c0098999134e0a0c0568d7f0d02003c4ad8cff1a0e02bc28f843f1b2618ec00b80071332269c340800f13521d142368786802f36cc01c8359005a13646d588ef1a7a227a007c9a70026001c4d0868113321e2448c800f128225b42f684cb0a7a088a007c9a70096004c4cc89a10506145c6608c21195a2c1c13f800713562f8403b83610c4a06b416688cf0e6a239c0aa853717ee1a0467f80ab002e001c4d08999134e1a04007801d004a07ac22d899e803b26644d3800f0f1201ba00bc99d171e123438c8021063a2e9469e80251b661bdc06b80170122156468385eb0a9e0072007c00f1b66012c28b8cc1184232b4583827f000e26ac5f0807706c218944d081ad059a))) (q (q (ReplayFast.packedGroup 4 0x11f43db846d134e1d1400a83708017003c4cc8007134d00164d38017160e09fc0078b1d1332266c408800b0a362e942ef85f70a3214dc5f08011012600ec00e80051982008405689ab134a34f44cf89a9000210c40068d7f0bea008c4cf89ab134a26a4218800d00020bcc69e800f1332102c04286470a1a0b9c18783070562204c1ff8075052e1dbc67f899d009a049449a81890b4a030200bc9a319fa14bc4d38b0704fe003c58e899913362044005851b174a177c2fb85190a6e2f8400880930076007400280cb0c5a30844d58d3d133e3304000868b133a2e4402683f90312341c390889f070a007c0d68bf7036e19144458d7f009d0056236899f0862164c18783070562027433183ff002a079403a812511a60e7c22081ab038a04ba008c00b174a177c2fb8019133d001e4cd85210f4a12b4281872d0b3a001c4d181030cf6006c38584ef112e180c4a088b304ca033c1b883b50b76259c3b1875b0d4211ec3468079111a21ac3f140099332003c4cd89a10a6e2c1c58e881100162e942ef85f7133e00446108be1002e002404388e0802f26a44d5899f134a26844cc800f13362c1c13f8b1d1022002c28d803b174a177c2fb85190022308439a801d086200346d98001000a005c4d38021004626944d58999000226a4218850d060e) (ReplayFast.packedGroup 2 0x268429b8009000a2f8400888e109023084120870b0a420264396867b0f4a2fdc2568433035a001c19787230816003440989a7068211b4009874513aa0dc40f28b90800f001c4d34005801226846d98005001e26644cd89a1001226ac4d289a900021c2c29080990e5a19ec3d2805500160cbc286824f04aa)) (q (ReplayFast.packedGroup 1 0x16003800507160002003c9a5135200144cf89a3135600044cc80e3133a1a2c4d34005801e2c744cc899b10222c1c5d285df133e26ac4d48001134a) (ReplayFast.packedGroup 0 0x9a10002000c4cf4001934a0014000824d0605))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400400a000008040000000000004000010008400000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400400a000008040000000000004000010008400000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400400a000008040000000000004000010008400000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 82, 87, 100, 122, 174, 183, 205, 207, 218, 230, 235, 242] 0x408400400a000008040000000000004000010008400000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
