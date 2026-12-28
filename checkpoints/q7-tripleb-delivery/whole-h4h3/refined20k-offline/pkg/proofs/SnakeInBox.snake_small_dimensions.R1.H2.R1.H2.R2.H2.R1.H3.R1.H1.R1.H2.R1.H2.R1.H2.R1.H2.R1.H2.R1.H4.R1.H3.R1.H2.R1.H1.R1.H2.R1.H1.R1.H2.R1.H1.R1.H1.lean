import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742d81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba35462895)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x420740c815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7)) (.fork (leaf 0x1822844f821) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa25449815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa33462845)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b448831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1161bd)) (.fork (leaf 0x1b61742d81b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da374668c5)) (.fork (leaf 0x1ca19431845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45b899)) (.fork (leaf 0xb215c29817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1742681d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c841) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x6604c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1a432863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x102a03) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc778df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842f851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x10d1a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2dc53837) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc5a899)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434839) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21c434865) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba1542681d) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11518d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c436831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2022043f871) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b435865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5702e)) (.fork (leaf 0x16629451883) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2644b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3584b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10f1c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1161ed)) (.fork (leaf 0x1a224446889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0xf61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf617c2d81b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x19226444809) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x105175) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45a899)) (.fork (leaf 0xee1642b847) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x11018f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61d439833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21642a819) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da374688cd)) (.fork (leaf 0xda19431845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43a86d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045e8b9)) (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1aa34c62895)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0xc21742681d) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3783f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xe619431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4768d1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a839)) (.fork (leaf 0xee15c23817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x108133) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a224447889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61dc39863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2581b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10a139) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11620c05803)) (.fork (leaf 0x10e1a5) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3346288d)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x114197) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10e1dd)) (.fork (leaf 0x1ea1d432855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0xee17c2c857) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45688d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1101d1)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x73066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da344668c5)) (.fork (leaf 0xd219431825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10617b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda19426845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b2354698c5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2444788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c871) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5b036)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b234464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a228448889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x11e23445883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1b432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ae1642b847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x11718f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0xea1cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d45683d)) (.fork (leaf 0x1b61742d84b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1da3446684d)) (.fork (leaf 0xea19431825) (leaf 0x12781e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021fc3d877) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5)) (.fork (leaf 0x1c22844f891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e31c61847)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe618c29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045e8a1)) (.fork (leaf 0xba16c2a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2444688b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10a16f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be344678c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x106a0b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x18e31461883)) (.fork (leaf 0xc21742a81d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021fc3785f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b435865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x87)) (.fork (leaf 0x1c22844f821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce33c63847)) (.fork (leaf 0xd619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722d44c839)) (.fork (leaf 0xee17c2b847) (leaf 0xb6565234))) (.fork (.fork (leaf 0x101133) (leaf 0x1d239452865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4781f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca33462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x16224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2d84b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x102139) (leaf 0x1e23a473869)) (.fork (leaf 0x15224444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca19431825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10d197) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe1642b847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e27c4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1d439833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21642a819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220438861) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10614b) (leaf 0x72064)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219431845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61ac3184b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842f821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba15426845)) (.fork (leaf 0x1762d459833) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b616c2581b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1d432825) (leaf 0x128820))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e42c839) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19a324628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021c434851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043e879) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c234466851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5a034)) (.fork (leaf 0x15629c51883) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134838))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2e45a895) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da39452865)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1181ed)) (.fork (leaf 0x16228448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3746684d)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722644b889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822e45a839)) (.fork (leaf 0xb215c23817) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2781f) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11318f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xf61ac2582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c460881)) (.fork (leaf 0x1822844f891) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10218428821) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045e8b1)) (.fork (leaf 0xba16c2a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2444688b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea35469855)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x1021e434859) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1742a84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c436869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233464851)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4f01e)) (.fork (leaf 0x15629451883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e195) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722d4598a5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b826))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe15c2781f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10e1ed)) (.fork (leaf 0x14224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a473869)) (.fork (leaf 0x15226444809) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3346284d)) (.fork (leaf 0xea1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13225c4a889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe1642b817) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca31461845)) (.fork (leaf 0xc217c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10d18f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61d439863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a23346284d)) (.fork (leaf 0xea1b432863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d875) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844f899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045f8bd)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15626c45883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea354698c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043c861) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b43584d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5d03a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0x101163) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1722d452895) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x10aa13) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b616c2984b) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13623445883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2cc53897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722d454839)) (.fork (leaf 0xee1642b817) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b43582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0x132834))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c456831) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0xca18c22825) (leaf 0x12789e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x85)) (.fork (leaf 0x14227c48821) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a25449815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x202304588a1)) (.fork (leaf 0xba16c2681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x10c16f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b869) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21b4599431d8bb6172218dc409176e102a18ccfbf0bca3f0218bcfcf02ee3f4218ac97111162222189c7c50f860532184c76b16a90c1e3e087bf0299079e0f38b48860b27ec4e24303925624b45b142ff91862d52179c4fd176e13fa144c289169d0a161428b4e85cf25c40a642e382ee1832147c28f169d0b862e48b5685bf0cdc198814a856b0d0415a42dd969a2c3c3fc42db95e22b6a16cc16105a50b5e0af87550f021d3a16ac28f17560a22169c43d0872053a0f0c1e116910b3e5758aa116550b360048ab916122cca165cb5715d22c0c16042c9969624ac49687d90fc22bac5748b6310320b1e40b82be858b247c600892285872bc4579840485832b845ab42bf925e24a40a842bd956a246a15cc5db0b8d0ade1f283e702950ad619d814a85632d342fa809504850ab62fa85c4855325644ae814c854f0f841ef814a85270f441e6814a84f701e4079427787aa0f4c0a541d192ae0742137c399073e053a134cff1200106c60d88e2e84cb06c47164263836238aa130c1b11c51097e0d88e268207040c6a0425d820634fa12dc1031a7909560818d3a849f040c69c417f82fe34ca120c17f1a6108f60bf8d2e847705fc696423982fe34aa0c0c1811a2908d60c08d1284670604688422f8302343a116c1811a1908ae0d98cb2844b06cc6584223836632ba110c1b31959087e0808c90835706ac640420b835631fa0d6c1ad18e506de0d68c708307318c0db818318a908160db8c5084072cfc45341dd96861a520ecc8c11495075e4b681d193e627020dec701109906ee1ed814a8373055435e89630d6d06d672088c31c8506c671180011c4906a640288071012202c0a8819d929225345b1418583ba2d22028cb5106c601441b5409b8dba026c5a641819a12057c685417f9a4e34a40b9cb4902e62d343b68b5482fb345c5cc8d1882f7350c6a281a71691040e69a81671a6d002e0058cef19b9002e0dc8103036632d40c38ca70362325c0d58c8702fe05f40c08185033a05ec0058fff1ffa305a005c00b184905ee0bd8c32833b067461e4185830a312a0c0c18118b505f60be8c6a82ff06a463c41038366061c08081ab035a33246658cb91966328c6528c9b1926320463981b5030605fc6298c55189e310c0818c40836b318c62f81b48373333466d41b7836e30fc0a98c40836f05fc62141b58e222d1a0d9cca902ca32aa0c3c10103623252080c1b3036a061c0c1817f18ca319c62f8c5318aa313c6218101188106d60d68c74836706ac64141b1836206b40d48c76836306ac64241ad98da000c63741ab98f6055463e41a982fa061c634417d830205f462c4181830a06046244185833a061461d419d833a06a47fe8ffb182906a60058c22833b05ec618418782fa060c62b417d830205f46234181830a060461c4185830a061c7fd8ff91825061e0058c20830b05ec617418382fa05fc622417d830205f461b41818302060c7fc8ff71821060e0058c1e830305ec616417f82fa30d40bf81811fea3fcc60641818016306a0bfc17b185105f60be817f1fee3fd4607417f801630720becc2b02f72d04613400b967a3062004c00917ae002a0bcc00917aa002a0bbc00917a6002a0bac00917a2002a0b4c0091792002a003c0091762002a002c00516e6001a0b3c00516e2001a0b2c00516de001a001c00516da001a000c00116d6000a0afc00116d2000a0aac00116ce000a0a9c00116ca000a0a8cb43167e2d7a0a7cb41167a2d720a6cb3f16862d6a0a5cb3d16822d620a4cb2d0015051e594800a828b2c7c005413d958e002a099cac5001504c6508800a825f233c003412d919a001a095c8c9000d04a64638006824f21ec005412590f2002a091c877001504863bd8006823f1dd4003411d8ee6001a08dc74d000504663a38002822f1bcc00341158de2001a089c6e9000d044635a8002821f1acc001410d8d52001a085c6a5000d04263508006820f19dc00141058ce2000a081c66f00050406336800281ff001c335800481fb001c334800481f7001c333800481df001c331800481cf001c330800481c3000c32f800081bb000c32e800081ab000c32d800081a7000c32c800081a3000c32b8000819f000c32a8000819b0024329800a81970024328800a81930024324800a8177190400440b98c7a002205bc60b001102d62c18008816712ec00440af89660022056c32d000902ae195800481530c9400240a786460012052c2e10001028e16f800081430b6c000409f85aa000204ec2cb001102660c38004812f0604002409382fa0012048c17b000902360bb8004811705d4002408582aa0002041c153000102060a7800080f70534000407382960002038c149000101be0a2800080db02bc002406b815a0012033c0ab00090196054800480c7029c0024061814a001202fc0a300090176050800480b7027c0024059813a001202bc06d00010156032800480a7018c002405180c20012026c05f0009012e02e8004808f016c002404580b20012020c057000900ae02a8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x95411d822f1a3908160bd8d48836f088420d8423041606dc102845086c300fc5a242d9940a2d1a07ac8051012202c40383fb116a0544347891f07da0ff2079cb51168a00f407a80f306c22e041f240a381462d4c04f80a5081a0b6427c415782be06840b8815687e32d5445a83f08b33000445d8888881f0004207459189362d3a1abcb570bb60d5a18ecb57078e176c18e8bab0b9d163618e8b56863f055403c83c900e90c5600083148013002418f421d842208720ebc33d03ad06e638287af03710dce4e18be313950a2e5a7837317420a2a2c5cb570b9e2eac2e442f385e62d4a058c165016116262e68b568b0f17145ab45858b9e2d5a2c1c801169916063fe8b4c8aff1f6c5a5457d8fc22d2a2bdc7ff169915e63fd8b4c8aef0004444457594a62d520bbc177164115c65258b548ac329445aa455582f218ea07bc0f7168915464248b4e8a9f21145a742cd93f20b32172c00105c9151e04d8b430dbd15160b48a148a7f23e45a8453391ee2d42294c4f916a514960af8156897b05a425e452382ce1df2290c15500e903c60788b448a3f03cc5a2451581ea2d1207cc0f916890d8e1b18b50805b054c01641e383c62d22287c36116a10cbe002832e8a0314045a944fb89f62d4a27fc4ff16a506260b3818882eb05d42c641df83be2d22034c00300d10b460af874e848f091c5a6424984922d32122c2451699001e00382d08497092c5a6436986d22d421b2c36516a1141e4788b508a0b23d45a8450395c22d5a27ec009166513de56c8b5689eb212c5a744f38fb22d2a277cae316ad13b656f8b5689d32b6c5ab44e38b8e2d5a146c28d169d0b5616a8b4e89c31cb45a344db82aa1ada269c727168d133e3978b46899b1ca45a344cb908e2d3a119c843169d088e0048646835b08cc1118cff199a2d1c66e8ce319a206b465b87031971088e1118cdc899310bc169843b086e07ec0fe8b6086970d141a5814a89772d240d08171030912e65a4816f03d6079a25bc4c3029512d602a814e88a3114463042238446339a18cc3191f8912ce18c8fc28847108c646441b88363272258c8f316a112be7cf8ab71f410e8674983a11d2912b66e5880d1b9912ae4fb8b4681532d441b180a906c912a670482af1c0d129e6ec8ddb1b9637346df8bad1b6d128e74989311d2912863fc8b4c86cf0d9c5a8449b8e02210a24ccabb16a90dae5a8836b16ee0d9a23ac693168d11b623e848f05ce270a0f2c1e5169111ae5758ae916c511a65a98af305f613e2232cb5305f6176c27c42dd969a1b6c16e44618ade06442a044598cfe23c222ac7810f120532157c2af10de2d1a157cb4f055e2d344398b46875b2d3c14b8372850f2d3c14b8287044b086c10c814a843f1e2c3c6814c83672d4c25f854b09f1061e0a98678810b0214052814a83032d343b488070ff905fe4b1895f029905f621d843716c1040e74983ad1d2904064e28c051381002e0be8455020605fc0d58d250302089410f800b0202061c0d98d051a0e333422c8cb719e6322406b8b4488b332446528459197233d464d870b168d11666598ca11962331c66b8cdd19d5087e10f8cc1199a3352112cccd044a335c676800b1a0d11560bd8d4e82fb35846af845502fa354222ac1ab1a42090412e823582f635320d5c23508aa088c67681ab044a336222acd030446339c66e42238356333466a41ad830632f20d5c183043e330a0c1c22308aa11640d581ad08a2060a22cc423191d115620d8c9e88a32d1c62e869318bd112e70a80071c2d110e72780051ca110d65a38f1d140a3c7a213cb531f2a0ec47cb431986322d4a212cfe102f23f8a115cfe900123faa112c21f198e08ac20d81871945087e11284250846087a212c41b1941108e6448c8b00fe2d120bdcd4302f62d3c3c78d44836b06d45aa424384862d3220fc2e713810c1e5ab8307083b0b9c56c441b9932026c64d44179d1a3a847518e931d2a3a1c5e08e7e882b2d5c5708ae312e20c1a209c151082305940a7440f861e0d14172440193be27745b143ff9012201c15f43f980020ce41fc43fd927a2d8a1fdc91b124a1a3c1f68151126a2d8a1f6c93307d90fe617782e487ef1f7c5a543f194d2294a1f7cf730a123dd21f6c93902a10eee1dd893116a10fae1f4881906050fa640e8821057d0f961de83b3029d09465a6824b0486023c0a7825704a22d821f1c08f029d06ee1eb81ba849b09345a643db8b962d5a055cb5716162b62028cb5106d601445a9850109f202ac04b814e87ab21545a2803d01e90f4e5a9854d098213e21e8c0bd0182052a1e6c4cb0992052a1e0c94712a205421dfcb470e56044c39343b984de0d921dbc5db097e17421d8c56115262d421d7c18d05a90c761e3831c875727ac4fc8b62874f25cc38289c085cf25cc17343a392e2270a1cacfc70bf63f221c6cb4f10d21ef442443879736078a017c02f16890dfe6be8d9286f727ec4e643798d9e1ffa1b9c287169d0dc62878b6086bb29346008a5086b73ea40ba8faa86b32e9c1434357897e173a1aacee3087e3b921a9cf731eea29a453581508137026c5a343519d6e3b2a196cf2b02d23cb2193cfcb064d0cae4018b4c865312fc2e34317862e3f52193c3171fa50c965848b0316c50c8e5278b54843b2d3410e832116950c061808b528643201c401431f9612)) (q (ReplayFast.packedGroup 6 0x3b0c76b8eec86f32d3415f83ff06f1060e666818284d301f431d41b784d200fc0db46eb9aee1e746bc46e9831a1b82373c0f70096147a371c07d087a0c6a0f9cd7703e635e2227cee3089e3b92370c14f0c761b7e01b81c88dbb08d412e46d39b4236a2368c8c3086504762bd811d09411b365488a748d9722442bb46c786920d0c0a546c5841a083c0a546c38d1e247a360cb4f052e063414446bf9c620c0471946bb9e1a123c78746b79b96207c6e646b58ea20b42356c09b08510fde40286ac824f049c1fb4689969a201c34446b38d220b12358c07f0a3d04fe67a8cf3027204fc0a746af83fa05d2356c80b16c5148676d8ef080ef01dc29044cd81361332355c1a505091aa602786568d4f115453a46a59eaa1a8e7b58f7e8d43230455a89248d3f16bc21a8317096608d4193825c8d3b20240a8469b86920d0c112467d89622fec28241218cfa061a08fc121023e160a086c507021a14fa34cc54d08c11a5e36b84da8acf159c2a04295969e0a5415182d4822b13cc08a83f68cd319a45a646958b0e17d45a640c3817e030c0a5406790a2103c426406380ce018c07c469396a2154c01e8362848f091c5cd82488d1b085c10a862e8d131da42c1468784221982342c98f08511a0e5578681950629f232ec5db0cb907260e18b97039119e617c84390819050e0a1814116c119de1198bed0aa10d761ae8b54881f1e0c3bf814c86230b942078311123519d633f81868ce70d945da83688ce312642b7866e86432d343b483208cdf054415f88b5124919b65a6866916a919ae4288785109919a636788090ccf0cac5f5857a8ccb22442cc46638bca176c2764661818a18d20fdc5f50bf613da0fac1f503f60b4a32fc2af05561542126cb4d04962e2c126438796920e1c0f0465d8bca13a225bc4c1096d196e5aa8b0d16990fee322863b00fa0c6a17ecb5105fa2a9410183fb1551196617682e48caf00c4061818f005919560b081c68ca7153c426821110d22d32328cb570bea161c327c217042a052a326cb51006a18e2325c2f105c9192615782ab0465191e432884f0aa119160f581ef05a5190e0c681930465190614b82a10aa118fe177814b02ba131c10a863d82e214920dfc1bf173a070231dc1eb03de053a31ccb5105f6157c1b146378f0a2a4453a463585560a5c0c682908bcb17945a94633807607bc0e246318df2136a317c34d069e052a30ac7a91695122e24589db16a10b3e1aa8ef082f327640bc885b059d097e12f8ed88c1b3afc76c45a99d7e3b4a2d3ce991d5d06d60da8e828b4339bc741444b9cde3a22221c44b088513e66e88de6895337446f64451849e36ea213cda51b7510966d28dc0845b08b46c944239aaa35ba20dcd551ad1097e12f85a91d81097e11e85a71d6108f611085a11d3508860da84a91d0906d60da8221047a097c71c41b5836a39c2110c413044213e46ff441387fa11446f443fd877a109c6e943bd849e10946de424f849e108c6d3424f845a106c6ca4239800222ec49288d5111108b60bd824f1afd05ee0bd82391ad505ee116817b1aad01d60aa80bd00f2083c03a43b3877a24dc4a083b308250fee50388ac86b72af434d4205964a25520c1c18319c608141fe8cfa845b060c11683fb19c90c661ad83188b630d6c2d845af8b5e16c2305cf711f0918267b78f848c0f3dc47c146059ede3e0a301cf451eb518067a28f588bff3c2413245fd9dbe3bda2fbcee11de917a676f8ef48bcf3adc76645df9d1e3a922eece911d49173e7488ea68b9b098473d41b19be606c22e5cdf5036117266e48ddc8b8f371c6ee45c59b92377a2e1cd9b1b61002e0058d8a8b7f002c6c441838b7e060c65f45bf9976334a115cfd9045509767eb822a84833f647ee42359fae3f720d5c1ab1ae5082e0d58d70801706ac0058d74835b082c6ac41ab8b7e08d412e8241035a06ac69145bf841635722dec20b1ab508ae7ed822a862f3f3418b43199f7a0c622d8cfbb063112ce7db84b286b73e4c1ad45af9f220d6a1f6cf8f07d910d67c683ec84cb3c6c13242639e32098a196cf17065a10d4792432d865a3cca2d4cead0b4f3a5c2d0ce81095306d473642619c7e098212dce3d04b5095671d8254888738dc11e41b584be12a42218e35036a3912221c4431ca512a672e8e5e836338140d8423b9c0608ea117ce01045d112e6fe822084bf13e412f844b1bf612a4705444b8896386227ccde508a3373c213cdb9084b368c211cd91083735ec127cd67047305ec6a9422d99f208120bdc3fd02f6093c11c8d1b19ee08b20bdc17b1a8d0ff667083fb9976333a0dbcc4f036d09a662681b6845709a411584251fcd08ae1158fee84d309a41fd84251fc90fee1158fec86b70d6c7d384271f390d6e1ad8fb087db0fb47d284271f350fb61ad8fae84cb099421a8f2884cb0cb479b426384c610d47934263865a3cd2130c26104c606d472642638886396a130ce5d1ccd096e12d8261036a392a130c4431cb1096e72e8e6484ab095412d81b51c91096e2218e5684ab3974731423d847a09540da8e4684ab110c72a423d9cba39820d8c1b1047a12a4709423d8896388211dc265047612a4708423b8896387a117c263045e12a4707422f88963872110c261044212a470642218896386a105c20b04b606b468f823c841705ec6a54205840a) (ReplayFast.packedGroup 6 0x3dfc7828f6b04c601be3bc8f54809b11b45a883a30fa616e42d585b70b36189c3148b4f00de2d143dd804d0b762d4c3918197169e06845a7854f0db2103a0cbc54d09fe14440cb472396a6057c5a789610e0e065c0d087d887471f4c2dc85ab0b36189c0378b4512e20e8c4e089d3080e0c042bb8b4705fe1c8a3e9c629169e1c045a347bb8f622d2a383c2f9080d1b665a7870513821b6404d84db00fe1b444e146d985b227cc21746d18916274c204465b969e1c1c3e9446d82ba2d4a026c629169e01343808b46809b01345a24157885e2ee4216404d8cb611b4026815f05ce18a42db85bb169e2d542958b4d02ae2d2232dc15d16a5101e2068b83080d11b6313804d00de18a42cd85b70b5616ec2dc8ad108da2bc45a5446d82be0b9c4e082d908da270416c83a309161034180857709322d52236c14d08da2d3c204840d00fe136c04d8b53085e0be436c8197169a19dc1578b4902e2090a24cc8bf0da1065e5a981970a9a057417985250122053c01b81c50c762d22026c06f0c4e18a45a7859b0b6e16ec2dc865b15a22b3c566804d0cb62bc45a5404d93862d14245840d16961f4c5a9815d05f2065c2a6852505e605cc0488561029e126401b804d0fb61eea3eec7dd05f62d4a32dc629169e16dc2dd8b4b0f62065c32d815d16a5196e32d852515a605cc1ae47dd891210323e9c0d3019e1f4c5a744a190d2128232dc52515ca196c5a44177935a05da3edc855169501fe03f8b448fa72144207854e8eaf1ec45788ae48a571ef45868ae487732d4419a83b88007000c0a8406f8c5201bc5a78701168d01be037852b0fa618a4307861b0b6e16ec3ed8b490ad205c45a6817d0fba1d5c5a347dd8fbe0a745a247db8a4a05745a947d196a22d4c17d80508f3b22fc2bb406f8fa618a4307861b0b6e16ec03741a190a22d2a0accb5109121a4a03dc4890f3901be03781a1169101be3f1806f169e14940ac8b4b0f6201ec103820902f901ee5a787db0aa21f44381406f969e2d2c03788510fc901be5a787b100f601bc21c87df10aa15441578b490c7605ac0e287dd03c11f960378b4f0f0a153c3de8b4d02ae2d223f1cb4f0e022d1a3f0ca9114fd1f7e03d806f009a071c04682d28fbb00ac16947db855e07923eccb4f15ae0b9c3c1854e8faf122c4e984048fab053445f85768fa715345a9465b80de055c32d47d1806e2d123e7c29d02f91f2e3808b4682b3056416947c980a6012c0e247c78aa20abc0f347c58e022d1a18ac8af06291f0e5a28855006e14523ddc55116920abc0f781c500de07923dcc16303891c0e42888550385058e0b18b528a7f1c0c5a3412d9cfe3a7474f84a31cd61682086c53f021a04b40a846978df61a5a367c6cf04262d322b3cb0d09ed018628f80610a29150e2a185668f570f0c062849d0e391e7e17d8b528f3b2d4417d854b06c5024e0e08093038510565ab8b0d08291e6e056814e863f025418f432996ae176c1944199833207023cbcb57161a2b623c9c18319b91e4637e87830f1f1a4433a436996a2143c5de83688e77100c5e184048d7727ec38089c08d3f059c0a845ff860215da0d6c73b1aca2d246a881f3035a35b46c044af895e1a7a2dec6bb0bfd0cb635d832c88871cec2de43fd8d7e110a12ac6bf04a906de39d81b707fa37b212dc6bf04b5173635f85cc84171cec10547878e7606b20d5c73b0355088639d86bf036e08820dac1b70e761afc0da44518e7606dc22843bd8e7606dc1de423d836e1cec35f823d1d5d104e39d81b708251df60db873b07fa379a116c73b036e08b20bdc73b036e05ea0c1c73b036e060a127c73b036e093c6e045c38016170a12fc73b0d7e06dc12f45af895e16ba18cc4af063116c625785b087db12bc1f64435895e10d2301cf390c05180679c860084c71aec13142658d763c2c132477b9e723d023bccf391e851dde37d8973138101360e0804d038d1dd60cf81a302951dce5a7828d17260a3a3b8c4a71b3e36a23b7c823103e05423b6c297033607023b2c0f916ea03da3b1c8bb0d951d864b3896902991d7e1e1875d85a60c6a3adc339067e052a3acc47d06350ffe75d835507fd1d5e5a787bd169e0e344348bed10851d465a781a50e9f0aac146474d836e1cec6b2822c8e970e6c1ce8b608e93274c4e1467b8d1619ec0c347478f521ec45a6821305560a3a3a2c4af1eda1bc430585b1086a1cde18b84b3064e1cda2bcc57917e2128239ec21f14e51b3e3d58b4a8d4f2a4435345bf90121b3c2c0400b8e7616fc00581f31ac5002e105800a8e772d4c68b81631a3112be2578b54836f06dc5a246bb8d762d1239bcfdf04551cce37d86d509b51c4e5a781a3052e1c4c3604731968a030414b80310a3d1cbe0cc87088e5b120c2468b608cab07ac32a472b892611da394c48b08fa0dca393c6e30cf2053a392cb0d15c91c8e16c89f708651bd637a85608e3f27ec5a3471d88fa11da063c0c7018a270a38dc6fb0dfe0532389c7090062074c0e442d7829a1dac16b4709806200b237bc4e10212134a017c02f008600b209ec3b116a502265aa8aad027a15d201ac035005901de04480768deb04a42b846f38d1e2d1a1d2c3a5029d021e04380768d572d3c15586aa8de33e047ae8f668ddf22342bb41ff9aee07fc6bc41d583aa0722171c5e105c51bb62f1855487ff))) (q (q (ReplayFast.packedGroup 6 0xfac163830289c72d5c2c28ba909c51a76403869c8a4b057429246938a52058c279416d82da149211ecb5108fe1a4a110c8b30e7e211411085a7094e08f239bc3950b621cda46ac3c71069234609e81c2919f07d40f248c993f62712345c06d119104863458120919b109c254c4a9045d0e964fd83a4919700f446348c985b227dc21548c782ba23162af81c091870f2c4b0840a8cd721a43d1866a8447129411148bd96a2157c28748b98caa1ba2253c7df1cfd0e561ca8b551f8e2c647e44395872a2d320fbcdc5094d07d60fa81f702f922de0c98b488c7b057431e48b39b1a1b3c6c74771969a36dc6e18770915f2d5c2ed83cf09c5161e5ab83d90bea0f6e5ab83db0b0d22b6029814e90f73d9c776887a915717e411146a59de21a92453c06f1ed522965ab84bf11472d5c2fa858c8f2f12243cb489d891222720d9cb5305f606ca450c4f907f908265a8814f0072082244fcb5305f6227a03ac095079201d244fc5db0a01093604880990499227601c836c913710c45c5843284b3372c12c8dcc91331ec45a780c5031a0a5c3a3489782c207123a1ccf519e61d0c3a08b62912b05343dd85768f271e4c422ccb70a7e32e23d9cdab1b7e2112367c6cf0f662d3a449c9d302fe0dca447c9fb124d222e3bd8e8a9113176c25f832917521612352c7fb0d49221e0a5809508510f6e5e683da8f5f1eb43d7814c90032d3c367880085a31e2c16841998062066234fc44913561a7a442c03f007a14ca441ce9307ca3a52440c22f1baa37aa40ace93102a3a5243fc3c5029521f60ae875a90f71fac7a848798e361f9243bc429178610aa43ac3610a650bd617a84f690e70574294486f880a019420645cb80560712117c831045d0ff641883fc847720c411d42fd9062172a0d8c831036108864188220836b20c40da423d906208f217acbf509dd04ce0a782d305ea102a095c13302560bf234fc69f029d1dbe437876f100e0932437c1510ede20241264861878a217e18582e490bb2ad453e485b885e10b416c82ff1249023623a804f0e3e247a045c08d0116071a142cb4f05560a12134c40d08120bd413445d98bb2155242ccb4f0c521d42170c2a705c1215e23a818480bf10cc02f842890ab0b9c0af88188de70b14379866e85b72d5c4b082da90972d5c4b684f68da7376425384ad0da50c262fa8309169921263b78b4a8ea32d3c3a88b8f0d551e866bb87a11af11ade35b8b4a908f3a4c4a08e94908b375c6cf8426874b274c4e540039ee63dd4535800282073a4c74a81030749210e24589d30d2521065a981b30a96025e04b8500907b0a8427947b58f6a1edc0a643c19d260f0474a44658922119241dc76b05a120e61d88a74906f1ea43924835879613da419c5e50bb6140a418cdf9054237da0d5c1ab1aca35b239fceab07963aa2001cf7300063dd239ccab516a9046e39c873f02a1043e087811b029920be2f285950a0511e623b848108f22d82416cb450296030c13d47b38f662d2a37ec6f90dfa0532415c1f103da2d82414ca7d17de29ca148c62d034a0a42413c22505ae1492412cd51084636046c181f31ac6106a1accb4f018a0a5c144cb4f06b20a22410cb1309f9207e448817f0aed11b600082250d8a2d5c2368b4c903b14fc17389c083fb0abc155857a83ef07dc0fe82d28ef325b44fb89c08b9321a411945c58b9217146e58dcd1b8636dc5d68db48d7f0f2c1e189c08c07274c4b089cc8c032d5c2748bf909dd0e867498e950742253c5a845bd8b7a180a132c2650c0509561328600845f08bc12a420b841636120d5c1ab1b0d180e3bc8602865b1de47ab4261865a3ba4781425b84b61afc1308e7c9037096c73c477b84b639da196c32d0ef5098e783826285430a845a246538f661e14428865290330d2c0a584b70db1205e4b0875683b307645aa41a18bca06822dfc5bf16991a1e31586868d2b1ec45ab87b30f461a52323c647169d18c63d786bd0c6119964af866481ab038406a469792de1a5a40ac93707ca250434f40038a26000a146c28d169d1cbe060872e8cfb19f45a846778cee2d3a409c7ad0eaa1dfc16846738ce62d42101c3010405108e221842290230abc43482d48af315e45a6480f961613ba405c7b109d1200e172814a90032d5c31484e28fff0f3417247fd8eaa13ca3fdcf0504c5068e0d1802d809e00b23fcc5630aa91fde325814a8feb03540a642d7898a131c0a540d581aa03443d282d68fe716f430047f19cd639ca3f7c17b045a0dfc0f98d628fdb3bb43f5c77b1e020cb2100cd77040235e2123c24716991fa6434884c8fcf008400f813f16891f964fd89c08fc7128c5a847df9d262f0474a458996ae138c5e385888fbb1e2c53947db827a29f23ecc53f19721e4a0eccab503b11d963b28b448fa72d346da84ad1b7e3752352c4350ef21a923ddc96b12de05320d7c1af001a0d0401984848f2f00cc1b147498e021c8a253cddb094e36d46df43b7878e17d41db428d851a2e3c14242138422084c27b472392da27dc4e046d9861e0f1432544ff92c21d22242c14b07a200b2236c7a90f2d0dc67b98f7507de0dc21dccdcb0ede37321d1c297038508265a8854b0771081e103820916c101362db804d0745000e2888b55029e29a40014465890a2d821d1cb530a9611940ae8b5283432bc43ee41979de2) (ReplayFast.packedGroup 6 0x33d408d8cf2932b060c20d49359d1623be75088ae8e9f2d3c0c6874e828733d40a18cf2908f24d47bf45a1922a23bc42385a1077222824c3ce6911c923b676e8ef091cb112c2518914904f0b1c36e46a59dba1a92134c48904d1207e00b8013104d0bf6070881e85a31eb416841af8022003c0d7425b85fa096a0d8c1b104b5173617e85cc862f06c42e64241862e090211ac3170469179e47285e691d7239476448af91ca3b1a105c20b11d906ae0d588ec847737c411d48899b0623aa2fdcb55163217ec5a64861915e2d5a13bc27716ad17262e48b4e90b7055c42d449b89362d3a3a8cab50ea11e5e3cb8b50890322245ab444592c611121f4c4c707d10ba63088480821f0ba44304107820e043a1fec98707f912863b584a0928f33d46798947027d1fbe3f78f7489432d3436d84a092f70a8414b854e83b32d543b581d89217063c0c5814a8efb1df41fe43e792163dca15bc3e7056d090e3d1884c80bb090c02e824a856f0adc16b83e88f673754254422f92f61eca0dbc1b7045d264e4e989f7138d09de2ed827709c526464f986a091c32304470498d8bb616224c5c9f70cd90dfe1bf8424930f367c3be498593a6272a4c1c9f70e36271a4c0c1c716ea07120d6c1ad11d519f601f867c904b209447548ef9d3e23ba4bfc2ff037521f643e863288ef18ac23b497d852e0654465497b8a2237524bcc47f06d908865a48d6503e6088201ac75b006925de5a8855f052e245c465875a921f33d4679890f027d13ee5a98501172e13ea240c55d0bae120414f855492d3131c16b86c70cad17263d185c88c7b062c31e4955842e0ac22e4c6fd0b912546365821e929f19a43448150929b2f7c0c0426796322c344a441d5831a099c0ea494996ae0f641ed410382ce040a288c4ad1b6d13e627c83fc88233dcc7ba83530a2614442084947800a046a094cb55116a04a42ba474d916a1d321f4c18b07d125063288217010924fe5ab82110c560f6a49ec70309e524ee1ca8f511e91126e434849a906f07b441b4939865a3daa23bc49d066611da0eec47503b903d61fb89f101e9240e17f8902915f0b5c45744f9920e13e22d8ce931d2a211c2d849359ed6098c03747a79aa22d246b281f30f4d24ce14b812e8fbf2d3c1e883ac825b23bc3ef812c92472d3c06283ac923f3a1c48a491d90560722462c9d3138504be01e88c4825304bc09449199bde08ea48bcb51007a23e2443cd8111d506ee0dd8886888b1af422249159d3a23ba489c03d0745244629f84fe921f059c08d47a788360dfa036c05d00da055a226c03f007a141a222c7a70e65081e7718ee509fa11342228206921b0e64197490b91e23dd2484c37f1b55241e1bf842687c70f0c16983e28d3f3b8c772844f0d3d20563b48a6b06b9169e27c83fd0b4220542d3469f935e1a7a47fc32515c910ce0378fb511fd0f8e219842f061a0f8a482cdeb045d240e219805f0f352406187842891ff3dac7bf84350e6d1a8e18782e48827104c1fe44af8c0a01bc35184ae91e31444289814e8eaf3b1476b83551dd9076e0ed8757168e22ce38089fb0cd920de14e81c28eaf2d140ed87570d762d1a3abc52f04791d4e37e814d0d22061a3a8c7850fc10b463a9876705a10fa610a863c858f0fa416346d795e220da23bc3d908fe031423b467190a22d2a336c9d3139914c657e8af716c514660a684ed8dae18c222dc15d16a50c46585875683b713b45aa8b450a4e146429785310a5a1ce45a788b3052e2d242b4856d0ea22d345a3884313f623fc14a86c1075a20445a581db0d9e086433687090ce20894153832106221c445a9845b11e123fe062853f11e123f62d085a6912322443ce467193f619c247dc0c50a7e1f945a34751969e08443a846718ade19c434782c512820afc1b5467182a219c445a836b0e9b24dc36e445b87b20fac23c845b09261d345b048f996a211fc1b148b3969e13b45aa88b316aa2d142968b4b15e220dc5a68751169113b6276880b169513b65ab8b4b15e213b436784e889db2d142968b5516962d5c57884ed169a1d445a4480b96ae2bc440548b196ae0f3c44446ef91621bba479c60506a223ca156c3d9055923de5a787850a9d23d6157828c91e717a43f948f193f627220ecc1d916a90fb61f6873689fb113c0a784499dc6112477244b3940213f220bce7f1cea105c74388e5025a3b1c259412982521b72259cedb11de3bc476184b283b32c540ec48e382ca0542276c7a9161a13b2459c6cf04222d2c5a68af10e4921164718150836b06d42d3483182ba1db23f7ca6314ce2d8a379c2bf0de51d362eb85548dbb24845ed89248b6324dc0a844b39dae1fec776806f0fd63dac7a88f7f1ece16c47bd831707da1b74193c4b3064d1d1645988450fdd0e561ca87448e7f22cc422874c895f0e5425745a78e7e169a0dbc845116606da2f3c73f0bcd0d4639f8350836b211445981b488a321144598450877b211445983bc8827211445984128efb2114459877c845b2114459822c82f721140bd4183908a060a1bfc8b306fd093e4598845049d170e45985c2801722cc0058d9b1b65097e39f88b3108a20c412f4317872a0c5a193c395064d23be39f8eb291db22cc6cc48eb9166365a472c73f1d69238e45a866f17b62482470c9ff11bf1a4448d43eb96ae174c2f58584858f)) (q (ReplayFast.packedGroup 6 0x545a54047808e053a00ac0150c522d3c3d885b90c4e2d245a3870113f62d1429d82fb16a514ee5a8860313820e9c4e2897109162d4c17c86e307f627942a68b490e0206444c081610dc214744bd42cd90da0b3228ec6bb0f161e3417343d3829a0b9c2cc43bf92da1f52134c64504d109465a9854d049b21cc5a9415980f2052a00ac627002a25843148b4f0d762d1a051c7030f621a4a00ac53d002a2d142dc859b0872101a00ac015168901360b78250802b2d240c88629169e00542dc859b0b76189c307861b179e101c0ac81f5087a01345a3870113f61aec4e2848b080a01e40a5815300620b9c05180db16a607243bf89be814700c45a389fb0e020644384802f005a11d40a78b5502ce2d1c16282bf077e0abc434824d09f501464378050802b2d5431386290c36183c2cd85b9002a2d2c3768b4f1062147429d80a313f62d1a051cb490f622d1420381f510862b3c0518701168d028e4e2848b080a01fc1e980a302c600dc49e48438d762d1a418c629169e20c43808b4690632f3c3138629169e166c2dc801516961bb430d860f168a101c5a481f5032220c456982e505fe1ec442186270c522d3c000883112e6087a421c233055e14b40f28173156a15c2418cb4f0d762d1a376c2f116a513fe43582cc874b2d34434857885db2d240c8856f13d5005600a82ed0c522d3c31383a50e022d1a1d2c4ff16a100563138961002a0e945a340158c4e18a45a78961168a005c00a8b51056a210c4e18701168d19fe24686ec83531534418407b807e19fc03d40f1928a250c0d44065968a01f4241813701e101660328059085d016e035805b085d0ebe5a78297075d24ae3ba802c915b27145a2807d0da1212e5a4818d13c11fbe2218b491aca35b44e7476d9b521dc46e286d28e6f0a84367826b0a9d1cd60a6871b0ce9190e5a28b4f10d21ea43808191071a19dc15086e10a9a1952127c3b11522071a117c793088635b44438dab049e08bc5a546159efe159e21a8736836f0ef40db45619b6e1df229bc7ef1ee5149e73485608a372d5c17384e883ff1e8c32141f99aee35e45a481ff03f1024604c80910489133e5ab87bd0acd024e0e48093115902ae5ab896d015505e65ab8b0b109504460888b4502f211f424789bd168d13061e58439080d09ee1698406822312fc5ab8b450a72130c2608535169e0f440888615169104465a484c309822d145a783d1097e2d5c0bc847d0a6e01ec2478b550a6a04445a28b4f097e2d5c29b807b16aa14e428d81550792133c4b0897100ea2d34586883304f62a4422a8ab514fd044625b87130e3e2a444e289cb156a04444b8845514fd09ee1d1876d0c8a137c20341798a6e2d1426184c10a6a149c5a783d1169209ec5a2852716922d5455a817884f71c4c14b827b096d133e5ab84f7161a01d45a64179897e2d5c29b807b152214d429c84c309822d3c1e8861516aa29fc3c0878905ce13dc32e8179098613041e8853716aa14e41e484b7090a00b423a871f12361afc5a388bb0e3505e65818b0d16122d3403a84b7090a00b401784750e3e02345a5891b168e24b40bc82db125622ec5b1872708aa1c6c0b382bf0e6a1b2426746158d9e0a1430a8b4c8a4f149c25f8b57168a0f2c4b98971043e25844fa85390a362d244d98b450a6e01ec3a88b5493672d2c3d8897b0382024c4d984dd0e4d27d63808b4693df10bc16c891a8a4f2d14293853700f61d445aa4527897e2d5c5a285390a3627bc25f8b57168a2d5429c85270a362d2c3d884f70cba2c345a6880b13ea0f0c35d8b4693eb2d2433c83fb038a05843938043070d27be25b807913de202c5a549ef96961ec4274865d07920b0c2048b4909be19140e2407b80f62d424f5c1ef00920e1a44bc2d30c8a225a376c55d0dd927a61d8854d10b9279e4b089dc928b0fdc4a281a893cb103c4df49d5862607ea04bc0970a511bd615789d4848721a4121466b8e0219aa1ebc3d70de9278e58884b293c320ac0f242238576088a4efcb570f620b6a4eecb570f622bc4274481f834a18b42a041f983f2053a22cc45916a105ae0ad816b103d276e4fd8100872f053c1378049072d1ff64fb870113811eb63d687fc8a330aa428c49d582e606124e7c1f3110d19ee33d814c938f17c45b042238be2088a269c47509a51d9e42887af0a9d0b862fa82e08d6b1d9c35a49bf8f62214427a425d9b3e36a412e8b4a937b1c0446444f58a9e2f8427a49bb9baa08ea4dcc21f14e515d609e8a7c864715d45f5832289432d3458a84a0926b1dec49a496392be258c10f8a728ccf199c5a6499d969a1e8c4ce49b796ae1ef45868502936b006c4d9c019003a1b824d6cea10bcd262e45084ad169511465a58451131526ae2518e6a931712b4450483d969e031436047d38fce0f9a283c1c90f7220f2082c1050a0d1bd61a186a28ac339fc25188fc848336a43e9411f8ac21bd408f81508457090411546df8e02262a148c34d08e60894148420789fa081c36f49a78caa1b82288cb4f044a248a254c031074506de2548511036d268e11d825a92f300f44bc49a1857e21124cec9fb10d219a44cd437b8e020dea4cdc2bf0cde1a3c16247578eae098a0cdcb4f03360d621e0c81b1d15040e08183c0933327f4410425d884a08ba11ecb51067a08f211ac23504b9265e3e989048237) (q (ReplayFast.packedGroup 6 0x2d543848ab514e622dc14287dd0f1a217409e8339067e11bc5a28b4b16a600ac3d8803d07d2057428d81c50c8a0682015c31f029500965a3801308e202140098b4908e211cc048804516aa012c0098b4908e21c0402980a5004a01145aa86cd00262d24233845d08de11cc1a183490056052c5a2807300b61b7c02c8b5280b72d140398765169205c4038808100d6016c2fd8b4b102e1ec4417840880e31b345a48b45113619140418070814b27ec55a885d14e61f74546878d05ce08e41bd8313168a27443308029169502465a7818d050902162c38b52810704f422d898080e72d240b8807d16961ec40408073010602aa039c6cd1692226c32283f507e601c409e898100e60932041c3e916a502065a4838307020c3431d81e280e31ce453e40598c7a057418d86451302135c26c840480a727f4559800880972ab4340402b802611cc18f8b448053191c47f4025808a2d5445b8ab514e5005e14f87ce80270114233845d08e211bc0098153005200941a4833f16a22d1c5aa8b49156a005c55a89fb0d9e1f743808b5300ae00ac3418a7d10521f6c5468b4b010201c40e487b90e06071413584df0c8e1544202840d10da01fc21f85070afa0514163893f16c61c3c041402b96962d4c55a87dd0056016417f8b570dba0b9c42e88d906f500ae55a87dd0d9e27ec380805916ae02ac384800911361a0c3ed81890c8a2d141d18646802f014c539401388e2004c00b80a5010a011400980a106722d4404f846708ba11c4237804b168e014c00086cf00561e2c3c6821f0e0201fc173898709b61a5c356404b808a012c539408584ee2d4a041c9d10a89020636785e50b3a146a038c1eb03de1c9c5a24059956a1f7438089fb0d9e084432385db09c61a0c53e82e700122a341bd89d111fd015e0bf88b280a722dc1ac8b4480972ad45aa402b969600043678b470e0227ec30184050586168c2748973043e29cc55a8b5480272d1c015846f08e2014c02286c5169e2d2c367846708ba11cc38086470026015c0a5808500960854038815f169e2d2c36780590f1a0b9c5a9855f08d213a202cc07101062d3c38086cf0e6e13d44df83d5168a038c0e0856514e9012e5a882f3042a01c40af8057010a01fc367878d05ce2d4c45984f70cba19e40a4852906020fcc025898f0d2e2252025c15f0f1a0b9c36781fb0f0a2d2402c842f029e18ec02540138d8a1b3c5a58b4f08de1174233847100a602040098155042e11cc04882bd008a1ce453942f38e7229ca0a4c51b15d60b9c27b8701076229f40a48b55155a23fc4f68188857b1e2c10f82e70a3613dc0fd82c3060215dc17f898f03750626173851b139a02664e8846a81232d3c38080d101a61e3439b851f168a00fc3a940818d8a2d3c380802b08de11c40298b4b0d9e2d2422e84730296021404180810f1a1cdc26586490a3e2d1401f803d030e2d4423a87210972180c3af8b52810301c4041815f169e1c040228b4908ba11bc23982e716a60af438080450f0a11bc10a86cf02be2d4c17380710102020c5a4845d13be146c0fd875f058607ac025809101320bcc39c83b114f902460f5818916aa139426781c701220a8432f42bd8e6e147c5a2803d16a222cc18d8645049e1ce453b40f98c762602025c0710102020c1138189168a13944c0402b88de11c4029804508ce11742398b4700561b145a787011696015c0a58083010201c45a786cf16922d4c39c8a7d10520ec43e481ef0f86172c3e3402b8d8a2d3c36787011696012c2a7878d0f160b9c0158155012a085c10f851b09ee07ec16183010aee0bfc342402b8d8a1b3c5a787010096153c45b8b4903de052c04087c70056010407c405392822d5a022cb4908e211cc1a6834f00a60d3c1a6847108de11cc15e8b4908ba25ec3468b4b008a05c40b7862f00ae0f344bd8045169205c4317805703222d240f7845d08e61d94020852f070d0f364f3875f16a50af65ab86510d1a0f3418f8b4480a72d3c36286aa80970a84373404592f62d2c3678b4908ba11cc15e8b470e020644022865f0f86014c02580410e06145c1c3404596920af40c8852f00890af65a3846f08ba0cf45a889990e0227ec3018b53057a17943938b44857b25ec380833d16a20d1c4fd860308ba1d7c02b862f02be0b4c367868d08ce11bc5aa84e912da0b9c44d869105fe0af24ccc99916a62d240f581910a9a05844c08b4493330cf45aa875116a125ee5a4897b16a6130c31e498785ce27524bdc4730c5e0c7c5a249458bf217bc41547b585a6226a164cb4b0eaa1ed416448ff88d623fa49fc30307560b12183cb57161a0c1a01dcb51007624fa4a1c98716a122ae455817c927f0e7c33946f78dee05423b3c40f0ecd0fb67bd8fb307d9066e5a7862d033524f625f869890df13ac0b084e7080e21bc3cd492d88fa01e420248e1956a238236fc9570dbd01160f28045030921ce38089fb020121ae55a8a728997132c5f9823283bf2e740ef4843887a1022420c2d9093a27023ffc7ff029520c64348ab913311f565ab83d9127d1f065a683f70f46199a366c7850d991cce1aa8ef08e132ad441446ed933e26945b146938f821cca30dc2ff118210b2160cb570f522c34160422f845e2412307ceef0fd50efe3b583be8b772d4c17d88408b73052c17885288a77258417c84c0802b) (ReplayFast.packedGroup 6 0x6de0ae8b4705e627a46a88cdd07961b8c4b8897306aa3aec77c89b9063e0ad45a48d65003a00141168e690aca07cc20883b90bca1dec7d98415036e3d246db83a6822b0f2c0b6848b13622d145a3808b0dc609f41418525004e2d5408f82810a7e09b418d84390486107c0af83d1013e0b0c4f48b4712e225cc55a82f3063e21442078755022a0ca21eac6bb168d0e9e20983d4868b04a43b743298d6a19ba18fc31f057a2d2218fc6e11691090e3c889e911722d220b6c53f060a2d1a045c873168d009e5a389fb16aa047c0138283050209f413a853f04da27044e281010796122c4e889d9168a02f45a3808b138212d40b6885509761e0c4e0816d177e206442a845d0cea0ca45a6408b96961a5429283a712e2022c10f852b109e090a045c0bd004e0a0413e826d068a20642a6831f0352022c06c80370eb914ae53a804b027a014c5a48b630aca0b2a292c98d16ad090e121884d169a21944368b490c7a172c40c82cb00962d8a25dc851169512d654884b4865311d425d42b9850609f45a3874902422d5a0b6cb57078e0ca2090c3c70571047e5a3828304fa047c5ab85db0b11047e08f8b44812317942ed8090823f047c29f80c511921aec28e83cb12e625c45aa8ab514fe185447488d9045e1b740af82ff0c960f4208fc16d050209f45a280c1018a02f43108b4b0db2052c2928643169a2d54586886902e6057c3d880530a7e160c402811f0f1a0104173881d009618bc295411f90d21ec45aa8b0d02e6160c334815f08ba1f3439282e702421ce408f46438c7a2d22317c9ed08d518865a2861596a2122401e86388b97176c1e385ca8ba3152c2b785408b9717d42e845a385e20f5a2d0c1eb0391161e3d68b4a85d70bac42f416d82da2d120dec865037905b60628873168d056e0ad816c8aeb176c393456980fa210a1d1c14f0c7600dc1d145658bb619e437189a684d309a40e145558bca1e7c39d417982f22d522a7c45f09160dca148ce87122a0a4474a45299b3e109428fc7930f4d146e19e86ba8a2f3dac27ac6070c2913b63148b4f0e0219da26bc71b1389132e5a4864503c9130616b814b054e0bbc35143a5874a23d42bc44b98cd21a241bc884483cf2d344ce88690d1100460608033002107965a481e516fe079a25ac78514e911be5a786cf0ce201c2234cb470db627dc434870109c1118637588e303f111763de87e888b708942e8432386462d5220bc061096a19ca120c2111696367c1204409853615521fac47d0ebd0fce4ab898487c3086429243d59cfe3a2c2e788f3082d0f365a68db5095a23321d8c3c709d10e0e19e881e838f20ac0e343818ad215b45b0435d869611821a6c92f05890c7e0a584b70a490c4e3808b46862307ac0b081ca86130c7c0a542fd87b220d2179c92f0d850b8655a8a728527034c0678ab50e7900ae585802b17ea13da148c9150b4224dc74941898a7e20fc147411181b2037c20240db8bf60c241ae400995720022064c9fb0c0502d623a871f12350026501800881472d441a0864c808301043678b4b0f461ec44528b4c808301041e183c716ae14745a340418f0a2d2445b854d057a01043c6878b00861c9c245847d137a2d1a02ac5eb138d010e2f285db0a3501063c2854d116e2d243c6878b003200740f789b513020a5c14f829d1696057406d87b105ce1974020804301460a4c5a3847d05221c0432180550c822d3406486210ada127c15788aa808302d43c28b491696036c3d8878d0f160b9c32e88b7136a07bc02087c501d6044432083c300aa0abc2b681e082231f143f28b46816b1e145a48b4b01b61ec445b854d03de26040ae89b50f1a1e2c05a83c30a3a2d1a05ac037169207bc03482e70cba0a7414f80b5055e19043808b46816b0b9c5a481e1016a15b40be82910d762d1a06dcb570bb60f1c3c2803702222d245a58189116e07bc4da82e10092036c5a342e196ae176c1e38785006e04445a48b4b031222dc2a681ef130205744da8a7105c211d40218b470e0227ec320891b10d20bfc5a688a509c6085c29e87f685c32d5c2ed83c70f0a00dc0888b491696062445b89b503de036c5a3418996ae176c1e386cf0312228c5a640db916e1c0432082af10d207845a6852d09c5028e28e8b4680ab1e1445b854d16920af439381ef130205745a580370f7204444da829d053e0a84538829102fa15a402a807f00f20fcc06d862f047a15040178627029620645ab864b0f62028c17f8b550afa2bac5a38053104d0af60b081eb13010a4623e8759081a01e406d82f10c5e00bc0a5405582ba11f439d82f109d6030c35780550ec909de5ab87611015046e35c86c909b5007e00f801907960b4c0ab40fb81fa03ec08d8b4684d7290451d891a8417082c6bb81ab0f0e35445d28d7883ff21a40ff41b7836e2d2a126c34f052108be10f875280230044495422d92c2130210ac22d045d07161708b56834327ac5a441898f521e8c400416b937e2d3a007c00f02d505262a98574828b256444840a592b60c42048cb570a06302c274408589962d3a03bc3e1043602f403b4083853e19fa040c9730d2501ce1a486a880e313d45a7405b92ce1d8a02cc95d09d9011606982fc8057203c5ab4025803a00640fc40238046007c0fc401388e20094009858716a50096022802516a211c40098b4908e6))))) (q (q (q (ReplayFast.packedGroup 6 0x18a425f85408be71b3c10882db169506ce0b18b530bb606ca211c423111235941f141df83be2d22283cd9f0a0e2d2a2bbc9071aca2652283c8810ca212b46db890689e3157c28341c586022ad45398829043e22dc5a488bb0c7615dc4c0896109e2137c0e245ed8bda17cc3a54697807219ca349c8a103f2241a196c32d1275007624e801d061a09d2346c9ed13a22732345c46b064a140a269c1ef03d60452223c3c30e4d110631d8441088e20aa255c4ab09a51a1632587708d0306445a4467f93e625bc4e0438d969e1c041c6467785ee24322e1c89f012e1e6a0c1c183111235944ca441f8b86107a317c00b0c961714161862e8ceb3a8c45746719d4623aa2f3cea30bcd19be75088ea8827206c209466190363a3232cc77b082519466eb89048c9b370c6ed420b841636b20d5c1ab1b59192e0d58dae801706ac00544258e7e1092213c73f084d192639f8daa88471e4c21144438f26110a0c1c18308450e8e0c683a28ba30cd42e840b5809e02d2260c2df098118862a6883884670d1c119455592c21b5a21bc96d086d0ede1db88a4855b0ab45ab411b8df6046a111c223169d024e2b98092890f20545aa446f95e215521f0c4c707c106263678188866f08442374011866e004200fc96d003d0bd63df883a82d705ac5a7429985ea2d5a0cfc4870531003e0cf800e88c303bc23045cf93ee1eec4e645b993a605fc1bd43c582fa055a0d8cde11aca082c5a68db50b721e4c0d887ef0789097612e86210f0a378c6b2820b0f261fbc2e78daf036224646cf876c8c431884735825d152229fc55a8b548c8b27444e2425d9aca082c0d685cf0bba268c3c987a704b917760d68d65041617743c987a68c8724b40a5451f9aca082c0d685cf1bc206c448c851f0bb9107e2e2841e8c5f24640d8441f883e06c21e2c3c5123118863108d65041518860058d9f1b5a17142e6876d0f261fba30ec183088517766d78dab03ed0b0e5a68db5095a0b0a2ecc7a30efe1d5441d436b85ee0daa2e7c00b1b5e1712188c55f06210f166d78dc30da509661e282588b9712dc5a945b99b6a2d3400585c70b8a12b46d08dac8b0f0a8414b80708acb0cfc2b24561929a12e21dec3bd0ac1149e2938b508ae339fc743812c8acb11f419c803d1059158e5a2848f01ed0d6e1f288bc83bb1b941ad81dc80a32d4c5a882fb079e01422b0c98b0ac115463808b46831f2d4c2ed82bd031e0b5c2dc452b956a15c221cc4390e0d12c65a8850509620c043eb45179352216a27bc31f02c206fa25dc9d9138905ae3c2816a896b3594105800b035a36bc2e287930f4e36ac0fb891904b6177c2f38ea11d16206c12e890484f70f1c13d408b91421df435b808a85031e8c42782808217042c48d44b3969a1e8c4348668825b04b448a43b7802a0eda248c491053e1fe2239c33d0c4e1502119c62d0f5508b629f822d046511a65568a8314fd118607f884883bf077c0c2445d957221b44f1445380de145a21bc3cb0872226a20fc76d123108ee5a4818d047507062fd85ab09ed033e06980cf038110764fd877688372c343d480d50839046e4b9811a84932d34047868b0491105e11d8b48882b22fc44a412182423b8a14cc2990c26158c2ec44138b9e17742538e8a86c31e4c41287a706c1103e4fd88bb1235102e0a582a712010f8e3c9841a87ab184430e8b60879b13942758980874f01f42298483081509065a78de3048224121b4cd6d110d0d865a58d9f04ba24141e682111bc10d360be8406868b0cec17242ad8c4e0ab21a0cb5106821e5a194c96507b20dca18fc5150152105a111c2110e9d024e30e822280c314540308092859b176c5ab8b4b0f520242164cb4f10d215420f4c82b03d10b0e6e18dd8857339fc251891e8507125c21b889a8503218c426427d8f42118213ac3c30f6909b655a8a7c837b213c0de4259861e1962121c5fb0bea140a11dc16f03d60792117c68f069900ae0158b56822f2d1c36d8869022d042e0858924822f11a44fb81170ded04765a688690db60472116c02716a5070610f811e836f1ce4539416d938a30244e1415b962221b455984b282431bb4772411f956a29ca013c027018a2d1208ac49d07c5027e2fd882e804f2d1c013809f16ae131426383d11689027e5aa8027168a030405e84b70141022e12c8946804f2d1c013811f0116027c5a883350e7220a204fc02716a2027c4be8b44813f009c5a8811f01160cc41e88b448117022c0138b51023e11cc04f8b5501420cec1e88b4481431474170409f93f614fc08f84730116271424586bb12e2009c140827d04da057c1738b550d221ddc5a88293058a028425d815f16a221cc17d86bb07961ddc207845d0ea62d345a2836102b61b8c04f40a182be231c1b0822e813f0f941b4408b850609f40908b56804f047c239802680cf22ec2ff402787aa0a0c1e580270d2a2d2a013cb4b04fa0a0c15c808b0a4a0f2c0138ecf0fb2110c0d5800b16aa047c14082750a7e09b40b6848b13a226c45a28ccd017a1b8c5a38cdd1eba367c6d685c5022a01fc06b80d919e61fbc3b6809f059a25c44b9885100ce1e44432841f0142034416440a18b0e1d5440982c5159611ac2be81730d1e2ac41a2409f9aa227a43a28ab5038209740ae823b07a2096c050809f036e1a4412182c5003a10e4498886f065d) (ReplayFast.packedGroup 6 0xd0c32082bd08fa26d42ba438d878e15444f48833057a26d4393847d091e14e414983da86eb2d345aa84cf06db0b84067878b05cd0d0e28e849a825b39d4743812c86230a5c01e831082132d543848108825f2dd414f829d093a0f0c0d085730ad605f43ac889b01ca0dd4102401d803a053a084cb4508c2042423e83c316aa04bc5a88b470d222ad43ed87dd16a6217402586e3151a00a62ea82bd00121ec438082e700860dec21c89d1074600a217ec09b081509de5a6808f00da102c10b8246836b0d0c24e85d1169a1ec457882430f161e343b0827716a60fa436381bb02aa0bfc4a8410996aa1ec4578848716062c242e88b4d048604bc5a88461168a2d1c3488bdb156a016c539866d0fba2174025821f0dfa0f643438961151a18c432388ff0606026c08484010a2e1512097cb53168a11d4230838d0cae2d5455a8b470d1e04bc14b8de1199a110c6a884230c96367c3b6891904ba07cc3d885871aca0f8c6d485290a0e104c1b68ebb06a23b3c1aa85e907861e2c150863f05fa11fc7c3855f0dc60af417d86b512f23d2413783e50e9a39fc36e83b907820bfc45d8705043e1bf476d81550c820b247788cdd0e1e36dc12a808b19ea39d42b881b507fe16a4131826100de3d441ca8fb307d20b5c401438d96aa2d1c230801305f90db63d88b47168a04bc2c3878d0f160a8431f846116aa0bf423a876104ee1be41ec821f156a016c0a485ff16a507165a2803d08fe0bbc0b080c3063d04be5aa82e108ea11840c981c5025e2d4a134c03d04d104be1e18b45007a11fc46389b5062204bc38b85650e4e195c26e810f105907165a9846116aa2d1c17e80130abe2d14230878b0f1a2d542b686870f622d1c2a8864715e2121c5818b0907b2090c3b08193007a11fc23a8ab50bfe07143b1868308020db410f885d126218c435e88e70136262421f885a85fb2d145a682fd05420a5c1c642fd8e7e2d342e887b1161a0bf45a2803d08fe064c5a688690d1e253c002871716a51cfe55a8a728e2f0fec0e446318ec218c237cc6f90c621c5c320473d96a2157c15e82fb0c2a11f41e18727125a21f227bcb4516a211fc01e801309ed1c365a2847f007a157c46580c300c111865aa846105c106f63d881bc8c8b27b432244618a3a2d1a07fc301110903be6e684611b95039e07380ef0b6103f607e80ff0b611c1647789ab0d011c0e03c88c28def0d5c55a85fb03cd08c67348943089619c20efc231046e077a376c7010591169e1e38489007a157c20689b5112d0d6e01e82bd05f60d6a110cd65199a0f8c11089070fce03ec2d346eb878e0b4c0ab44af8ff63ed4257408b999a0f8c5a2890701150c2606183088dcf2d4401e848905f618545dd88bc8dcb021438146d98f96210233fc7050cfd0d3e1a7865687b70b9c4e142b7856e0f6a190c09b064119b629c829304ed094e0bf866c800f094c00346d7969a2c3425c46d388ea05cc0f1437f86fe141a366cb4d162a1a22042c18d032602122a3c7b116ad10ae6db842a86cb01cc15b41dd83220612089c381070d0426084870d022607742a343478f0a0212026c3470c4e24f201dcb510abe2d3401d8365029e0e6c1ce804c815b02b427d46cb956a29ca035c06b0635065e7ae81968d93122403c85088d0339cc2dd4675956a20a2028cb53097e2d442a580508c8725643ce4051867a0142215c909085518fe0c9818d00e117fe5a88013122e071617782f707d2030c32b863f0c9e055404381c48b4713142d145d58326064417045d192c21b5a2ddc6610ce915b65ab876113b9065e30281968a8301d43554539956a1f721cccb5316a20bec05183988a570ad42a0440d85f6176c206450985f6176c2024501891611f44e544e3916e14e4539448792c22b92218c6271161065e0cb8566885736fc28343f19bc22d240f981ad121214a428343b38a9a0af2191c70108fa122c464420583de012403442038bd617542c541db8bb6138a0c2c4bf0ba103862158bc7086102d62a682bd0ae9019e45d80e116a612fc0338b51067a152c02889610bfe25845a8854b097e076c340847280a32d445a985db08f60142033c0e1169202d45a28b5300b6176c1e784bf000225c403382510c8502d655a88bb069e02d432b8b4481c32d240c280e1169e0aac00a81a504220a345a240e181c2034c17386bb168d061606980e105ce061435d8b46830b2d1c0c28b49169e069407080d305ce22ec06e86cb16a22ad41e9888d000227ec207810b08ea2d145a78b4d161a00540d78225051a0abc5a587a9129d06165a3818516a22ad406980dd01c20f4c17388bb0dba234c1b9418596a612fc00a8b49169e06943648b4d161a034c06e80e107a60c0417388bb0b76152c280852b156a121c1f881730646298c2848b47081e080c23a856d05660612101c3c7169e0c044fd86dd0216235c1d98203115208144a9813113922d1429f8489052a10241a646c98bb62d4a237c48908dd116e2ed845a8d873b0c76288fd1d76274c73543c9879221fa35cc62713811ade55988208d6b220c3f146af96a20cf430a45e7935a129c2f3469796a2053c137847f0d2d13e61f184f88ceb23bc33a84a7894e3a1a356c7010ef11aae008814a8733052c25b825086d72d441cc836a8a1b095c28682e286cf2d441cc82f706cd1aa610883b68d47)) (q (ReplayFast.packedGroup 6 0x3aec2d38355078e0d4473485e91ce61a0476d8ef1048a0f1c2ed84390b4e26d40f98d511d9e11f422386e307f61c5c0b381610206093c08f891507fe098c1328f491f0e3d7407d42459df21fec132824506461b8a122c3c70bb610e42d381f31aa23b3c081863b0dc207240b38161049e047c48a83ff0fd60cb20bbcb510b4e111410f800110e604be5a28b51007a157c386833308fe02a208fc03f1cd236d45a6844b08a20afc67980e3096103863c6878b0e022d3443487a3088a05fc129868d12a21b644fe804b0a622d8c1fb82ff0f822c1c04d858301c229140bb40fb9d9e000c08180fa80af015c3c28b55156a29ca02bcb4500ae00845ab812f0bea2d4c3ea818d16aa2ad414b89b5168e0f1c43989bd0916176c39387db0579015e02b8785023e2d52096cdb71cfe3b3c21589071ce60a4474386711db60b3a07dc605122a159c1ff884680af2d4c0968b5116aa3d2455a8d510f0e3334211864b06aa128c73481f31bc239fc0108fb51f0e3b3c5a38d65096a0f8c2f4890903ee24644458d9f07e239cc74389150ce23b6c77882551eba33744fd82f300ae3aec1ff826300de0cb47b582610c1616a42b385271efe0ef407d835280af14e455a80570f1a29ca0d8c2450f16126a077cdcb1b9a03bc41189a0825b00845ab812d07b22d5455a855f025e0fa45a2801305f618544bc8931168e1b7417f88bb036227ec16241b1956a11d432b89b902aa0b5c1fc814a825b3be46a8878703e637840978e7f00423ed47c38ecf04ba108c6cf864b0eda36a448c8355036236dc14f8ebb168e33746b283e301160dfc73a812d0782104c08a85e707fe3b6c2f487eb0e661fec132832c853f21cc5a341b1968a12240108b570bb60f1c01e855f036221cc5a341b18cf20fec16c8b46825f2d5409781498f0a21aa097c12f036200845aa8b4506122d4c5aa81b1025e05245a8829f168d0c265a98b57052e11f40c683d9156a176c39e89b50cf21c9c1fd8161049e29f214fcab512c622ca0a4cb45018a0a5c23e818d156a232c01e8149062215945a3831f12c622ca097c021053e35441aa81f31f6a0c246cf8ecf16a2128c73f8de11b6a2d3425687870016171c73483170bbe108c32582c31232222c4d685e91e923aec4778edb1de209547c38da9132e39cc743891507fe098c03783951ea209842d4812f0a4d0c265aa829f16a22d343d18b470a72091214fc02103620a7c5a98b45007a11ec5ab83d9169a157c2ed843907f62d1c16cc8690f461bb438086e4853f2d4c5a38b5503622d3429c8869168a1e8c37682450e020a8430a808511961592149c9b516a2113c22484fd0d3e18ec15e892f039204f433e42458b721e3424d424385422d1401e847f0abe00dc054890b0e1906d619c803683632d540d8878510d506c60108b5716aa06d45a88b530bb60f1c0d8818d156a2d1414b89b5168e12cc43989fb0646266c0b38726836b06c40da4205831a0a5c2d341b580422d5c0c68b45052e2d4c2d38873168d06c66f08d510f0e2d340d6864b058624641aa81b1095a36d40108fb51f0e3d246b28de103e6354477c8e7f1d9e0f8c6cf83f1120e104c1e088a11cea04b474385e70ce217a476d87f31de21fec03783951ea21fac1ff8873168d062e3358b46825f359427c41159cfe0f043824109811e10f40ab40a1802212241e384c100c7003c2ba405f80e6168c1f4864f0611016e1378205029d00de01e855f05de23e2010cb45004204245aa82e10f620d0c0108b55168e02845a2805b00be11f41e18193006e0d0c1578b4516aa2d1c050847d00b60f0c01087b103261c043208b5313d21b8c15e89b5003900de20b8037013e15a45a980630039042631b86e716a5018e09789b4806f105c05083c3093a04540d080370ae615ac1be838f040a226c09d817d053e234442e405f88fa0f0c26981ef03d6027c2b4801c80b72d54384834300422d545a38873168a01cc0848063093a1ec45788243156a2d4c02f8a7300b61f74149866d036a087a02fcb51007a11fc039849d13d219cc48b836b06fa0ddc177805f072e06ec0c582bc821300845a38873069204220dac3e902aa0bf4318410980422d545a3887306660b840da8b5080432d54384802080c70f641ee89dc804300845a940298c3627ba010cb550baa2d543d8810906862ad45a2802100c609141e182930fba1a0c23e86e310ba2a344f48029168d09164f482bd078611f43718b510e7a1854023809f06720cfc162892105b20bfc13a81bb02ba18ca031c2e10a3a2d1a023cb5109120d6a010cb550042064c17040218686011c0478b55168a0ee43d88af1090e2c0c5848243156a042442e87dd052619b42a883d90d0e2d1c32383db07d215440108af10ba227a45a287b116a217fc009847f007a245c18082ef0e1a030c15080630cbe09140e784f10d7a0f4a023cb5513d22d1415e83b916aa1ec4578848716062c241a189e902122174336855107b21a1c5a38647008e0f6e3418a8d06062d8c4f882c4808f2d442ff801308fe00f433980a9008d0ee64398b4681e7236c07943b19ed6000c27a438d9eba114a1bac2eb02950db61e583b086872d5455a8829169a2d541a1836d168a0a5c0c685d1161a1ec41c68b5286db0db4267434396a62d345aa85d106ea0f1c2a88b450f6227a45a3886903fe) (q (ReplayFast.packedGroup 6 0x28e27f87b1008226dc140846905962bac23583ab13a2271202bc017013a2d3400e8b4516aa2d4c0d283b3052e26d423e83c301a2015a04ecb4d00e217445aa407196a601c400e8b570422005c31480270c6a2d12038cb4d00e219ac5a34071968a2d343d18017003a2d5c3148b53034a0ecc2a6807116a62d145a38873002e153400e8297034a027400b8b57009a27ec5a6844510d20074189854d0f4606944e9837b12be028c5a687a3002e00745ab8629049a2d541398ab504ce079a051c6a316aa087c39c810310622134140899d160e214c16883030d6616e204ecb51047a24cc4be833d038901c610280930a4a0f1c5a8807716aa08645a3835d0ded010e1e180130e39007604e8b4702d6007201dc7b1043e1914234868a803b005c5a2819116a60ecc0218553007a20dc5a38b55027e02743d8801d00762d145a9809d0f622d1c00e801716aa03240a48070807721cc24482fb0c2a1b9c05188bd0a3600ec20e897113f61b8c1f282c508ea1a440a6815f056a01e4099840503de0ed42f085e3022500765a9801d168a1abc00b401d803a2d4a021cb47013a05ac04e87b1168e2d445aa8b45002e2d4c064814900e22d445a9801d827e004c00b8b45013a1ec45a38b5501921c040a189fb0d7e00743718009029206441d9864700822ad453f8587059611a454689b50dc224fc1fa872708ea1a4403c8043069e12dc0af8374803b1b8c0c883b30ade007435d81a10e4e053c2f085e3061a10dc14184a5072620ac1c340718f621c0432380530082191403882cb08d2214c5b1401d83220ecc23e83c30dc60bb400e41498e020f1c0a180d10082161a0a1c48b08fa0c12064c701019100ee01d8b52828339a45a88e7f094624d209fc13f169a02743d88b4710d216445a9801700822d1209fc09d169a17445aa411f891200f43d88b5305f6198c31c873b067601e41cc410993f608ba081c7390ade079a069c6630e521c9a02bc47d00ae111a04ecb5316ae005c25f80d3013a0f1c34a409d968e1c0404e885111ed034e5a3801716ae02740698b4d076e1e1419b40d38f46034a075ce730571034e43484ec81a306444da80b4813b2d4c04e8017168a2d1c0688b57013a0f1c5a285db0872005c0c883b3168e189c380830509161b8c37080bf169a0edc020873681a32d5c1e38481169a12fc34a8041093502fe3d188690c81027600b8b57017e2d342fa8b47013a189c43940bf968e0344439801703222d142a6803d106e1e8c5ab84bf07b2189c1748473067a11fc1f583810e5606c437680bf048503465a38b510f4606c2067c2b50c2902765ab83c706ad0256666845080af17944db403b87960f2432e84c304a1008600884c0802f2d540a48017168a033c02b82ab00422d5c2fa803b078e042411d8b5301270a5c1e385db08721ba200bcb531bc235443c381ad168a0254342891900ae033c5a3802116ae00ec02f86e70e0202dc6db851f078e176c21c8ef916aa35941aa8ebb03e63ed47c38ecf1e9233341f1842b08260d442f487f3002e064c0428a75055e21b4432813d151a024c1f4816f02c225540c740938a6e04fc04e8edb032d005e6a88787035a192c0f98d6507c624240fb8919078e17d408485db087218ec02f8ef906aa3b3c00b8cf519e604fc0a082bd082e15642ae82bb028605f42864017813a3b6c77887fb01263dcc1f783e7079a06844da84070ae6005a05bc9ed13a2271204ecebb03e616ec73a83fd19b9025602b80cf168e00845ab803b0e020f1c2ed84390bea04243d1886903fe190437082bd082e15642ae82a5057608fc1e240939e920e3202dcecf020500ee0108b57078e2d1c01d8872808b2d442af836b057a00f402d826f0dc203ac339403b968a03445a9805700422d5c06785f5093a01cc1f48b470e0200ec04980450e7229ca049c15505fa06e2022c21f000225fc022403b96ae17d424e807307d209dc174801301262d4401b803d08fe157c327809506d60214157803a812b004c5a8855f06ce2d5c1f48093093a17d42608277012a085c31d8157048e25240e1809d016e184422f874b0ce503465a380cf01a200845ab8b450d0e21ca068c02116ae0f1c5aa8b4710e62d1c06884450f46126c10f80010e020b2415081ff00ae04bc5a940d1968e111406887a30936087c000878b02fe1c045a281ff00422d5c06785f500ae23144a886d900e60bfc24c81bb085205c411f84ca819f2d545a98f49019e3be408f83551d9e00845ab8b4501a6063414b85a71cd23aec6a88787169a2d1c0d6864b058612b46da81f31aca0f8c4848dbf13760f1c0bb87b30d023b6c77887fb0016171c2e6865906a217a47ae84b31f6a3e1c3f983230dc601bc1d841779aa235941f181f31b3e241a08fc0cf10e62d1a067c0d3168a015c5a3802116ae18ac23b811f16a21c044fd8539019e094a08fcb570bb60f1c0c68297136a01cc2d1847d044a111c29288610caa136449640f989be136407c4103859e038476d40fb9d9e0d542f440e18cde129c33840d381c22d4a068c0d101a61e342e440e1968e2d345a288690f46015c0108b570e02126c042864102ee37846a88787168e2d3466684230c960b0c48c862f03e61e8c6b283e31212265c20988690e0202145a2864109361bb4429864719ba12cc02b80211f6a2d5c7c38ecf01c2) (ReplayFast.packedGroup 6 0x131c2628051002e0c8c1e780c300d500660048b4716a62d54013800500a200641e3804d008e2d1c380800916aa009c0288b53000a006437383c7035a3594025815b1eba13147c381f31aa23aec7a4819303fe063448580850bba29d46db8de10a3e1b244328a8d1232337473481210cb226541a8842b1ce61a042fb808900122d1c028800516aa2d4c00c802700be011a044cef90e9202dc3f985370c0a022c0bf894303c50136075804d0bb601cc49682d6809b1ff44b7896b043e06da023cb470e0200245aa802700a22d4c00280190dce0f1c025815b169a21a436d81ff095603ac02385db125a25a2023c0b702da27643e040198e02238455a853904da173c4c884e3027a2364023401782560022002cb5500a22d4c0048017168e1c040448191004e01341e3800502da006424580b4800b02240288191002e2d4c1d980050bb60f1c01d82ed029d02265a3800901122d543fe896f12d6087c365408996a600245aa8027002e017c002402796ae1ec4055400580a22d4c00b8b5500122d343d18b15168e1c044fb88690db604742bd84ab011206441d9856f013a07bc2708117000a053c03e81390e0202fc3d18b5516a6002405580a3009a009a051c0ab009a028a044cb4d168e21a40048701002e1b6c5aa87a313ee2d4c37382cd015602fc1e3803b09c2022403e8139019e25bc4b5821f045a01ac2b1847d02d902260288701017e07fc0eb8b530c76053c0b08739049e29f2013c16d004e158a038c30102d500ee5a982f90159005e5aa8009118227cc55a8925168e1c0422e801712da1ec458586ad06f602ac0448ae5026200ec23586870c8d005e5aa8009168e238446089f3156a24940288b5316ae00ec038870116aa2ad45a98009026a005c3ee84710b9e185446c826c80e326f409583c700e2120453f853d11b21852095c12b10d500ee5aa80090e022ad40288b53169a00ec05f81ff0b4e2d42095c67f156a1f7446089f3124a1e3410f87bb14fa1e744e5813d0472051c09541d78e022d4c05f81ff136901ae03e806b0ec90146028800903ee2d544b68b530f6219745a882fb09121c2409f854b0aa2075c3e8807d0e7507de3a88b54819f1404371405180122d1c4fb870103ee01445a98b57042e08ec31489c112de25ac06786cf076d08ee10b81f716ae2d4c1e38480842f2d1c3358b4c83730ea425e41b183621bc421a8179037208aa029cb53097e176c244854b05f6014a0f1c22b1d861a940bc41bd82fe06f20d0c1971dae1fcc0d081e28407122428441f796aa1e1455a8a7283cf00e41cf850e83c718143fd843280a32d545ab878503c601445488ab514fd078e3c28ab514e506ee7a881ba83b717a429087f3095d07160bf8f7f037b06f411a41c385e2101a0dec43502f1062e290818a83773d240d886f1086a05e411a81b986323d74304418f9cfe177c4d58658831718143fd818f114e08ac7bf8435031501be0378606836301bc7b641a19dba3bca0cbcedb0bf9002e00585c6832b002c2e2418f9f6616ba0c5cfb3064d05fe7da85ae82f33ed4193417780fe136a021c2df008500a60ab802882d710540a6409d870e027201ac00d0069055620d8b5682a306341884149878e080a09fc4bf02f1032630b80c8826b10c45ab41138226109208dc7b7023504ce1988258823f06541f04011801a0042089c4230c91001e09a80068217042c094815080b3002402c8ab50cea040c0a289b882072d4423f8b530026157c01e8363060200dc004805911c2190c10f87af0b0e13da07ccb4d162a1e8c250886911c227fc55a88c10552146408586ef129d022e6cf808a81d70be407c40ad815a1c1a01dc9ff045e2d343d18b15007500de5a883e9006e030a068cb511cd203aa067c65b0ecd028e038849a813b078c0f08173055e15e2038c70113ee1e2c3c687bb1381014e2e1840c803b0adc5ab401796ae0f3c0ed400996a6005c0048bcb168a00740298075096e02745aa875100e102765a882fb0681014e5aa805300e22d342ec8b450012005c25f82c1099e0b9c0a984b700f211bc3a88b5080e301c40048017003a277c5a2809d168e2d4c03a8297062606945e583b3136a12dc0cc89fb0286137435f8726813b00745a2829716aa014c3d8807113be005c1898009034a2d341608b0d0bca2d4c46a8bcb076626d4134872716a211f405140718012005c25f8b5280a7005c0048b57097e2d4a021c2590d55010619e83830e560e0201dc86909710026189800916a900564fd860302861afc371400996a6014c5a280150012007401380170c6a083c31a820d012d00263a88b4500e22d4c00e801700a62d1c4fd860302861afc37186a9002a00243d88027034a0ecc2a683a30cf2178432e897312e200ec31a854d019206940218013093e124c175882b09521b1201dc4bb007500565aa8b45003a014c00b8071002a01d45a38b53001218b413f89fb013a270425d841d12e200ee4ef8041037a00ea064c5490bc61234204409d8c7a025e0678b5080af2d4c04b872680a7014c5a6818a80a72d5400b801d034a2d4c5a283b3013a0a5c4da82d300e22d3458680c900e22d3402b801716a600740d28b45052e26d41d98313013a2d1c05b8053078e050c2ba40c996a2185408f897d09120bec38182b480a71ec402089b700a606f42348aeb0d15)))) (q (q (ReplayFast.packedGroup 6 0xa5c111828b16aa2d1c5a6818d102227ec11780128093012455a86d6809300145a7831d16a5011e5a684ad1b6a183447e8577114101064da83cd04f500de1e8828680670f1c14b818d033e09a41af855b0699008e11780231335004e36785fb156a12e2000c00500022d3c10888590e122d52000c01316aa2d345a98555000a2d345aa8013168e2d3c0008033034a18a40c2803716a100e65a686db162a022a019cb55156a20a2000c00500262d3c019895f11f600145a780470c5206945a38b55169a2ad40098445006e2d440008033081e11d40d78286806700145a78047097e2d1c5aa8013169a00dc5a8854b0c52069406a8ab5088a0004019828d054616242eb85d300721c6c4ed40398c5203141ec847f008100ce10c821b056a00ca000c9fb097e2ad400083df05de00e41a2404796aa2ad441440398fea0bfc46f403384360864112877502a600cc0a6848508ea103a01bc4450cca115402387f4804715845a6401b81aa1fd438d80ac8027004c5aa8b53097e1c22009c005169e004c10888590e122d52009cb53078e00145a785db0872008c00d8013000a2d3c0118b4716aa2d3406a8a91006e2ad45aa403794fe29f43c4823305ce0dcc5a687a9161a27ec20e887913820f4c45d831511a6249c3478715129d006e5a882030d920284244807d0036082439c882880472d3400987a916aa03541e38b47156a008c5aa8ab5169a004c3d48b0d168e1c244fd80670fc2115436a811b0302266a011cb51040601fc38489fb010206cc033814d0e36115401b88df0d2229fc45a81870d3a1e542be401396a600145a780230c26187c00983c70bb600e40248ab516a901260028b4f004618a45488a7c80732d4436480a109120bec024839f007201ac206855703ea0d3409d80688047008c5a9402f90e227f435b4023800a02945a78d9f03560b0c6da8b4d095a002c6f1891904b6004c5aa80d5078e0d5475d8b470a4a0c742ed8f5d0432086c01085fb087202745a88e691df219641a88f49004a3b3c2f487f300460304138827907a220641788407087a07e401786cf0b7e05cc265402f8006181403840239e9200145a785250432004c10d809d1df23aec0528d9f03560b0c6da8b4d095a002c6f1891904b60084734865906a20d545a38b5501aa0c745a880251d9e17a43f980b5152217c47ae85db02920f1c0118005169e00845a88a91034a069c53d4023852a008c00282950be217ec36785db169a0f1c5a38b4f101219a4408802f053615ac02a834d02fa1cb424b82f10636089407680e503460dbc25e402380a6008c30280710696032440c8543034601541a6817d0e5a00fc24b83010636141407181b880e30d5475d8f8702fe08d40bc84351efe229c3fd85210d0209046b28368804b1b3c2ed83c70842101c178822502a601c2011c3c7004a008c100872d0ae901c636d8421015201c420340b5956a2d52029c3ef00061cb4371402f8d9e176c5a683c7055e2f7c4088581053605cc37a81e5009e07d40e1822480272d540028b4f156a004c314882880272d4c1e385db087200145a7831d0be217ec29282190d9e2d1c4fd8ebb014a367c0d582c31b6a2d34256800b1bc6246412d818f06a22d5455a8355025209f47a48013078e2d5455a8005169e0c74292821909120bec2068419005e0f441a28828805f00145a7831d078e12242068419040601f417d8525043608645aa8ab51052069415a8053005e1ffa009cb51028208bc2fb869d09720abc5ef8d650b020da40b9824101a23b0c4768255017e031413c83d11df20bc43fd84070842106476782e51dae1fb405a8012817f001415783ae816b3e1c064852f119d02b634881868043086c10c802081571d6c39540a98df603743dd898302ee1b42052c61d19b9028e38c87210655027636387aa806f035422a803681172d343b481810d9e0e92044c62b13ee0fca043cb4d0a7e1c6c408876b0af102165a7862b124501ae0f38b5080bf219c4388b62808b058c27580450af90166066849508f101461a58698809b1e0438d89c0808f1bfc3c7404580fe100a01bc71b0cf5009e33780e109461fc200ec7fb0fda16f449c86050389004e7a481ba80133aec3f6860f1dc63b9422785a908ae1a4c2934005800a00244ab89dd000a00245a389f70e02004c4ab86b9168e0024002802716a6004c5a3800503ba2d5401b801d168e1c0400280090dbe040c0e8403783ba03e400440278dbe2d4200ec005168e21cc5a3800916aa2d4c00984bf000a007438080a50ca60ab200ec66b169900667a481b0802f1fcc0c54013800a2d1c439800500122d1c36f8b510e022d4c23f80170abe00f40da8b55004e029400983e905d200dc054867300b20e7403983650736052c32780870d2e05bc00c8017000a00245a386df16a62d442af847f007a2d54013801301521a1c02c8365036a01cc327803707d2052c043869702de1c043358347055e0ac200cc4f7008a02fc14e80850bda0abc00e824b04ae0f5200bc00500122d1c36f8b510e022d4c5a687a30cd621a40ff8641036a04bc07c8b54800b2d4c0048005002e04fc25f8546802f2d545a98009004e176c5a3870113ee006400b86e7078e011c0048b55004e2d4c1e38019000a131c262847d018601aa023c43d1159005e00c8b4716a600140048b55004e) (ReplayFast.packedGroup 6 0x157c01e83ad075e075410d852b1f0e378c0528d5119ba060c14b82230c5e192c16189191cd619646cf8da9132e39cc33085e7136a054427e8e7f1b6a07cc0e48d65132a241c1488027169a0acc5a3881116aa07c441b83eb08ca3d2418e8b4d095a36d44ca890711421b3c3348e6b16a217ec2c986891eba12444a385b100aa23f40558ec51df223b400987fb114e0072009cccd04bd000e0028b4f052e088c5a6800f000615545aa40038006003c5a389d30651000e5a98005169e003c0018b47018a14fc4e988c88007176c0098005169e00040c6800f052e0a4c1d686cf168e088c5a6881100760ebc5aa86690432086c0288f8713a60acc14a8de3014a354466e81830c5e192c16189191cd219646cf8da9132e39cc33085e707d612b40f985850bf63d7434482bf1e92000c6da8cdd120e35944ca4003914208c40018ef90d36016403982e910560a1c0e480ff07ad000e14b8083013a010476781db07de0dc4001872d026e01f407b4043956a3dcc7ba835306e2144c497868f092e240c4474041969a255c4c981450db6021a01dc005169e003c5a3803b018a274c29f88c880772d4c5a389fb000a2d3c14b8223169a06341d686cf10222d5455a8669004617ec18e401d8bee1fb43f98f510c123d9c7c081bc8027003c5a389d313f6004c4b283d91395004e0028b4f0076003c4e98b4700260074062853f1191004e009803b800a2d3c0088001007602f40198b52807700145a7818d075a00845a9403392fa1302012c4e7126500762f28b47000a00045a7818d13f600f414b8223169a0a541d783ad10220acc3678b55156a19a44cd8b53100e0fac49981c902c607c42bf84650d61004e5a389fb001e274c1e38005169e0a5c1118b4d031a16242c286cf0bf62d5455a822f09720abc408883d0a7e2322007c005169e00040078b51040a2d4a007c00500022d3c0c6800f002616dc2e0859f051a0eb40238b528027003c0028b4f0026030405e82d716a5004e0028b4f0076003c2cb86130c3e004c000818d052a00cc5a983c7052e0634012834d01d6136400e403b801e00145a7803b017a030416b8b52807700140008b4f052e004c007818d052a0ebc14582b3043616740198b53078e020c01282d7069a00c426c84df037d004e0078b55000a2d3c0008ab50076004c06080bd05ae2d4a01dc3c7052e063431485970fb62d4c4da8439057a09ec0a7801d89be01dc0cc82d680273aec73f84a3000a378c05280011aa233740c18b4f075e0aac32582c312322d1c5aa82b3055e063414a89fb045e2ad4007829705161b3c1b0859d1b3e19a408a80330de60d4c73481671ce62d4c75d80051bc602940008d5119ba060c31785df06a20d542fb83c7169e0a5c0c681f3136a12fc2ba8f871eba11f477c801c801f2d4c009803b0b56166c0028b4f0c56184c30f8b55078e000414b818d168e26d410284390086010401280cb08760d3417880490a7e0f44391800f02ba024c2ba806d01be0b8c27281be809300145a780130c3e184c000818d052e18a4315803b0b3608145aa83c70872010c012804101960d34180843b009616ac5a383af0e8e0abc1558b4d005e2c3402486fb0dfe014c5a683bf05b9014e0ab809b010e07f44b888050e4a02641b94049800a2d3c1558b4d060210ec1e38001052e2d1c05b872302ae026c0fe880d07ee0b8c54689d909ca13ac22681be808700145a78001052e06345a389fb156a010c117853f075e1d1c15782ab0dad010e0c689e9002a0af41d1403b800a2d3c0218005169e052400980010b1e00ec0208b52807700146f180a50002354466e81830c9617d416189190c5e004c2c78b4f0c563be43148f871eba2d541e383551d760a5c0c681f3168e063c4fd8351045e33345a98f49007626d41028411028217dc3f9860502fe08ac0bc84351efe229c3fd852111da3b3c761899101a224a46b2890f0429010e18e8b5280832d3c1e38297031a26d4102802500820a540f6804303920bc406f806307a101061e38439031a0a5c4da86130c3e0d34396817d05e21c5c2ba831b0062003c0ac4025936a0f1c2b5855903e20af402081c90aea09ec0ba803f09160c041dd8532802700145a78001002600945a980c1078e0a5c0c685db08b60bc40214025800a00045a78025031a16cc14680130b2a2d4c023c3c7052e06344da804305e20f44007811f0aea073406f81c8808726d41e38048804b00145a780130002019c5a9401396a600145a7829705161b3c1118025002616cc0028b4f0002063414b89b516aa2d3458683c7168e27a415e809301a6007c00a89710136021a012cb53000a2d3c0a48ebb1bc602940008d5119ba060c325829704460b0c48c862f05160d84209835106aa086c0098219008639a4340809d1df22d545a386cf169a06344088669075e0acc14a8f5d078e0c7402880531f0e3d240ed8ecf03b2009200ece87122a3b0c47680470039004e0028001169e2d1c009853f00d62d545a38005169e004c4fd822f052e088c5a6818d0bf601a42d987a9051a0abc55a84b880d7050c5a980c1078e0a5c0c685db0872116c38b82f1022101a60028b4f00022d4c033c0c1078e0a5c0c689b50bb6149411282f1009304442d0827a802700145a7829704462d345aa818d168e0a2c40889fb0d9e08bc0248005169e)) (q (ReplayFast.packedGroup 6 0x20d401085030bca10e400c86e7053200145a78297031a11f411986e307f625cc4b886a70dd20584127873914f900e65a68e931d2a039c07e83a11296017c4a74037914e3b0c7bf8ed710f600ca01ac07d0e521b8c39883c8806701bc1f6402b9b6a2d3466e809480471e1c6cf81aa80373d24001401980022d5c5a687a9000a2d3c14b818d16aa2c3455a80210a060a6441a8b530bca27a429d802300022d5c586829912e225cc00c84550f32006c5a3402384d20af41d18b5102ca2d1c4fd8022804f06b46cf8da880073b3c1aa8002804b33746a881831b3e36a2010caf10f522c34243401188aa1f82007c00116ae25cc4b88455079600145a780110266122400787090ade0cd42a5802500422d341558b4700ea15040b8885500f6215c37f8186804b0e7c44e402196ae1ea4586883300ad00761b989fb156a1f84469801c80270ad429e8012803b1664026401982aa2ad43c48a7e802f0f0c3714013969e0834142400f85f62d4a006cb5712da00aa001c5e9002d00060018005169e0a5c0c6800105560b5406080bd05ae2d4a000cb53001e00645a889d3000a02940008d5119ba060c32581951bc639a418b82c3123219645a684ad1b6a000c5a78297031a07cc5a389b5097e131c2628b551eba0f442aa8295075e204401082b3001a07ac27e8d65132a24244cb8e730cc2179c00e8ef9004e004c5a68b150081004e767801301f6184c2da837312be3d243f98ecf1df239a40c189951212265c73984fd1f0e36d45a68b51060a0b8466681070cd2010c302817f045605e421a8f7f114e1fec290823108a21bac190894680272d3c26384c51eba12fc7c38297031a07cc6f180131b3e241c7a488a10462076c0128f72804f007477c8005014a00046a88cdd0306192c0ca8de3003239a418b82c3123219640f98b4f0006131c26283d1001a35944ca8909132e39cc33085e7031a0a5c4da81eb09fa2d1c5a6881116aa00bc00785551eba12fc7c38b5113a636d406889fb0cca2ad4013822f082200cc044804b060a21741708ecf1e9233340838a8d034212e47628b070a4e1d0c2284033800a2d3c14b8b47169a063400184c7098a0f4440884bf1f0e00d47a4402589a213540cc401d800a000400c8b4f0006131c26283d1075e00340c6829703d60acc0108b47169a20445aa8b510c560f6404282e900261b3c03987130cd2119c4fd8ab50de61da401c821d01361322006c005169e000400184c7098a0f441d782b3001e2d345aa85551eba12fc7c3818d052e26d45a3801916a2274c0528d5119ba060c32581951bc639a418b82c3123219642568db503e60074006821b00ee0a1c04283e70c26022477c8f4906e63b3c0198d65132a24244cb8e730cc2179c07d87f30c0a05fc1158179086a3dfc45387fb0a4208c44508d9f120d00760e4803105ad00660078005169e0a5c0c68b4700320aac34382d50a7e27ec080401996a600146f180a50002354466e81830c960b0c48c8b4d095a18bc6da8b4f031a00f4001800f052e07cc5a389b5097e131c2628151126607247c38b551eba0f446cf84fd09aa137c2aa83af102236a47a48f7303a6265c6b28413132a241c4508e750cc2179c0128ef900322d3c1e883af05660a5c0c6803d0392157c0a880110d56004c03b86130746110401b40199cfe15c400c802712ae3b3c0d0801d1d8a39ac11040199df2378c0c18da9132e2d3425688a11cea3d245a7829707a22d542aa8f5d0abe39fc2b889fb004e17dc3f98ccd06e626144eb80f31cd63a543508018806f0c3433b40359eba2d545a687df03b61b3c76786690d9a2c54460810a804b2d3c1e8862b006a1442010c5ad0b4a0a2a001cb53000a2d3c001862b001e2d1c0108b5113a6009429f88c880673b8c7728207135e25d40b382bd027a0432012c00f168e00145a780030c5600845a889d306e625845d5858d000a00841d7800316a200945aa40199e922d342568db51d9e060c6d489971ce63a1c48a805b0ff600644538f510c121fb40bf8ed704563b140bc88fd086a22847bf87d3084d00962f585fb168e00145a7862b0c520aac5a6802f055e003c4e9837312be184c30f8001052e06344fd88c909ae021c3d2876b0e161a241bc885d0096160c54683f702d215144158975110a0722010c021000a2d3c000818d052e26d45aa80030c56184c30f800f168e00f44be81510abe244c008883703e200cc15380bd00ee0ebc374826f08820aac18682f7121a142c5a689fb004a23c423285550202162c45e86ff01b6224a010cb55000a2d3c001862b0c52003c5a38ab513f6040437f853f075e217417082af05562d342aa802f006e00140008b4f000618ac0078b4713f6040429f83af0556187c0c682970c2618a45aa885d027a2d342aa82af052a2eac48981f1003a163401e85eb00aa119428a80610166008201bcb510096274c4498a8d01ea0ca43d2876b0232199c2c186690e2217ec58386f304d624fc2c585230bca049a010c2f7117900765a6802f13f6040437f885d156a012c4498a8d11ba03d43d282c50e22199a001c005169e0a5c1118b4d001e000c2aa8b54802700dc5a7400396a6000c5a88005169e000414b897d00260084008828b017a1302009cb47000a2d3c00789fb0026031429f810080270f1c0028b4f000206340018b5112fa) (q (ReplayFast.packedGroup 6 0x1c29f8015168d001e000800f16aa0034001843d0016023c0b28005169e2ad41558297031a07cc6f18289051e005c6cf820d1aa23d74003803103920064064853d0e5e2d1c23a871f006a246c03283cb128a186a00cc01d168e04241a940079eba005c6a88005169e002c14b818d05560a3c1068d9f051200045ab8747001e2d540068003087a001c0478ab503e6378c36283c905e21b8c1d38407091a178404f842f005202ec23a882b06e20784296801c80272d4424482fb08de1b8c461836d001323ec3a34003800a2d3c0058001001e2d5400680751d762d5c4f48e7f1df20a5c0c681f31bc600245a88e6b007a09740a8848905f61ad46cf850f0bbe0f941a88013168e33744fd861d058a35940d5869106d220743b6815f1232025c4458f870e1223bc4da83e71e923d7400140139d7600040048b5104ba39fc0028b4f02a21ad42ef835116aa003c0068d9f0c2a39ac00580751df20a5c0c68de300263e1c38489b51aca06b41f38f4904161db448c888b11de3d740014009800a2d3c0058001001e2d54006807506aa3aec7678b5713d22ad473f8ef9052e06340f98de30886128c7ae8019018214fc47d8b4719ba23240a183cb12e625c44fd822f002233340778d51136a0af4370842307ce0b4c393864b063617946cf80d901ae0b043b6841f003a33cc6db89190bbe06a425b8427022605ec1a883d1021e3d2432888a10bd20cec3f983c11cea149c2b886c31cd204b43ab8ed7114e002401040199eba128c0008b57001e110c0028b4f00162d5400680751d7627a455a8e7f1df20aac14b818d03e6378c3a38289051e367c10681ab002e35444da82bd0dc2108c1f382d305f236a43b6841f1232177c1a88019006206640e4801b003a0324296853d0c4614d439784750e3e02340e7891b004624c417f853b09ce0cba011cb4705f22d5c165800d09d219741098aeb161213ec28580a70a9e0b1c181884b0a2a01143a080af0246133443b401985f23aec0068b5702960f2418584070bca027c160842d1b6e089c6df8dcb1102045400c853d0a6a0baa010cf7f1ea23d9c019401d9d76128c73f84430356108c20f85df06a21db448c8da91df200646b2811507c60dfa00dc1c1013e14ea00ccf870035005e0028b4f031a002c14b828900022d5c5aa8ab5001e1c243f0853d0f021e2417380170e5e2d1c00e808c802f00145a7800b052e0634155828f08da21e45a3400f801e006423e8016801f00045ab889905b6003a00cc00116ae226416d400f80022d5c5aa89e9156a00145a7800b05560a5c0c68773041e0d6431286190336226423e885d105226d415e83a307ea111c17c807f0bca1784048883312ee1a0c546800f0d8a0c2c00c827509ba124c0e340198616043c2318274801f00145a78297031a00045ab8031033207240b1882b09e615fc0b481250649001e0f6800680172d4c5a6800116ae2d5458680190f5200145a782970042140c14c88350bca1b9c4b8800f008201f421e86e30da2101c18082f10086002c06f83d102be057418381bf027a0414310400b80022d345aa801916ae0084373803b001e010403e87a9161a20d428185e5087a1b442038301008635445748aeb000a2d3c5a38039005e1b8c24684830fce0594734800d1d9e3be41aa8f491d760a5c0f98de31eba011c01f81ed004a012401182c312323be473480051bc62d342568db51aa21e1c00583170cb20d442f487f30002359401389971ce61a0429087fb114e3dfc019802b1ecd00960f680051bc62d342568db51aa21e1c005831703e600045a786c119ba0acc0128d9f06e236fc4cb8d65035619347398995123219842dd89070cb226b40cb852111421fcc3fd88e5006d00fe2a680190ade00045a68b5516ae0084373803b001e010403e87a9161a20d428185e5087a1b442038301008600145a78b47005e0a644b88aeb052e06340e48981007e2214226816301e229bc17a83070e36135c0c386d30145011e7ae800f1cd200146f18b4d095a36d40008b5500322d5c01086e70076010403e87a9161a20d428185e5087a1b442038301008635443c3800b062e2ba45758b4f168e00bc371848d090605940068ef91e923aec14b81f31f0e35940d6864b0586246432c8351009607b4023804900061a044cb83e31211011e0028de3169a12b46da8d510f0e002c18b865906a200045a786c1056600941b88997008d012e0008b5716aa2d340108ebb001e39a40028de3095a36d400c86e70076010403e87a9161a20d428185e5087a1b442038301008635443c3800b062e06b432582c3123219641a88f87001a3be47a48b4f031a0f347b980030d02009c4cb404986022d347b9835306e2139427584a5017206fc43a842f01e2067404d88670af5011e340800280573d443f68ed71d8600ac4a14043952211640aa404180022d5c5aa8b4d00421ea458688350a06179421c8005169e0a5c0c6863b008200640008b5716aa2d34373803b161a0a644b889730f52140c5758ae9000a2d3c0c680d515221a9c22a856f08d229fc5a38ab30e36191439a83f700be1b4c2c140418dd227a415e400f803200045ab8b55169a00843738b0d053225c44b987a9106a140c2f28439000a2d3c14b818d007a1224237871700f2003c35385cb02a6055201dc00116ae2d343d48b55161a) (ReplayFast.packedGroup 4 0x16962d145a48b53001e00045ab800712c22bc40018005169e002c1558297031a0b6c2f984ef0c021d1c0c485fb017a24440638101168e2d44245803d02a2003402e824902e20022006cb510abe09bc45e867305ee0b7c31d815d0395002618783d0800f003c00186e7000a2d3c00582ab052e06340008b5716aa2ad45a3841d000e023c03e843d002a14fc147820d006a0f2c4b8801f0dc600442fc85ef0452120c246882b016203a40e44007801e000c005800116aa00345a389fb16ae1b9c20e89e9156a00145a78297031a001c29f88fb0d7e050c4b88011136a0af437082d30e4e0c3417c8437118617842f18283094a036448e400780022d5c00780030dce002c5aa800d168e10744f48ab5000a2d3c1558297031a1d1c144828f000e0f2c4b88011136a0af437082d3061a14ec21b801b02ae0a0c2f085e3094a0e441c9823703d1001e0028b4f00160a5c0c682ab051e00045ab874716aa003400181fb0cba001c018804f005a0e241c2838b03be21da003c005169e002c106800116ae003c00186e716aa2d1c20e89e9156a0a5c0c683c908da10e400889a6800700145a78297031a00045ab800312c2002416d400380022d5c0028b4f052e0634001807d087a004c001800116ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008140800840000004000100000000000004000a000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008140800840000004000100000000000004000a000000010200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008140800840000004000100000000000004000a000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 85, 87, 102, 156, 174, 202, 207, 219, 226, 228, 235, 250] 0x40008140800840000004000100000000000004000a000000010200040000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
