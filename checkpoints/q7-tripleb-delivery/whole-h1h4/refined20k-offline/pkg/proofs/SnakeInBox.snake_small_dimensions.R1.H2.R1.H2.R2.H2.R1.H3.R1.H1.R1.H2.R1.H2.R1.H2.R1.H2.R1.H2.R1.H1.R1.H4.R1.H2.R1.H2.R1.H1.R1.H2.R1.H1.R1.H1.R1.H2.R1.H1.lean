import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1578fe)) (leaf 0x1d22c454889)) (.fork (leaf 0x1a21842884d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19231c62889)) (.fork (leaf 0xd619431823) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2981b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e22c456831)) (.fork (leaf 0x1aa15422815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8b9)) (.fork (leaf 0xc21742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744c821) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15a2944682d)) (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6585b)) (.fork (leaf 0x108175) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469853)) (.fork (leaf 0xf61ac2582b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f22e45a899)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x85)) (.fork (leaf 0x13a2544681d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x10115f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023c4688b1)) (.fork (leaf 0x12e25449883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bb)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xb615429843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf616c2981b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c52865)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c234466851)) (.fork (leaf 0x104169) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642a849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c31847) (leaf 0x12a824))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ba2744d88d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3544a855)) (.fork (leaf 0x10316d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa15429815) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6284d)) (.fork (leaf 0xea1b432845) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2d45689d)) (.fork (leaf 0xba16c2a84d) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b435865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f899) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf61742d853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043c861) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x6604c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1021842c821) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1171a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b3)) (leaf 0x1762b45588b)) (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1d439865) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2644b893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394718c5)) (.fork (leaf 0x19224444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4781f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1762d459833)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3946686d)) (.fork (leaf 0x11018f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3646a855)) (.fork (leaf 0xda1942682d) (leaf 0x131832))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1941a825)) (.fork (leaf 0x14e29451883) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea1642a853) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1121cb)) (.fork (leaf 0x1ca1d434865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2344580d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5989b)) (.fork (leaf 0xbe1742d853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x101147) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba15426845)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe615429843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2581b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x15623c45883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023e470881)) (.fork (leaf 0x1422744a81d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4778e9)) (.fork (leaf 0x16228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c436831) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822c456891)) (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b859) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca1b432825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba16c2681d) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1ac3284d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c48821) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7506a)) (.fork (leaf 0x14227c4d88f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xce19431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a25449815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622a452889) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18c7112ae)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0xea1cc32855) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b232463889)) (.fork (leaf 0xe619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1762d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346284d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023045f8a1)) (.fork (leaf 0xfa1742a84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235462855)) (.fork (leaf 0x1da1b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda19416825)) (.fork (leaf 0x1822844e821) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x101153) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x102131) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1a432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6354698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x102159) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43685d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x87)) (.fork (leaf 0x1ba2744681d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x10c15f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bf)) (leaf 0x1da2b45588d)) (.fork (leaf 0xb615429813) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d432835) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2981b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15623445883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0xf61b435863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21842c855) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c23827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1121ef)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa1642a845) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xda19422825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xba16c2a81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b61742d84b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846e8d9)) (.fork (leaf 0x20220438841) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6b056)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e324638c3)) (.fork (leaf 0xd619c32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b7)) (leaf 0x1622b4558a5)) (.fork (leaf 0x107151) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xb614c2581b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19226444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233464851)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742a81d) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea35462855)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(bitC h 39 0 3 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da334658c5)) (.fork (leaf 0x1ca1a432845) (leaf 0x128820))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742d84d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x10c147) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e851) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13a2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1942a845)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2b45288d)) (.fork (leaf 0xe616c29843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0xea1b434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac2582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b21e42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1181dd)) (.fork (leaf 0x1021f43d875) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce12423843) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x124818))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a22c448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e22c456891)) (.fork (leaf 0xea15422815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43a859) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a23346288d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfa1742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844f821) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e6394718a3)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4b81f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae31c61847)) (.fork (leaf 0xe61ac32863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439855) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18bf102ae)) (leaf 0x1d22e454889)) (.fork (leaf 0xe214426811) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2744a815) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1181e3)) (.fork (leaf 0x18628c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f81f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a23344684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x129822))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac2682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x14227448821) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2b44682d)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722d44c839)) (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19e32c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7)) (.fork (leaf 0x17a2744a81d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x10615f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16625449883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bd)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xe616c2a853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e234466891)) (.fork (leaf 0x107169) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1722d44a835)) (.fork (leaf 0xc21642a819) (leaf 0xb5563234))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1a433847) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13a26c4681d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2d81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10d1ef)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10616d) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822c4568a9)) (.fork (leaf 0xea1642a845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da374668cb)) (.fork (leaf 0x1ca1d436865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61742d853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x20220438861) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1111c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15229c52889) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b5)) (leaf 0x1762b45582b)) (.fork (leaf 0x2a03403805109c13024010) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12620c09803)) (.fork (leaf 0x1be27c4d81f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23746689d)) (.fork (leaf 0xf61cc3585b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3945686d)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b23544a855)) (.fork (leaf 0x1da1b42682d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629451883) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1642a853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742d855) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xf617c2e85b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6384f)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107147) (leaf 0x5602c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f821) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda19426845)) (.fork (leaf 0x1171a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615429813) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1962ac45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1822e45a899)) (.fork (leaf 0xf21642a819) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x104a07) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a228448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822c456831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a869) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba344668c5)) (.fork (leaf 0xea19422825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e4748b9)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10e1e9)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f821) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61742d81b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718c3)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a452889) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18ff1862e)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a214426811) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x117195) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf617c2d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x15224444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467851)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a3144684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x202304588a1)) (.fork (leaf 0xba1542681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e821) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x108153) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xea1a432825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635469893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x104159) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43683d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x4e01c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16626c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b452825) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x63e)) (leaf 0x1da2b45582d)) (.fork (leaf 0x1a616c2a853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19623445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x19222424809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642a849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee19c31847) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x107145) (leaf 0x2023f470881)) (.fork (leaf 0x17a2844e895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1181ef)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c436869) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(finish h)⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622b454831)) (.fork (leaf 0xea1742a845) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43b869) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b432845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x112a23)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742d84d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44680d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf61742d81b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023846c8a1)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x72064)) (.fork (leaf 0x14227c4d897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619c32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba16c2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b9)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x10c151) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d432855) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234466891)) (.fork (leaf 0x102169) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1a433863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17a2744d895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a631461883)) (.fork (leaf 0xfa1742681d) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3345686d)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1aa3144a855)) (.fork (leaf 0x10216d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x620bc1682b)) (.fork (leaf 0x1c629451883) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(bitC h 39 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1a432825) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec598ab)) (.fork (leaf 0xba16c2984b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be35c6785f)) (.fork (leaf 0x2022043e861) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1111a7) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2b45282d)) (.fork (leaf 0xe616c29813) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822f45d89d)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0xf61ac3182b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda1341680d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1722d454839)) (.fork (leaf 0x1b21642a819) (leaf 0xb8569236))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43d86d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5)) (.fork (leaf 0x17a2744a88d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434859) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346284d)) (.fork (leaf 0x1ca19422825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x118a2f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e899) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1762cc5589b)) (.fork (leaf 0xf617c2d853) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e639471863)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a433829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae33c63847)) (.fork (leaf 0xd619431843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd219c32863)) (.fork (leaf 0x1722c454889) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27bc15689f488cb063c2ac446383060a62230c22705b907fe0ff8b6c889f216421dc98112f60be220dc6af1302254220cc509081f18b42f7440393fe100a204c4b9093e101620e841f05c1100e50182f8880318b41ffc09f051d0fee097813105e50fe65f2885687eb266c4cf82e687e70a645e6829487e30dac1f7c41508220b821b5c38f06d50f4e1f083e705e50f468039016867f0cfc73143cf867e39821e6c33f1cbd0f1619f8e5c87870cfc72d4111822235ea1e0c1111af10efe0888d76877b04446ba43bb822235ca195c32b1ad90ede1958d6a876b0cac6b443a58656359a1cfc32b1ac90cce1998d4e87270ccc6a643918666352a1c3c3331a910e0e1998d4687030d4c673437f86a633921bec35319c50dee1a98ce086f3066c6624343868632d21bbc34319650d161a28ca686df0d146524337992e0dbc19b8c8886eb0dbc642436796c60d9a1a6cb5f06990d2e5af834a82ef2d7c0bb40a396c6028a02acb6300a90dce4778b7686e30e242d6436b8962127a01ecb67007a03c21a3c7b50f6e2e1a1a0c12516d10cfe72b80011cb107ee0fd8b6c86731c445ba43339a860c5c6a2432b9ac2358c0c8c19116d90ca66a88bc71aa50c9e6be8d7f037f06fc5b641119ade0c6c6b840ff9a2e03fc68c400b801634a468b8d19064e002c19e83531a52044466b8ce719f2002c6958d0f1a050c9e6758bbb19d9044668c8d17199a2ebc667400b86e204441a98ce9067a336c1a38ccb068632ec195832906660ce419f8327001640548098c4a8017002c62c4327864e319a19fc33f18e10ce619c8c7e86670ccc64743298652327a195c341195904461a9833d03360d0c1a28cfd19fe33ac6768ce719ae33646668ccf198e32d46538111066e0cac6438c89190631dc0ce8c748223325c6488c9302220daa1b8cd131a050dbe1b78c7305fe31d21b7c32b18ed0dae3c28b6886a7337418c8cde867b066c1a38cc883370d4c1b5833d066e0cac64c8c9b1926321c6448c8318ee066c63a436b868a32a21a9c343196d0d1e1a38345068232aa1a3c34319710d16650800319450d0e657830919610d06194833d19390ca6199832919190cce19c833318f90ce619f833918dd0cfe19f83412026404462443418016315a19fc32718c90cf6194833719150ca6199832918f50cce19c833318d90ce619c833d2022403c623433d8016315219cc32718c50cde194832b18f10ca6199832918d50cce1998337201e403462243378016314a199c32718c10cae1948c6906560ccc805900918810cce0058c4e86570c9c62e432986520cac806900b18850cae0058c508653317c193cb6318b5002e5af8c4c80130024606800a864b0024605800a86470024604800a86430024603800a863b00245fe800a800f00245f3800a800b00145cb8006863700145ca8006863300145c98006800700145c88006800300045c78002862f00045c68002861300045c5800285ff00045c4800285f32d945b08b8285e72d8c5af8b8085cf2d845b28b7e85c32d7c5b18b7c859f2cec00542cd95c2002a165cadf00150b2656e800a858f2b6c00542c595b2002a161c913000d0b064888006857b243c00342bb921a001a15bc90b000d0ace4838006855b241400342a79206001a143c8c500150a0e461800a84d7200c00342699002001a12fc7ff000d096e3fe800684ab1fe400342538fee001a128c7f5000d092e3e68002848f1c7c00342458e3a001a11fc71b000d08ce38c800684631c5c00341f78e2a001a0fac713000d07ce373800283c71b8c00141dd8dba001a0ecc6db000d075636c8006839f1b5c00341cb8daa001a0e3c6d3000d06ee3688006836f1b3c00341b38d9a001a0d2c6cb000d068e34d800283431a5c001419f8d2a000a0cec6930005066e34880028333001c3478004832f001c3468004832b001c34580048327001c343800482ff001c342800482f3000c341800082eb000c340800082e3000c33e800082df000c33d800082db000c33c800082d3002433b800a82cf0024339800a82c70024338800a82bb0024337800a82b719ac00441598cca00220abc6610011055632f80088287197400441418c7e002209fc63d001104f631d8008827718e400441398bb6002208ec5d90011046e2eb8008822f13c4004411589d60022085c4e7001103b61c0800481d70dfc00240e986f60012073c379000903861bb800481bf0dd400240dd86e6001206dc371000903661b78004817f0cac00040bd864e000205dc325000102e61918000816f0c8400040b583460012059c1a1000902c60cf8004815f067400240ad83360012055c1990009029e0cb800481330654002409783260012042c157000101fe05f800480fb02f4002407b8176001203cc0b9000901de05b800480eb02d4002407381660012037c0b1000901b6057800480d702b4002406980fe0002033c07b0001019603b800080c701d4000406180de001202fc06b00090176033800480af0194002404180c6001201fc061000900c602f8004805301740024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xae17f802a840308045b645df8642177a0fec1fd16d907b60f68b6a80e3000c03845ab8b562de2342c5a916f1169e2d38b788d0706445b287ec8d030c5c3ea431f800e0c7a2d6c5ad16f119fe5518b768cfb2a945bb467b90562daa33cc82516d519de4168b6a8ceb209c5b54673954e2dda338c325169919be4fa8b748cd727bc5ba466796122dea332cb0d16f5198e5828b7a8cc322545b7465f953a2dda32ecb0f16f519365858b7a8c832c1c5bd412382462da2090c12116d117c62f88b7a8c7f0b645b742db85b62dba31ec79d16d118ee18486ea8c731e845b446378f2e2da230ec79f16d1186e3cc8b688c33225c5b746158f362da2302c89116dd15de4468b6e8ae3002433643918ae215dc5c2434596ee2b1c2b4853e807700ec35b8b6a81970e440658d371a7234bc6968d0316ce04dc68b8d1d1a0e0d141becceb01a633b2065c37d1a2e18145b38d031a0e0d1467580cb19d91846113830505bd183e78e852b1e3d07960f28b6a81af035c06a82e08c1b12fc51b84a089872db40dc818903f512b62568b7680c329ac48c89768083018402084c2824f049c5b4460996f216ac5f985a88b93172464a437d86fa34822dcc5b91fb5181e2dc8fd88c0b0df46914327864e33022d0c5a119a118065b988e914a227522fecb73097e23a44ee43e99d920fa47654593861210542c945f99e3a281478f45f587de12d425245ef800a0bca2f2ce3d060e38ea2f0ce0f1bda37d22eecec913063b2a2edc49d176a129a2eccb6701e22ec407745d79142223a2e7c18f0ac1172e20285fa80a7014c3628b688b472de428684708b1310ec2c482f88407080c5b644ef8dee1be45b98b67096a03c2238c5ab17de168a207ca0113fa2e1a1fbc99d13420f562078b7a86ff2d9c07c8b9b01e90de614d829686a712ac26884a6867b06b42d743138d4e2532183c307067a0c4c5b6433d917a2da2183c30716dd0cce2778b7a865705cc29b41c7838e07644a5432988b228145b9419b85fe1a720b9c17308e22daa088c3dd07aa127207fcb750ac2156406f88ff06cd03f676483f71d95002e19485cb02220cac1a18d5f06660dfc1bc800b03360cf41a98d3f1a5a35046758d0301fa33ac6968cbd01c62d9a07eccc519b203fc6768ceb1a5e34b46668ccf01fa1ddc5b440ff99ce33546728cfb1a1e03fc692437986f233d46818d0a86ff340c1bf8d0f1a4e002c6a045cb836a3622194cd9d1b36172c6c583291b19172e1a18d5b076e0f041c9c1b51b0d0d0e1c985cb06fa349c1a1837f1a21172e69e837d1a42345c68c8d3b1a5e2f04696437d8686342c6814345866e33c21a1c33706f233da19bc37d0b96173c1a183450b920cda2e7c3271985172e2d08cd28b9317245b48c910d8a324a2e4cc9100a6324a2e3ce49000e392a2e2ce83000a3a122dece91123a3a4a278c4f116d23d3426e8f4e89e33d342788f4e8b772ddc7d78ac91f5916e65bb8fd70ad23f522dbcff7064a3fe21c0cfff001240021bfc37919f60e042d0833d19ad0de61bf85b7064e0de22dbc5a119a90c9e65e8b67012a32fa0dacd7d036a35f41938b6f101635fa0dacb6b1afe06d45bc45b196ea39d447f8e768b4b061410482028b4333340508cce8b3b3b0c76b8ed91d923b2c75e8bf51d69164e04580808b170be418c82f28b13238c4aa4587949a291c5c345859f2215d47c945838ade216c26a458193a62dca2b7c85d10c210ea1b8c37116f115b62b48b768ad720a45b541bf837e202c5b74569964618345bd4567845208ac17045658b6616fc5c2427d975609f20f5cb6b035a2dac0b5820903d5155e14e816b04fd155630982a104f5154617b80f48a9b08ac040454b81922da2029c05316d9145628b851505c115262da85c11709151e2788b688a8b26344cb82f88a872dcc4748a3713462c7c2a041f796d21e6c0fb87968a8327545b9453f953e2dda29ec29d052d02661478295013214ee14f82f28a73024c078453784f22e9413e45359de226fc7794533907a20e45c34531907621045c3452f96de201c427888e8a5b247c173452b942a283c17c452997960802293c9f316e914966dc8dce854738041518e028a4729b45ba450194d628ba013c02500ba009c280452193f230744f9412982522da228fcb790a121462125c9dd16e5078e0f1824b05cd14765bc85090a310b5616a8b6e8a37201c3ed87d48a33168c5bc450783ea08cc3ce45059f7e0c847e0450397c20b52280cb6d031e0802095c12b16d104965b48bad024913fe5848c2d161d0ce62508bf709390286050833916d113f67768f0289f73d6418e8f5a89eb3f8427a44f991d22dda27bc5090bdd0c8e1918fea89eb0c8c7f444f194e62dd2277c5f917be17ba160c2bb0582252a276c8ed16ed13ae2758b6a856f08fc15b82f889d709a412d8824856f0adc15e894a89d323e44fb44e78c1617d215bc23f056d13964a68c3712950c8e7f283231fcd138e428884f05cd137e4d884de89c32244616889689bf26bc1734205840a2db226ac97d12fe2e1a265cb3116662e1a15bc2b705f113265ba89f7187a27c2261c18f040d12ee5638b76895b23a458f8a9e85af0b5c5b74481984e1f6c173891711be2532169c2d316dd11ee5c283230c8111c63f38b7685bb0b745b7446985f210ec47c897688cf2db40c781fa855b) (ReplayFast.packedGroup 6 0x1f941a2476996e62cbc3004767819a033c170476583aa19e214ac29317960a523b1c24304821c423b0c72904051d7e3f18ab70cbd1d765b38033029e03ca3adc0a1020a18da3acc1ad0a31054e0a9815117091d5e2bb8c2b0d350b7e18182de8eab202440382e68ea71a9c0cd4751805a14e23a7c2e10ace069a3a6c18b0d11069e0b281a70d110aee33e82bb0a7d1d2e46f86ac8e9306f40d68b6b114206fc30c471981a21c623a1c05d00be03da3a0c2e10ace057a39ac7090a8d1cce287850916ee1cc659086408bc72db439484668ad3178c2b4472f860e0c0c34d403796d6083401b81e68a532db429481fe8e5b182c2b4c5690c811cae1c780cf0e2914e65b382ef0a711ca617e830d17091c9e45c889d09c11c9619a832c8e4700b406781ab00551c86121824105c11c7e18383030aed1c7645c889b0d350bee17482fb0d35144e0c486888a23144c28882e08e37082410682f28e330c0c17481a905bd1c5e04386688ad315a45bb4715805e070401547138e6e18ea266c4cd14a22dca388c3a107460b82385ca7b14fa0b9a383ca7b0e0b23ec356470396e628dc2a0470196ce03e45d380f28d972d9c0a486c9811e1a72363cef71e251b1677b8f0c8cb73b3c772465986ee3ae231acea51d71171e7528ebe8b7b171c2de45e59c0e386a2ebce071c4117562c58df08b9337746f845c59bba37da1ddc3bb1b9d06d60da8daa8b7736446d545b9836a36922d8cd911b490f0e1d285e51da10e961bb85c51d750dde2d88377074a0f0c73645b18b623a9a1bbc5b906ee1b2c71945b98b6e1b2470e45b78b421b1c70445a18b161b146f9458b8b1617246ef458b877616ec6e843bb873e0eec6dd439f836a0e7c6d341b5870606d46c94407837a2dbc0d681c30bae2daa1fec407130a262c1fe858a8a370c5c53e884f0a35164659b87ee862b2d2455d417b862a05ea02dc31500b510362ea840c86af17541ab40598baa01621aac63506a9163e32d859086df19642c743518cb20d42112c65904490cde19b8d1d06de16dc69a4383866e0e0c2d08d1e8a0b14142dc44fb89f616e237ecf8f1f3d1bee7c68f9e8df33e3c7ce46f59f1a3e72379cf6f1f011bc67b78f7e8ddb3cf41e646eb9e363cba374cf191e5d1b9e78d8f2c8dcb3c6479646e39dda3c12370ceef1e051b7e7628eda8dbb3b1c76d46db9d8e3b7236cc3bf1d610cfe713833e8daf38a419f46d59bfa3842369cdff1c251b466eb8de88017002c6e346cf8016371219bc6cf066e33ca367ccef1a110e067f7838087833fb41c043b79fde3fca1c9cfed1fe5032e0658dae86eb032c6d6400b8196002c6d8434386ea3652065c6cf07260f041db80cb06863572367c3751b311b361ba8d9687033fc41c043239fc60c8a2dccfd10b71181e7e686068a0b3eac28244fb9f5214121e7cfa5079d0f367a583cc878b3d241e244f19e8e13ec2788f5289f713ec7af45e59d6e17162d88ea2877f39cc1df43bd9ce20ef21dace6f076916f673583a48b630f0c2de85c51cd216c473c45c58b8a3a1a2dec5bd1d290cfe71c833e870f38dc1c3437b9c6a0dea2e3ce3106ed0f0e36583c30b8e38bc2f28e3e8b8f171c72646cb9c321b2670286c79bde1b166ed85c99b9a16ee6db83bb9b460e7e0da8d8e870734cc1b741b58b6e06d41dd839f1aaa34c41c141b5836a36022dbcd1b0b4333bc682432799060c9a1e8cc81064d0e061e883810b6e3ff21c0c38120090f461e885a10b6e3fea2d0c381200514162828fbd0b763ed2282c5051f8d0f3e1e78fbb0b763eca1e7c5051f890f361e684f11ead0f3627d8f62878b0f142788f54878b13ec7b043bf877e0f142d88e80878b171474743bf8b7a3a721dec3bd077e16c473f43bf8b8a3a321dec5bd1d350ed61da83bd0b6239f21dec5c51d150ed62de8e98874b0e941da85b11cf50ed62e28e88874b16f474b433f867e0e942f28e46874b171c72a4387879e0e1c2f28e44870f171c729437b879a0dec2f28e4286f7171c7284377878a0ddc2f28e4086ef171c727437586ea0efc0658d5907690dd60da8d8486df0dbc1de83a5070e355a1b7c1b51b050c9e1bd85a1064e0ddc1b783750b911aee01d8b668d7329f43ee884b0d011ade5378b748a9b0c2404f854c82bf0c5c0dc818902bd17f625a85fc8d6b12d45b98b1f0bf9151e18486f10dd5020618480870101137635a84dd0a8d1ad650d84a28cdb0c24061809f010109f614e816b04fa155a334c3090a9914f60c1853c8bef29945378a6d0a96129225bcb3508c911865b782e508c110665bd8b2114f62c1a192c41916f50b662388b788013002426b86490cd90b565b782d517aa0b620f4c4b7064a16fc322866883cf2dac0f38bc303d117ce5bd85f717f617ca092c1250251141e2838b68855b0ab45ba44e189c22dba060c31901811ace2fb8b7a8d6320bc5b54445888a2dca356c00111ad1aae5508b768d4b001448a46a3864a19a234ec0f516cd1a6e4498b6e8d33223c5b7469793ee2dd234ac9f116e91a4e4fc8b748d23275c5b940a38142028a196c00106591a3e4ec8b728d1b000c36f468b863a29e2344c31702bd110e2218b72888f111c5b9444988922dca226c44d16e513ce18e84f28897112c5b9468786120202077c0ef16cd03e607c8b6681e303c45b340f381e62d9a07bc0f716cd))) (q (ReplayFast.packedGroup 6 0x3e4a475cdb3044236d2473c07900fe09ea03ac07500f609ea04cc02100320c1404c48e384d20be23e4c021003e006429d87c891bb3c7422f8f1e905b008400f814f16cd1fee7b88f771f161bf427d83230ff613d4303882d079d236e1ed8eb491b33b245fa8eca8a5b248429648d796d229ac31b485990b22d9a46acdf51c150e0e5b38d0307051e76438879c8b4b16945b641ef806608340f747c987f61f2229dc29d0a75234e5b3803905de03ba468c4130c1617ea467c55901be15823a8cb67096a2d9c0678750919b2ddc3f0853e8be72dec316822d0be5232e4d489ad05cd0e1619a83850fe904ce099813507220fea464c57b17092176700885d1c05030e06180c505c1231e7948f991e723e241e288c590e23dea2a1c0930a85230e3a3874505cd1c0e04980950e05048e0908bb102451d360dc874c918305cc32f444796e611345d38446917f01441a0431d863a2e1a45bc17102da22dc5b748b5916a2dda024c0490249025604a8b6683cb2dac2e181e4917b1fe400182f2916f22843aa8698912b22545b648b58d56309c33941e580720792459c035103522c602381fc915f29ec45348ad852e2eb414948ab96da08045d08202914f247c3a548a391fa156244fc1bf0d09226617b8276912f22ac077803516cd10f65bb82e70e1610f244ac04711270c2c0fd42058d360c1c10247cd8e7e1f345b3489181221122447ced30bb90af625a84170f11073e4aa81cf057a0be2446cb7b0c662dd44d5864c911703c403a80f291131fdc2d340ad84ee02b413d4887826604d45c2418182c206043444383866e0e0c09b8d1690fb0fbc3d147538e762024361875290f72db40c2820904011ff6385874a8f7f13b432786ac8f2f3edc7c586fd105a1e5a1a1c7fd1b422db45b58d8d04220d0c6d48dbc8ddb3edc3cb46cd8f7e1bb2278c7bf09e116f63fe86cc86ef1f042de43278ffa1f0419383771d7d0ed63e083b48b6f1ff419385b71c410ef63e083bc8db31f0436c43758ffa0dd243ac7fd068506d619387fd0369032e3fe80ca874b1ff43e083270749196619387fd0f8219622eac7fd064e17522d0c7fd064e16821e1c3270ffa1f041e18ee48b730c9c3fe85b88fff0c9c3fe85b71c350eee3fe832707750e7e3fe8327073d0e0e3fe832707050cde3fe8327066d162e3fe83270b1637da368c00b0da113ee7db84fa8a0b3edc28243cf9f6e0f3a379c7ff0de51bc63ff86f0878b1efc1e243cd8f7e3cfc1e648738ffe3daa438c7ff1ed921ae31884db061e19242b84863831a1a22230cb6f060a1182430c18f052d0b6e5b782db177a0b7242fc2a31c192176431885f05f1216e1f184f31709216607b8b990d391a3e3488c2f0d1d21564d289a705cd214e5b586b1184e15aa1fecec907fa3b2a426cb7903821462425cb670972210e01780f086cb0d94349437d86fa2d9a420c1730fca09fa41bc147028a1592418c70b054e0b9a417cb6f037a0c0c16d482d9f363e0c7c3482b9f221fe47c9482996de0c14063863e904f0c9c3fe8da107750f9617780f087c70f8c1f28b84904b29945174823812602542a0481b96ce03cc5d280f68f9f1f3c5ba481996f2170c0d68684902f023414f827e902b2db41818811831e080a407cb6f0c0a198439d84e290170fa475e8e9f1d5120166d9821110762daa401c3230c0e13d43fd46cf8d6e137425380cd0e21193e48b891b05cd0b5606882e50c9e0b52153cb77163e238429f400b8ffa1b3c4018d9f10020a9c005480386ea002a400c2111b151ffe5bc8f650a1e3d9a3fecd5102e6354a193c32716cd1efe3df8b668ff73fd41c042a78686032a022c2a7057a1a5a013c045004e00aa3fccab7156a0be23afc75f16ed04de69781371a5910f646f853e886f10f421b869c8efb00b401541b38c7a06cc31b42b385661df2021c027008600aa3fbcac916ed1fd61b0832c8fe703b422f82f28fe314cc34647af8f621ebc5c347a188761e8417c47b78f6e25521f6c3ed05e51fbe3138b848fdb18b42fd47ab81361eaa3f5c56d0102021c140827a85a72dbc18182d28fd308cc0fa861a8fcf36cc10f8db48fbf36842d843379a060cda1e8c03b01e10c9e1e8803b064d1f667548ebc8faf36cc41b8db48fab3e4455b8f928fa71a7402b80f0842336cc1088db48a4314845ba47d196d61f7c41b86768f9f280c386866e86e73ddc7c3434f96e60dcc5af834e8f9b04c45b447cb82960bca11fc24b047e150211ec8dd0d5908ee11d823d05c11f2604e80c08f8f25cc61a89748f8b1b044b947c3808e07f23e0ce6509da399a3dfcf41099a3d0a3dbcc1312a5053e6978d2d0292053c17946818d020b9a3dac1bf16d51eb678a8f288f57020c34347a996f20e6c3b642d3837a0b4a3d3c04f0e450d8e1b1832c8f4b10ec17c88f912f11e8e25a849e8f4323944a841cb8cea072c33b479f958e106a3cecf7b0f373e247cc479989b2176a194c32905e51e5e27d83cf0646181c1c984f507811e4e0dd81d90c351e2e01d84e48f13128c5f8849e8f0f37846fa4785907e19e23c0c94f185e25423bfc7e50cbd1df616186968ef72dd420182f911f21a4a3bbc53f04b619ca3bac6af129e07742b546398c72307430a477391d2073e4a681cf12a91db63b68b788ee31c3c31d476f96f206f428c476d837a14623b5cb7711d2) (q (ReplayFast.packedGroup 6 0xbd4267898e8c23031c17286108e4f0b9c32dc70f0e4d196632c83a50cb61ace1f48e9e8c4b18942ff86b2947718d432d4a398d4e19d251aca030d1d048e0918b6892232dec592891094630fec0924a299c020aac7014a25813a0bca4bfcb7514da25fa510c307052d2876394896d05311c16470870493f30aac17949f785360a624f9c16512bd26564708706930b18cc316865c92cb0c6417c48278cb2196a303c98505f113d630384f48dc327dc4fc86e08f2f27e41df879713290cfe4fb89f9067d1fee4fc87fa86fb27cc1be88268ddb27e4376465b93ee196a193c9f306fa259419345b786fa27cc2db46e393ee1b8a27ec9f709f906d61be81b48cb30df44f986588bab0df44f985d48b430df44f985a08b730df42dc47ff86fa27cc3ff43bb86fa27cc1dd433786fa0cda292c9f30a49162e4f9837d0b151b464f986d0801727cc0058dd71bd50c8e4fc832289eb27e427a4a1993ee3ba250bc9f31ba9200e4f98dd28b0727dc775444f8b06113c26a43c3893e2ee425343a593e627dc1be83a50cb623641e1471993f21414401423b84761c62508c82f06321fe2506cb1f01262dca504c7dd10e1175e2eb837a940f2dec590891092d3193461f8968938b23a44e249fb96f6268c49348d991b23ad24fccfdd0c663f7a4fbcedf13ee3b7c5ba89a11dc127de5b984171dc127d66fd85e085070a0c3a48b6c93e737241178dca90bf37b46fc885e93e31adc2ed49dd918a3e22492c923124a0b9a13ec27d13b927be2f2837693bf00d41e349dd8a760bcc048827e93b737641518de111a9276617788168caf12945f984a285a708bc6168b6f0cae0b4a4ebc99d16e927565b7865305a5274e6978d2d0f7a1eec5c349d189b2032425049cf89b20324252439f86fa2da468c8137073d232e3fb85a68d5b0b9c46586ac939b14ec14c438386fa0e0a4cbcde31bea265a4e4c90b1d81271e25a80c909451d763ae82f285630f4c15883e2893b2dcc250849d14a224dc12549c596e628dc12549c38b86169a4e0c88702a618524dfc09501261a424ddc40313ca27a40d949b982e614fa4dbc1b9038210124a7c4d1095e12822f9cb7b0a1217ca226c37b1c16387a1c3c0b105e50b6e11382da80f3111403c844c86f725941bd433f92ca1b4c6fd833f1c1a1b6471186df070e13f448586e51d821b3476b86f51dd6253c376437792ca0dda4dac965070d1b5e4b286d69367259419f43a592ca0e9232cc9650cb10f0e4b283c2935b131c5b949a980a607ea3cecb7b164a267433346e19d523b0c2ce86db1dd61b8477f86e51e2a1b3479486f512121e7437649a78bf23c22417c57d0afe0bca287c50f16f10b4e5b7882f17660b4a4d2cdb3107e36d24c5cec913163b2a4cbc2a31c1526567b88f76917b15fc45e48e38396238c33b498f8c061a8a4c6c9c7138614fa4c4c017002210121f6cb75140607d433740fd9d923b2c07e83ec930f2de44798bd30a3d1ac63588c130ced25fe3e7877a92f322744548b86917b15f445e49758e1e18da3e4c08d0f91026604e809892e3063c2ac496d85420a6c5c248f5813a23d24b5c29d030e22b22a2cec90a8a3b2a478cb67025e23c24b4cb7b126e198a4b3cb6d060606f423349659c5a0bdc71540cb819636846d446818e161a024b1c56d163e11224b0c7b30f720be24afc2290a1a218a4aec09305de256613b8bdb04e9255e06c80dd0895254e07680e9089521261ae832c89ef211c4248b7b0c5a104c32584f688cb18b423248f38a1216b2355cb770d5630c433e48e78e6e1cec173420f841e082c5c2469596ea19ac61c869480eb01d447388f3018100c6018805f03f9253e77f8f990a073c547c48f2912122312174cb6f01a20ba416bcb6f0a060b5a4a4cf251e4e17e478486c4928b2c7c5bb48ff91fe2dd249bc9b316e924ce5b9844b17561132498c6170d451ea65bc86530f511b4e3698ded1bf121c65bb8b210a7d1f0651b89a3145d194627086050ca22dea379c56d163e17ca378cec91d9626521e6c3cd0de50ed61e686f086f70dec1da437586ea3702065c0cb1b851bce43886f2877f21c47be43bd877a1f041df8eb2925b0ef4757490b877a3ab21e2cf3b07890bde17b8b668a23005428847fd82ea1ff2418c83116ed0b7e32982e501a206f416f488d8c5a2232354c63310c10f965b386a70d520f945b54845837e14723acc75916f11c7638e8b6e8e0f26bc3834727908a1bdc38947158e4e2dba1cac3950e29173e31685ce8c3f15b430f43998732242a0d5c04d035522be4da88ae91933e447c9858511911d36286874c8d1f1a3c5b947578eae2dba06dc0db01d6156a495c8450e121bbc389434b89da0d2a1a4c4ed16be0d22402c8051b6916ee2de85ba8d931b245b3412796d20274093492994da2da2493cb250c99245628589138a1a0b82488c8470c8117c65bd85150be1243e28a832c921b2c7c5bd490b8a161fd2484cf390789241e027802a920b2d9c01780f68a2314443fa490382b62e12480c6bb01ed23f64ce8b7a91ef1364254477d8442086c5c240d381a62d9a094cb69024e2e8409446cd8d9a1bc20d5c0c503561df246ec8dd16ea17e45b948f596d2049c5d1812a91e701ac037827a91e32d9c046837e869b13b41a648739e4a13c64398f3509e123be01080190a76027414a48ed955e) (ReplayFast.packedGroup 6 0x28e41fa4a879f223e4c4158ab3150e1abc345867a96bf063c2af4b25964a108a5aec99312952d6e17983d300960f7a5acc767097212a25abc30b08cd2d5647f84648e4f1fdc2d643f587ea1c9a582c1c116092d4e3fb86848f6f0f7c48c89830f6d029e05380b311552d461d683b310350ad615c82b505e52d3e2b98b4e827304e45a7c5790add2d363ef8b4b900229da5a4c13509e52d1e7d083ce967f14ec2314b3d842e07f2299c5330ad523b64768f908f330e6c3cc45eb8bd602e420f85090c960e6c584434b86960d441b445eb8a1217ac325862d06652cee26b84a0967325e42b54b358f26252a03ac08d00e915067d085190dc206b459a8a4a83c714fc0f18540966f039c29d4b3593b6362c3ef44618fbe379442f89db08c105de5bb8ac7166a173417a80ad02ee09da59ac2ef03b609da596c05300a218da4e1c1ad13852cae17b80f09653100c593c6af12952c961a88424964718b458ec18f051d2c5e2018b0f8fc2197a430c62d10c123566f088d514950cf62e1833c899f16fc26747df8b761f7c4014a9196d203845484a3196d203845184b0d91fe19aa070c0d901c20f7a47acb69025e23d2565cacb0b592c2e0df8518961321345828518960f063c14b8467009614ea547cb69038206e417080d7151d06665bb819503321f84471865e960b06e41704b018ece1e223fec04f0e5510e62768439075a08fa2f5c39b0c961ff42f589b70a312bfe38a840e95f30c7c468c21304320bca3fec22d0c960e6c284862d031e1fb4468860316ee2b1c3fe87590762173c2ac88cf023602dc1a5883d8b9a0d542e9468b907a14cc0ea81dd081e1a2a577c84711421c02576c99d16e9049e5b4812f024d1c0634c8c230cc11606705899a81f319545bc40f396ce03244438b8505da03e40798701012a12fc2c04acf92162b3a4fdcb7b168a27ea1cfcb671a060e7a575ced70b0526ce474894c83cb2dac17781e492b724644ad89548daf3ad42ee8a3a8a8b12e41e144a3895e134c25140fd81fa0c642a244b19ee226d478a86e90d9a26ca1cbc3ef09610e061cb86d686470c8c1c04ae78cde30d42934501968a1402463cf17118d27ce11683a313e61c42572c22d11a128d632787068dff2cbc37f40e381c613ca4fcc5c313f10b8e6f682e293f300e44fc46ff8dfe28d211fc23f039e092a280c73f0a0123de79283c485b72dbc18182da85d3032447b41b196de06c41744ae3925a3b02570c03303cd2b7e11685170a2a27ce202866c835f06bc4f948f184860c921e0c0d30e7e23c45b4439387260f0256ec8b90c6d2b6e69789611a592b667c1833e95af0cdc2d84acf9d822b2676b89b4958b3c1c36244b189620f0a561c307051d2b0620283d489cf104c2734a839d823b5c2c186e515052afe01c84b901e12aee69781531a592a0e75e89b514e63c545414aa79d3e2a923b4c0f901e61c0404a8768950b37646f085c515091a2e2c3868a954b171c2ee8a7295471d1454d4aa182920bca53acdd90b420a8c4f74401848610021f1ca030d2d0ac60c688ac855f0ac415783e288030c2c2004a459f2222f47c949b39df629d21dfc3bf0ff51b5e20e87f4877b1b5c1de46e393660ef236cc6d70db10ede4d986d886470c8c1db439386460e4a2c1c5830dc5285e2c18f00936b160c77f437586ea285a065c0cb142d266e71289b4900736fc401449d86721272494ca370d6e29442518b67019224a207ac2f701e9218e114886292d329145b9470593361c12312c62516f523ce4b48b7a8ffb23cc5bc44f98b861fdc27c84e48a23004428847bf82ea05e43df475382e21ff216fc22705bd15a628785688bcb246c3a9405580a601520bbc17302ed0d9e47f836686ef17941bb4a9f896a1da254ec413138d2a6e51b88248adf2da4443856f17092a666f6885f132e11867118e1f136a1182024cb6902620122336c0870cd900166978d2d000a053a54bc4d109492a567948f071e292a4e1ad832c95230fec1a04a8f813e0482045c08b0a991ffe3ff837694eb3ca47888a748b6f37b44cb437b9e0e3c42171c5b706f50b6e5b782e305b51e6e37a879a86c70d8c34a4a6f8a4a17122f2c5d5054617921a1c3431005286676a8a1893f312e41e34143828604fc5c2498b9a5e34b4537814e8bdf262c1bb4005800a25820f6c1ed02e614fa154ce011c060aa44fc42ab9c02380c42e82ab055217ba546c3bf1f11262e4c885e48c0f3b24765898b0c0d299e6c68b6b16da36841088a66911f28644474a8b805a2d9a544cebd14e515de06980d10aed2a161518e0a85a3034c168857686f30bf41bc4a839e523bec4848f11079a2a06439879694ff388c4da4a799f2220bc7c94a779b7a200a431c16510c529d64848f25118a13c43fd4a739da62862537c31b12c1299e2d88524847308dc11c82e094c70bf418f446192160dec37040c796de031c2304a5f97b60a42529ced70dca160c3668eff0dea3c545294a5d84f22f0c13d4a5b8a4a378a4c8c5250b911bc67648ecb0de226445c34a599d563af252bcf1114ab3b4c50c8efa94a7231c3764a4f9e2221ca525ce1f06f529262928de31be91e6e3cd86ec948b23a458f823e94833e445088f92818b01340628394947b239c17386c303351f2e0a287ca931f1cdc39a456f86020d02227c56f089d00be017802a899f)))) (q (q (ReplayFast.packedGroup 6 0x10b425241ef831e0bbc4ec855703de0bcc417879381b2156a3a5cf8316ea17e47838ea90b3a3b0c36d85830dca1b3437a84fb064613d41e78f991f1223144848f291e2a26d477883d9087e156c195857512d905de0bb8b668e6b14b43e0472793963bc2338cb7b108e249a2b7c2150427084c5c2444189e2295c79243558ece12920bbc00901f217ac5bd8b75133a13b45bb8ac702ee28dc189867116d20144185867b09da2ddc5638a370626063c1a78b7b163e2674326888d088212dc2b08685040e02dc0aa811b03a60d320bbc009031e1914324856f0012194c2f58b7b16ea267407c8b77163e1914276817714a2291c5268355031e1c9c25b863316622ccc57a88ff0ac222d4557858712f222e43df880e8e4f002432985eb16f62dd44ce80f916ee2c7c322817714a2291c526835510a219742f2870a8adf2da4028830b019213640928a91026a2d3c5af8561016e15ba33dc85109c61c2c4ad88a6869b20f41a646718bd603e41a78b7b163e267439f8a690f82247c271864d111a110438f84b708ce2c1c05b8b648adf189c547856f042a081a2e9c2690cf50d560c7834f16ee2b1c5bd84ed0e02190432682f7113a29ec53e84b70c66132c47380b70ac20c84557871f069a197c1aa881f0ba6173434281c103722c142b38767010e1aa43e9853a82ef13b42f58b75001203e45bb86490c8a194c5bd812d045e211c42881770bca1c2a21cc1c713261854538840e869f03a406c8b5e82ef063c5bd899d09da2ddc58f8823158e22d429f865d130a05cc25b88cf06f215840af80b7069a15d42bd876706ae2e1431084d1095e129421689690c3e22f414f8278825b2ddc5638b7b163e2dd44ce87010c82193453d8a7d0c66063c473856109ca03965bb8ac70d5e1a9c40e82e70cbe1cd43fc400980122d9a070cb41163619c2004c5eb16ea00243b684390bd61c9c5bb40098bd62dec5ba899d0e9617ac5bd8b75133a13b4004805106161e644e884d90192038405c842d069e0d442128423013e04b41fd831b02f500262f580e5001202ec2878d17066e2dec5ba899d09da2ddc59a8b1f158e08bc32e88cd0c66063c28687670b3205dc1a485db0c1a12741a889e913ca100c21286af0846252c0338ac30f251d2e5b4805106161e6426c80e1024602e4216834f013e2c9221cc5eb16f62d144ce850f01762da41858051146e13b45bb8b1f158e19044668985031e1434117884f10a214f414780c30a5a28c4081894d08721aec40d472789da28dc393831316f62d144ce8b1f031e1464220884f10a2138c296870b0e962614451431392420c4a3b6cb7b168a2dd44ce873f14d21f04490891f09c61db428786008edb2dd428c844116ed18064a2864088832dec4ce8b1f0c82193438584b706120d6605b8b0482f729445bd899d16ee2c7c56385fd12d210ec594415789a2253c2ed80b90ecd002639380e516ea17ac5bd8b770a3216b40d681b9001208bc4238851088212dc31980b701b22c241a6818f010e0d641aa856102f6174c08d81570b9911062f58b7b16ee2c7c5ba899d0cba179438540098a3206e442685ad0eda17ac5bd8b1f133a1904326870114f629f425b863305ee239c0c780b701b21c7c2b08b090ace1d9c35480090236021c4a7853b12da056625e87d281cb17ac5bd82d3166a17ac68b83370b7a032c74f876d0a3238540d681b91b161f7c6f381590eda385474f8d17066e16f40658519035a362c3ef8de71bda217c53f890b0d6e17ac5bd876d109a2dd407283d9096d03965bd82d316ea2ddc7c18b1f1ee2385474f83370b7a032c0058519035a362c3ef8de70da60edc0dc87271f422d0c5a08f31133a17e47838fc90f9e199c53d8a7d11ce1c545438a391bb2276c2a082a314963bc4754843f088221f42ce8ec30ece1b6c05b83310b062d7c37286cd0dea1bb47cc8f89118a24247948f15142e2a944f785c901ca0df468141598bb602e42168767094237b442f8a7f12162dec2d681591de2385474f85bd0196002c28c81ad1b161f7c6f386d3076e1c9c5a18b4105a63cc45ba899d0bf23c1c7e48b771ee20d2457f8b1f0bfa18041aa8af11f0626342e987e50b9a16142a04b358176143c68b833716f62dd44ce84ed16ee2c7c5638667119a063c28686330ece16641a4817706a2176c306849d084a108c03389e913ca100c034828f0d5e0c1c59a4599885a1e8a0bbc4d71d3e2ddc28784ed158e2dec58f853f0fca0b7c70a82a31bda16f40658dd91bca37e47068a7f1216002c36a83b7017614343b3894f02e6063c45a8f831ee23e847988b75133a17e47838fc91de20d241ac835106aa05ec21285d316e23bc426b8e9f05be38541518ded0b7a032c6ec8de51bf2383453f890b00161b541db850d0ece253c0c78f831ee23cc47838fc90b3205dc3b3818f16ee2b1c2bd811b16fa17040e985490e52081c5b2837896fb173425e8789084601a4043815682ef3e442ad86e107ae292c4ed87df1b16170417785b50e4625b4170856702ed2dc62d381c1035a2c142b38d8b010e0de43ef89db14961b8446482f5097a205c53c87d282ef021c13f415782ae05da5b2c04f0acd2d8e318830d00112bfe0ac8b7b133a2ddc1a48b1f0bfa0d5433385d314f629f42e688e706422bfa072cd2d029e039414e8b61815e09d251cc8a10fca) (q (ReplayFast.packedGroup 6 0x754050822d0c4a25b42b287290532118c17581f1063e052c41b82f286a30e6c07c8351136e14621a8c0f90c5a0cca1a6c51111e22c120eac5db08121adc1b1876680130e6c0044177845e190203ac53b00ea0bca0b3c61d1846186a06ccb77158e1f6c53e84ac801303645b48051001206fc185846682ab0c2c23340d9801206fc2f58b7b1012201c06c822f108e30b443f885110de138c000815502ce2dd45bb899d0a1e2c7c32e8633031e03a4583830b061a05dc2d38b6706f214343fe87670c8a0d64043863309da2ddc58f88b516ea267439a8ac7119a26ec0ea881d126a1c1a0bbc6330a1e13b45bb8b1f116a2dd44ce85950fee16fc1d583af0b6620c4466817313762d9c0c780e906f2143427687fd0ece0d6440d817b0a6e0a5421f80a100ce026c125849f06a2286c0bb417b8a7605344b6416782aa17ac5bd80d900122024271800110de214443f8c2d045e201c0df8b75133a13b444f87f70b7e0eac1d78b7710622c7c38581730fc2197445a834f02be18cc0c78b0706f21584185830d0af60b4c4dd8b67137e0d943b380f682ab17ac5bd80d9108e00244408e1510a230b41178fa1100e2dd478387351e6205542878ded1bb21b4415186d51d3e0edc6d081bf16f626742fc8fc909da2ddc7b88b1f158e197429f863302e62034409818f1b6a362c074837510ea2c1c6f28da9061637e453b8d171c1a276c19b8a7f149616c44858ea90a4a167476185c90db627bc2c18aa50dca285c25886cd1e2a3bc4794843f121205ec462853b0ff6012c27885291e4a017c7888d2d1dfa0e94681415596ea17ac5bd800910120364271800110a230b41178807037e227c5858b5302aa19245bd899d09da2ddc4188b1f0e16204c1a4834f02ce0d320bdc53716cd03660048807101206fc61585eb16f62dd44ce80d902f600240df80f90b4e0ec206cc3b301b22dda0bdc5eb16f62dd44ce817b076605ec5ba85eb0012201c40481bf185603645bb43b38a1e18021d6c18f0ac103665bd899d163e193432084b70c6629ec38580b701b2239c184872f160e08a41d3417b96ce002407c8b0b017617ac5ba8b770a1e2dec28681bf111212b43f08b4509da1d9c59a859902f60d5a1d3cb0505c2013c2334217842e0bca074c0e90f2500260048b6686e30c2c1ff4365906e053441743598176244a1abc0f9168a27421a8c55b01d215fc16984d116b507be2d98a03140a22f441b885a83bb0bf44fb415d82d2058c0ae816716f62c7c4ce8633130a0d9438585ad140a1b0c42d8837138205341798307167d055e2df85b30aca0b4c4b6813d0656197a05cc18f0c4e18cc34a85ad014216fc2d98a1c801300241d381dd00120ecc1d683b1031e17ac5bd8b75133a13b43fe815701f2194c322864915de02e428780bb0b3e14342b384bb16ee0b843b384ad163e0c2404381730fc21f6c45a865d130a2cac39a8b3116660de40f780e10a660754252881d00ce24d414783070e0e203a0eecb69018a2da41858051031e032426c812314620f7c04f80b7160a0b84103850d016602ac2b0828b02bd075635b84d108fe0b4c334855b014205de47f869681c3293407040b996ee17ac5bd8b1f16ea055c32486450ca603e400487fd07660eb41d8899d02ee02e42f58b7516f6267400487fd02ae03e45bb8b1f02ee2b1c32486450ca60ecc1d683b109da1adc26c84d108fe121c0ee884f10a207542f58b7b0002179427141d58582021c3348b2b01420d2457a8a7b0e161f3c15688e70d4e20640ea40b986a2213c42887350172033416080010bca138a05ccb770bd62dec58f834f075a0ec427684a501720b0403383570bca1c2a1abc98506920a5429d814d16a10d465bd8b1f133a19340ee84b70d0a03341ac41d583320be42b586bd03aa18721a4c18f116a26142b0837905a715ec2ba8b8485832c1434241dd96f62c7c4ce87010c9a2cac25b8685010e0d620bbcb7b045e159c32680b7096d055e0048b750bd62dec3fe83b3075a0e9c1d8818f133a13b43b681770a1e02ec28682e10ece2ddc0ab83f10f12128458f8ac700ce01a403284d7116a233429f8b2b0fb60b7c0ee8ac716f62c7c4ce82d316822d0c4e186670c662cc41478533060e092c30c89350e0e239a0eec985052a0de415080f105ea2e142ba855b0bbe03643a1853a82ef00241d8837080132d9c5ba85eb16f6267400481770b3e165407c850f16ee2c7c4c28641045e14347d080bb0ca619143248767107a2dec5ba80f916ee12ec25687db133a2c7c32088510e6a3cc46f689111d3e3854117818f130a0de432e8b33166213b445a81731ee23f2468181dd14a2207c252842d06920d441ab84250c42108c0438067052a0a3c15083070c3e22643df880e83bb03e45ba87e102e612ec276882303ba3a7c1518dd91a060e0c2de80cb1bca37e47068a7f12161b4436a83b7031e1364268848908d6345c4648f310e96292c4ed87df169a362c0da882110b234bc160896083bb07bc40e89fd08061abc4a582c903ba2ce241ecb6900a20c2c26c896b15211efe47d87be903f0a8c6ec83830b7a032c6f28df91c1a29fc48586d10daa0edc3f08173031e2dd427684d909a2345c464874b1496276c3ef8b4d1b1606d40f78d2f1a5a26fc4ff89608e6b1cfc53487348a6727f420186af0a65207627685fd0496) (ReplayFast.packedGroup 6 0x71c466876710a21e8c3c484bf0c9e08fa1a0c00916ee0e645bd8aed01b22b1c4268519161206e418480cd10fa1e2425f86b512d2193c0e742438ece127a013c50916c6173c116862d031e009c3cc80c913a222b44db894f097a16bc08d896c804f14245ba822d07ee2ddc0138009108a02fc5b4834101b22bdc5818a7b11ce1c7c28f8243136e27c21a0c22d0a120c944db8518804f0024284838116ee2b1c47480bf004e2c7c2568aed116a05cc3f28b6308ca173c116862d02be0d7c2bf8767129e0d2430182f50fda172c1a08074804f002428483810a122ddc56388e90de62d8c2f985cf045a14fc45a86030ed60c940b989b7083e144c3a08767004e253c41782d305d6205a1a0c9b7004d0ad645087e50ced0abe15a82ae8343030c1a041598616130a072c83b115502fe5b3834d16f6068449b8b45073603e407280bf16d2136406489d10672047625c84bf0a1e2ddc58f8ac711d21ad44b488b5119a0b0c17c843b164d02fe1a68b7b034224dc072850f185a2ddc58f8667017e14345a28b4316823f2407c802b96ea2cc4319839b16ee2c7c7d08ac701b223a425688b502e61f941a885a706b23cc45bb8b751e0e17e406c88e905be38541a88ded1bb21b4415186d516c60e6c3b3894f1ee23e0c2de80cb1bca37e47068a7f077a0564027802700561ff439186bb1d3e362c48587df13b6292c1ad8ef1086210bc2158357023a14a21adce9f11d22b1c7c186e11f222904557834709ca1b044c08a470fe105661518ded1bb216f40658de51bf2383436886d505be385453f83bd031e1d9c1f782e10ace3bc4033806503ba0a54150829f0aca152474f8d8b12161f7c4ed8a4b0dc223240ac8a7886b30cdc68b805102a90d5e1ab82f512b10d5e4b6827505d60b4c23d4351960a0c242f2864f0e0e0b9a0f8cd2f0f7634b2072c34d16f60e6c07c8519035a06845ba835b161624dc5a28c2d16862d040728b6909b203244e881f115d20b3625c8b770d6a23a450089fd059a22744bc83b3155a2c3a166ca0116ee23a41ac41f187362da44e884b9019213645ba8b0b16f624dc5bb82cd095a2c7c474889d0fc20eca072c34d16f60e6c07c8519035a362c07284b906ae345c19b87df10ea032c6f38b451f4206843d485ad109a06e41f78b750bf22ddc0f88a7d14f6239c7e48937161638547788f7115e2217c00586d314fe0ef46f68b630e2a2c7c2d985bf07d23c1c1ad8f3116862d041d488e91472276c525892d0dba13f437286cd0756362c19b87df16ea28e44ed8a4b054637647c185f91e0e1adc3e78a870dea1bb47cc8f89118a24247948f15136a167475589ef07b217244b886271a060d421d5c4a10ece02f41ef8a6d0bca0b9c387866f165a28044338359833214ca1a8cabb06f907c61a68b7b01f206846168b4506b103961a68b7b07562bc43d480f907362c2c1a887151d3e3e0c28c81ad1b1621d4065800b109a06840dc8b750bf20fbc7788f071c2a0d6c49b8b451e622d0c5a08fc916ee3dc406c8a7b147237646f286d3076e03940648d17066e1f7c6f08dfb0bc229fc4858a6d0f9e2a1c6f6854081cb03e41a68b7b073621340d0851903722dd41d58b7714f60d6c0d68b0b01b228e47e48b4516822d0c61687a91b160fbc1a88af115d223a46ec82a31d3e385443a80cb0016379436983b71ee21c547c185f91de23c1c49b8f311bda37e47068a7f12160394433819906c60ecc34786b707da2a1c1c1854081cb3a7c70a8519035a362c43a80cb1bb2379400586d3076e2ddc47480d91ee22c2c38a8f831f4213840f88f911f2603945598aaf0b0e13921d9c60d093a103c20186af16b90eae1a68b7b01f206845a28c2d06b30e6c426851903722dd45bd893716ee2c7c4748667116a12dc31980bd06be2c243b38b63031e159c0338065129e15840ee829505a614ec0acc2f502b10d4607c834d16f60e6c0d0835b16162d146168b431682034c39b873b10da0d443858b7686a30e6c5ba8b7b126e0b3628c81ad16f62ddc2568b1f11d21f843338363096e0f6424e41a196ce03e41a68b7b168a30b400481c703422dda0e3c50f0736176c35b879916d22dd45bd8aed16ee2c7c333850d07321d9c3c484b9097e1ad44f48ac711d2233420186af038e252c0dd8166834303e41a68b7b168a0e0c2de80cb00160e6c28c81ad1b161f7c6f386d303721ea470a835b1616176c35b879916d23c1c5ba8aed00121fd4584876706121e8c3c48ef1097212fc74f8969076e0d4438a8b7b0d6a27f45008b4116862e1c5b48351097223a474f84bf1f06362c2fc8fa1168a3cc47e480f91ee2073c1ac870b150e06844a582cd03e215aa1acc8e916f61ad458f8c2d16862d043338359119a219c4dd4351963e2d0c5a0873b10da1c2c1ac41cf91d22c7c4d981cf0d4e1c2c466434d8a120d441cd80f90a3226dc07c8519168a00241a64363940214ca1adc7f70b590d465b3850901f20e6c1a88519136e176c35b8af300120d6a121c39b08ca0e0447f8b090cd6090c0508b2286b70e6c28c89b7037221341c08b090ece08e404080a116aa1a521acc5fd11d228044ff85330fc2238c55443518a120d4214cc39b0ffa10220f8cded10ea032c4508dd9070611820eac3330c5e12e41cd849f019a176c26b84d1099e1ff42d68519161216cc0dc832d06b6))) (q (ReplayFast.packedGroup 6 0x1adc26c84d1090e11fc1e4817714f6239c07a8b77158e23a447f8b75031e2dec4ce8b1f0aa60de4169865f11821f943a0815701020f1c05080350d2a14ec0b740f58ac218cc313866b014203d404082c082df2bd41a8415d80562dec5ba899d017e2ddc58f85e5067103d65b385b30b360ee42b28729103607740a889a9062102e65ba82a116ee00ac5bd8b1f133a02fc05c850f0c82213c428873481732ddc0158b7b163e2dd44ce80bf16c62d9c16f80270ffa12e41508a690592002416680b916ce2ddc0158b7b163e2dd44ce80bf05be2c2c013833d0ffa0b345658b6309720a8453482c900121344241848b06260e642d68b090b7e16cc1848087010225b401e869d06a2210433a884f10622194361875a81730b642d681b90b7e16cc157849502de23fc1af836116120c240438067068203d40bd829502ba02e21a0c52f0e6905be05f8b7b163e267419c816f02da1cd2188c0a10c390abe1cc8b5885432ddc0158b7b163e2dd44ce80bf031e2d9c013800909721ff45b183410a1e143428589850622159c3b382e106f2253c0338295053e0a8414e856507a60f1c01a88e90a760abc45a434196ce009c25c8b7700562dec58f8b75133a02fc1a080bf00562ddc5bd8b1f16ea26741ec83390bc90d0625080cd16ee2c241b083390bc90c4e5bb8b7b163e26743fe82cd16c60b7c0c782f705d60bd430283070b5a16cc2b2896d0c4e0a5a188c39916010b365bd822f0ace19341b084b685932ddc0158b7b163e267405f818f004e0024069873b0e7e1cdc4a7870b09721ff45b189110c82261424f822f09c60de400088e1116a0b2428682e100ce0a5414f82a1053a15941e983c7006a0abc17942c996f62ddc3858641045e26140c78acb0ac2055c2d642af905e0b2214cc4fd0dc900ae0158b66825b190c267402b80562da4013864b018a0a64009801702590a6625c840505d107e61f083e7055d075618885708343000c415402b8a12009c0d08b7503aa192c05f8a370e7e29a40158921145d075600483810c9607540098b0883ab192c3b382988343009c3fe84b90c962dd40048421133a266424f80cd0a2a0752096c5171611009e0138b668247060c1794027859a2dec06c8b77163e009c56388e9017e2dd44ce812d146e0c4c3818123146e2dd45bb8b7b163e02fc4ce80d900121cfc39a865309260c2442883990c8222343ab8b050a1e25c4183846700a207e2091c1230a1e19ec320412d859a2ddc05f8b7516f62c7c4ce818f11d204b4287850d0a1622d432089850ece08bc0d082cd16ee02fc5ba8b7b163e2674096850f0c8223a406c81c683432da426c88ef115a0124417834082472ddc5bd8b1f133a2da41858051031e23a419c88ff06c20d7c45788c309c60b9c26c888d0612048c2b08b05014202741038547117a02cc46083fb12be06821a0c53b05930d7c2ad413581360a52096c0270c9219140c7812d16d2014426c80c90616049409a813906c20d7c54783fb040e2d3c10a856104ff189c443413996d20144092813516be0f7c09c8132825b2ddc1668b7b017e04b406c82c914f609fa164cb7516ee2dec58f80bf133a036447481c70c8109fe4738b7b16ea267458f88e914da179419c834105ce23fc3b8870f137a13220e3c5e5068104b60138653059a071c028812c838f0b345bd8b75133a2ddc58f88e91046009c32486530c8a02fc563827f059a2dec5ba899d16ee2c7c47480270c92191405f84d102ee29ec0e3427f825a012c027834d03f2179419c41f996f603645bb8a7b11ce013c0258b75163e267456380e111d223fc1b0835f0ace14ec1a88af510a2211c27185210eaa1a9c50089fd0e2a252c1648b77158e23a44a58053060e07e432884390c120bdc201884104fe197c0ed85d285930fcc050869514e22e1c1648993162d0d463268757060e1aa21a6c18f16f614fc32e8641130a05dc0b984b7045e233c257815f06c214ec3b382e1052a0d2603384a4825b2dd45bb8b7b163e02fc4ce80d911d217941a0864114f604b44738c2b037e1cbc233434190a228d4271433996f625c425b89850c9a214438541c796f617941ec84e3038d05de0bb8348859b192c013411d835a1c6c103402796ee2b1c0138a3711d20c4c05f8b751332047428782cd0a120472166cb7b163e0364320885109c614b4383411d804e2dd451b8b7711d202fc08e8b7b163e036428c823916d2014426c830b0f6e0d84547423996f6266439a830910a22c141b081c7896e193208ecb7516ee2b1c0138a3711d20c4c004838100562da44268519161208e44db866c805700241c08999146e02fc39f8a69145e1464584891f045a26dc18482e701b20f52013cb77158e23a405f8b75004e2dec58f8aed01c200ac26c8799019227443068339023a2c2c3ac82cd166619744798a7b09c61a9c272402b96ee2b1c0138b7b01c22dd458f80bf15da0b7c1518fc91e0e2da41a0850f0a16143432e8b330056071a1a0ce9f1c2a2dec05f8ded1a2e0cdc2de80cb00161b541db81c716d23e0c7e485f91e623dc45858aef1f42213428c87591bb206e46c58de507de1f7c778885f13b629fc525890b1d521b842ce8ec31f223e4c36d857d0afe13f40a784b1154a27bc2e4837d1a05038645480e0838f2ddc5bd8b1f15da036456388e900120e641a0850f0a1a) (q (ReplayFast.packedGroup 6 0x18e0318609137e2164084810d032e07fa188c2af16ce2ddc5ba899d11d2208c5b580f916862d141578b67022224745bc839b071e0e8c6168fa116ee3dc40bb80f301922db45ba83a1062a2db45bc899d035a11bc18886090a1e1434333871102aa18cc04f806917422c7218ac315019214342a68710862b063c2a6874e862303245bb88e9123a0e3c3fb84f90ee60c441f2870b06120d02161cb7916d62db41d083a300ca1c4428681650e81065e0e881cd0bb1018e5b681ad0a1e1434333871102aa18cc04f8ba10212063c147806310b10656286871081e703245b68b7916ea26745bb88e9035a2bf4579850906721fdc2da85c10a7e19cc0b9825b08760cf44aa89510076065432b84a309ba136c079877b058628040d28973058a161c568800715a60b4c0cb40f38d2603cc47f86230af6158a0cbc3151571065620285ed0e9905de5b68b75133a0e3c74f839b07420e8c7988a0306a205dc7e48af30a12065435b8c35153a0d320cac0490d2505de4748b75133a280c2fe831902fe06542ee81771f062dd40cb831902fe06545b6899d0bf23c1c1cd85dd071e3a7c75a83a107462dac0d68f311b1a21d4065800b042236846d48a771bce1b4c37f885d1a060e0c5338de31bf6178436c82c90dbe242c7608ed70b061b94366834912fe34646c6813716d62db410888751b4236a453b838314ce378c2c58e0b0bba3ad40658de71bf61784164890b1d823b5c6f6823b031e22542ea8e1514f2175c4f786f51d521b5c55286ed1dfa285c4634177937e0e6c75a838f1d3e363443a80cb00162dac5b682111b4236a453b8de70da637646f08dfb0bc21b6436f82ef1f06032409b8b75133a17e478381ad1e62340c3e98a790592242c7608ed70b061b9436686f50dda3e647c488c512123ca478a89b5142e3bc453983491d7a25fc7548d1902ed0d465ba819702fe06544ce85f91e0e177475a8d8d10ea032c0058b6b16da08446d08da914ee379c3698b691a2e2b6c4bf833715e6299c6f6885f1f9208ec4cb86d91c2a266c36f8a4b12163aa42ce8ebd0b0629cc3728a170d9a3c5479489090f2e13c47928f111dfa1b5c1bb8d02869b07d4293434981922db41d181ad02aa18cc5d08047031e169417988cf0a1a1c441f780890cae042442c4341835e1c420f6cb6b041a00cc0f641f583ea08c4347433d94a212d411f433996f21424304411196ea2d9c1578b45185a03e419e8b7916d62db40d685190a1e2ddc47485a70fee19cc4e18e9f1ee2363443a80cb001608446d08da914ee379c369838314ce378c6fd85e10db214745bc8b6d035a169c2e085b50a32143c4e18e9f0f4e26742fc8f311f423f243338f830c660b34286876705c221f45b1818f0476253c7788e150672176c08883d90bc615ec2ad433d96ce2dac5b68b79035a2d1407c851d0bba3ad45b58b6d16f23e846c688750196002c1088da11b5229dc6f386d31f921d64166850d13861d9c74f8ded10be1b6436f838314ce265c4cd890b067a3aa452582df1c290cf62ee8eb50bf23cc47838a831de21d4443e4339831e019c0348f07051e2a6417e88c88627193c38241358ace14ec09a43118a7e19cc12d8588859b2de42858758859329fc3088e14858337b43ff42af963e2dda150c7370ead096674f86d68473141438c84f501f20e4a10bc50916f107e625f8b6683df36cc6da8b6d0fce085a0eec20d009614a20e3cb6f05ca089c414417b9246230a0bbc3830b7a36a453b85b10a4a2a146ec85a10546175a0b7c0d301a213820b1c8ff0ab1057656389b280130e6c00441578eaa2bba05fcb7b163e02fa09cc919153504862f282e6817f1c2c320404991fe1192015c1831679009e320865d045e1aa2004cb67004e00245b480c516ee00ac5bd8b1f017e2dd44ce818f06160124287850d0a1626142b380f505c101265bb802b16ea02fc5b380090092009a07ac09f051d02e6271864080932dec58f899d16d20314166830b00a2032426c8b6311ea0124090809f01ea2da426c830b00a20d7c1b082f3151e02e207ac1390c8a16fc2d640b983020b82004cb7700562dec58f8b75133a02fc004850f0c82213c5bb8b7511d2071a01acb6705de2afa004c02b16ea002401a80270b6602e4004849b0e7e02fc0158b7716f62c7c5ba899d16ce1ff4166864516c60b7c25c80d902ba0ee439a835f103621440bd8350806b18245bb8b7b163e02fc06c8238801300ac5bb80bf16ea2dec58f899d031e23a406c80f502ba00d45bb802b017e2dd41b0835f16f62c7c4ce8b67004e1ff416680b90c8a2d8c25c80090aa605dc5bb802b16f62c7c5ba899d017e2d9c01387fd059a063c0ae855306f22b1c47480b90c8a2d8c0ab802707720ea42d98b7700562dec58f8b75133a02fc5b387fd059a063c0ae855306f200d456388e906c20d7c47f80b90c8a2d8c16f84b902de058c2d987fd09722ddc50281ef09e623040bd815f0e820a543b3834882df14844df816f02c62d9c5bb80d30e761cdc40d870b06ca22d20b7c1dd059a2dec0a6817b02de0d320eec81b01de03343a0817304b205bc256415785a61dfc0ab4177858203342528067052a14ec0fc89de81eb158431981c70c9900d60158b7b01b22ddc47480bf16ea0d841af88ff163e26745b380270ffa0b3405c864516c60b7c25c818f0012) (ReplayFast.packedGroup 6 0x2c8c03781848ccb2de41cd85188cbb2b045bd41a78312069a198c3311525196e78e84551e3d19463398c290cfd190e5bd8b4513561cca31cc63916d1118e14e84628c770d7c78f462f84322e12312c9b10ee118860a4808f01dd187e563865e8c2b2dd478385f91e223ca4792890909e20f341df4133826615cc2bc888684bf0c2c0c781fc84ab095412f885683ef12fc3da851883b307dc30a81d905f1186e3f2859a82af055c5b741099f121be408442c792de0b1c4bb45a98a1e16a2308cb6d0382013429a45878f661ee43d042cb933a2dd20aec6a702b90af616585868523267415e8b7280db01b403d829085ab1f5c4b281ee846b08d416a460d85ce23ec356460595ce2dd21c3c60f00060ca20c2c387030a0bca1b2c673116a1fdc1b28b6a8bd717ac5bd46018e16281a2f6cb7b133a02fa2f5c70b164214520d5c3a3035512ae48e851c86731fdc19c4071958e0ba2020c20d008e04c4019804100e1111e26984ab0cad04f609e84468bc32dec4d180be8bbf26043e245d9946e26ca2ebcb790736261a2eac691012a03c22e9c0a10525173634f86bf033508f6327823c8b6f1aa433543819df63c5c37586cd0dea0e0437645a580da0a522d0c0c910350a3e52f828e85d30ba45bb459d89e2071e5628f268107192c1cd8082818f2dbc0e38bd7018d166e5b587550ce916665bc85090b55162e5bc850d0a3116264db851c8107104c041457594d606522b5c38f0a4d158e029887a893b18b424e455f90222db2123c6ef0e1218ea118c2470462059a1bac3751b66032c43a8d8d1b162f646da440b9306102a211cb7316ea2684211454b8fee173219ec4b906790d8e1b18b6a8a8f20e4345449d893a2dea091c12316d904d600a8134874f0e9c5b6442b933e2a8a1e7c50908550eee1e78b6682230eec088435787760d5a2a0c77516d505560aa8b6c833306645b5453796122de221cca6508710eae1d58b768a6b2d5c5b642bf857e2db2299caef16dd00ae0158b6c8273266409c452793862de2273c4e716f514961c789f88a3f1bfc5b9451596f6199461e864089ff13fc5bd42c385862de2070cacd01c1059e0b38b68873b0e743d345138e022dba168c0f905a114464cf865a86530ca478e4505803a00640f744f98046007c0f744e18ace273226ec2170b9d135e49587f8899f222c38d44c3807603c2260c2f70fa512fe5bc851917a616b225ec3c51e4a3c9c2fc8ef30d8912ee320850f0a310ffe1ff8b7289632c1428e44a78636183a245c48b16e51276319888d187e198a05cc0b916f50e1e101803f070d122e305822d015b2dcc0498445089202b4073807488f7158c5e6855e88d7011c08e41b196de194c0d843d387360f4a230c5c1126110fe4c0868c80ef20fc2b5406b80ee01ac148407f80fe01cc14844398d6e29b42a58656885b13b4222442b8c9618b457243299e3e237419444258c92135c2534421835a2daa1ffc33508890fb64b0816687d3191435143e7825e1b221f2c95312ae157a1f0cb73096a022422243df866221221eccb730c26116c44841238a52080c025812287ab13b4225403f840600fc0fd43d3896a273a1e7c76710960b821e4c70b16f50f1e4238b210ccd03ce58f80f28767243c17043ab8fca2c8433e43a981f216b21c4cf170dd61b3437a84fb064613d41e783819f323e24462890906f30dec7954365835a169a1afca0b14262e1a1adc097003e01d21acc5f91de5025e29d82f30a6e025c456432f865e21221abc1111495073e5b98a3716ee2c7c56389c512d2073a1a8cf2709e10d2618586a8868313b429f8ac716ed0c56027852886232b8417942e98fca21c2164c7f703d90afe10482be85870e2440c42bf8306080a157c08910b1096e18d852a84731fdc34241dd96da06b40ee41ff96ce0bbc01985d8832f0bbc29d807502d614da0cac9190f8105665b6805102b1062e5b3808f0982051c077417785ee08bc15f869882230e0c2de8da914ee16da086c50d0a161d9a084cf99079e08e2079cb7b168a268c32040d781ae022a041c4b505d1018e5b68203119e1c6a024cb7516ee2db45b58b79035a0abc088891d168a0e6c1c780f91f423dc45b3817700c601247c18fc91d6a177474f8d8d10ea032c00582111b4236a453b8de70da6345c19b8a671bc637ec2f086d90dbe17e478383a107463cc46818ded0476265c70a899b1496242c754859d1d7a160c53986e5142e1b3478a8f29121223143cb8f8909e21bf479286ed1e223e6477e8f911f261b5c45e882d06ed01265ba8b6914da2de44ce8b7711d22bf4579850906721fdc29f867304b610ec3bd86c1009225da031cb67168a03e46168b791f420abc5bb8f71022205dc1cd838f074624745b58b4301e60c447e48f8301922db45bc8b750bf23c1c1cd85dd071e3a7c75a83a316d606b47988fa11b1a21d4065800b042236846d48a771bce1b4c528838314ce378c6fd85e10db20b2436f890b1d823b5c2c186e50d9a018c1618859026204bc53c86f50dda3e647c488c512123ca478a89b51de20fbc0c5850d1156065c304406394a23f247c180c916da2de45ba899d1e0e23a40d68f310cae128c26d806314a203242fc8fa116f214d450089b51e2a3ca448488c51f121bf43768f991f223e4c47688bd0af6161c097800710b2152404181950c11))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd42ffc62d0a120fdc28f88e9165e11941d688ff0ff21d7c20182f908761a920ddc1bb0bfd21765bc84130c15216e5b984130c162de2426c6f7133e1a3a421c8c3027116be0d685ae8faf0e8c39147c596d6362c3eb87c490833af43144245848a215a152c2a5063d20fe31a8efa907b36a43dc483b910a1a0241ccf1f0d3d20de029819103f91fee6f687fa906316ec4008a5a82bf05940af469f87221e4c53f869e905b03e4329869a8b03296c2c0465d96f61424325865c904337d43fa47a9873612fa328cef3159118a653987a8885b19442b6842c87170e2c392460f9042183a0eac62909b607523d8cae30f6120a678e845d1e3d1f0e75487c2904b1b0c1fa462f9e3a3c7c253845d08aa18ba3fdca5b0ff5208e52d8a6e904320d431d481f90f2385240ec1b7034a19e23e1c6cf0f85204e5bc891510310e06779838088e32de4284847082572da404e812f0255204629d86a88e03245c383442196da1084380480d86162c72405c7891b4236a2401c775162117be6f682a30bdd1ec6564880b0f611ffe15188d48ff737d43fac2a30899071e0e384f08c0318a43118b84878b07045b641098d8e071c79583c5076a04222d2c60116f501ee03d85a48e4320b40f745c99d52172230fc61f16ed14865ba86930a422d9c35b8a6512522da4125c9c704951a26007872102bd171e75585c68bff06944a841c78d12071a2fdc6230bfe17ea398c50f05b102d605a8b608c7f1cc45bd42dd96de0b745eb863e8fe30b841f788488e0f237c38347ed944a27323dfc1c316d915161c785448b87192c3df403796d606b42e180368fcf3e445598f928b5f170c2d747df819a21f23e2cad7132116f66c585bc87133e0c1c447c395921ec446c8ebc8053017401481fc8b6f14ec4e680a10b6d1efe5bc87110a3914e60df86a283cf2d9c25a853880af1c6c179805703cd03ae07680ea87070e0c4018da10b6117de35b85f717f61282139c26f04e603c21dfcf711e2a1bac3668b771f063c441bc838912123e447c987d5077e15fc3de430d92a6255c2ad41fb96da07ec294830d09661c6a03bc6af00ed1ef627883871e491ee653b8801066d1ede5308a33145d0b6e4c888010b7906a60d482da8f6b142c1b0855887c72dd438683e2856b0ad45b543918b8a217a075c39101d62d22305c62d045a182a34acb7514da1a522c0cded054637d42c040d58c6618b406a431386260b9a3d9c8470c9603e42f54337866e200c6d08ad68e1316ec52d87091b151b2636886c88f27002c2e286d310be1e4a0dac78903691ec676c89b48f533b6450b45839db2160a356c92d0d591b3e4968ec28ccf242c35645c992163b0a1bac3751bc9032e0658de48b8b032c6f3400b8196002a1bec37d0b8916f61be85c88b770df46f14383870616ea2c4c3830b790cde19b85ba8ad7286c36742af802a0aba171cbfb0b1108f60bc823c826b006409a411182220b8a215c919085505f60dc817c81e703cc5bd425f84be2db2230cb1f0ccd0f9e1f38b66852326ac14842f185e21182038c07116ed0f1e2b58b7881ab0f1c5bd408b81aa022a0d3c229034d1df66d9877d1b691e9e48c88248f37146c173461b96d6228430d479788220ffa364c6d30d911e4e53f86e28d931b243714789866e16f2342cded05461a123bfc08f01f51dee5b48d19026e06d2210c00908411dd64ce8b748ee33ad475e888e8edb34bc3de8d2c89d313a45ba408b882a022a358c6b116d513365b384cd0d3910261c784088d131b1c4a44575963e2dda181c30706061d5a10fcb6d043e2db418587c28a2f1cfc5a2857482fb05840be85170d111dae1cd864916751d2e01d80390ce9030e5b380c307f6023c48246618cc2309430c4735854627ba0e3cef30d8e071a157cb670ece0aba38cc1bf08cd16862d08b668e273e447c98ab50afa0b545b5870984222db2143cf911f262acc4768b6902ce18dc1438347170e1ec4415423f8eee08fa381c93716f5182e30585fb8c9614242fd463594e6286446c863487ff26b41ff470196da014435146ff81b20b9a37ecf831e2a1bac79586cd12121e5c46284f10f363c943ea860e8d9f07e43678b668a5714ac5ba46ed96f206b42cc46e180ba00a40fe40d78742035c38844b388ae114410743e98c2e0bc425983e88b5f0e3c32585ae8dbb23ec5ba44c796ce024c26382e510851a9e177855682e3024c2aa414396d605c40b68ac70d4e166a08bc4450896045c0a1467196f6267433846db96f22dec1168324821323140844235846a2dba36cc50f0eb103d631980f48daf214438946c990be29fa35fc8a115162daa037c50900dd07260e48b6c8bcf143c31985e709fd1af65048b76894f129c194406f96da173c23280df00dd18ee31d8f1c8d7712d412146ad8db61b7446c8ec08b630e0c2d846a396da063c449469f92161b7c76084fd14a5176e38885da8d2336a453b46518ca22dda306c9d713090e361c6832c8bab2dcc1258a510ba905ee3a2874702f61832343c0890d0d1a36590888c8d1718cc49b85e911e5150e04a85428a03246428046859bf2383233dcaad15622e1a33bc7d5070d19be75a85dd151108261048b7685ab269416a466d9486112a333c56d141a1112262c4c5126108260b988c1187e19fa0e4c1830412080a0c2c1c9040501be0c7803f10c2) (q (ReplayFast.packedGroup 6 0xfdc1c08413080a147c34487f911810e063f28b2f09ba2b1c474832502561c2c3af83cf04b9085e10b8b750192035c5b5800909720e3c1c08ac70fca228442284650cea00ac47f8943127225da1c0ca650bed019e5ba8b7b133a211c5978067168a12ea131c38f0a4d035e5b980d7082a098c308891484c70e045b984d701ae10542088093096a14641d1830b0192159c3a0826304da0fcc35181010d3913be3198b0d08f5035e5b984f707022dd425a84ef0a16143432180d7048513be5b984b50702135c049818f0a320f941d083a3031e0c2c06b8567030222543f644d7896a03240e081b907de11ac06b849e88d72dec5ba89ab00cd0e065b984130c1501060d6830b00810de643180d6855b246c234843b055905fe7798efb06f23c440bf86fc86f33c5437586cd1de63e0c77d838106f23c44522890911ba2a0215acb750e0e2dac45087e502862b1c0e18b05056a072c184846904a21a02216c3470f5e11a2148c2910ae6053a200cea9080110660e881cd01dd10063378efa863b23b43f3831d11910f565b586af0f090f0e5b586af0ec90db60c7840086d701fc3e442e9912a029c17942cd96e63bc477d8614848310b433e415f8482057a165c2530d550aee3fb85aa855b1a844a8411d808e0472154cafb09ad0a9e394855e852b23240a28a448523053c2bc8aba84df21ac0d683ad0c1217040994267835a1ca4107855e84af0c2c514846b0551093e74f8eb50bba2b3a110c05308cd080619b8a5b1b422b5a0ddcb77158e201c404843c834b07ac02b41938b1236a442e85b9106220820b7ceb515c621ba02dc05b06d904fe1078760822b3aac75e888e82071774413403d82fe064c303402b96ce06ec5bd8847007a00ac49b8b7903721efc0d681bd16d622843f282cb16e6024c0d284b516ea26c44d781030a262bec56381430d6219d4340803b0322080403884ed088a04fc139826f04ae185c13380cd02de03bc2ed8307022a20dc14b82210436240a100cb73096a0f52081c02b03762dec5b3803d16f206b45b582cb16e6069425a80930f7e22843f281b9126e2da406483c3138e1c44563867500760f4407b8103049e1a1a0d2cb7b13562dd2015c03d03762dec423805316f21efc0d681bd16d622843f281a5031e00ac299820114f629f457888e70e920c1c3c8878d03fa0ab456381430fa21cd438542018376063c01e8b79035a1efc5b588a10fca07040dc8b7b16ce03545638675007604ac5b984b501260fbc03884ed088a09cc12b8267144205ba095cac7095900ae0dd8b75031e00f45bc81ad0f7e2dac45081a50fca07040dc8b7b16422d9c0298b690616032409582010a1e2b1c0a186b10e16087c015825f06120bcc3e8871104ba0d3c3f8425d96e6100c426420196ce06ec01e806716d203245bd8b79035a07040dc820107de035c3d1420196d61f945b98ac70959019e5bc8b7b1642211c5a284070c82106453e88c2807b340c2c480671b160e0c2e28b6b11422dd40dd8b7b007a26bc4d88755034a26745b98b67012612d4779893709de3cc47d08b791e0e211c7e4800b00a622045b48d171ee2119c4b38529060e38540b7861905220dac3a187791d6a3a7c1558a41094e34bc2ee85bb15b1019e0dd8b7b16ea00f44ce8b73126e2d9c2778b7900ce0e6c166858b0d75019e0dd8b7516f20f1c74f8f71031e019c5b38b7b007a26742778f311f423c1c7e4858900a63ad436085dd1b42259c1008da91c2a083442e8a41094e16247798f830d3d019e029853516d100f65b381bb16ea13bc5bc8b7b1642211c3eb8b6b11421f944408b69007a0e6c3328009158e21942c5850f021a2dcc40e867d05760ba443e89070076237c33a861b09d6221439a403d83762dd43eb8b6b11022da42c48d8b07062de45b384ef1e623c1c5bd80531d6a1b043618da112ce21ec2d88e1516862d044028b6b0fca22845bc8b7b16ce1cc425c838f0e560b6406a88cb021a2454430849f0612021c5b9806700d20a9c14a859b04ba00f2402ce9f0bba201428888e90e1601c2402cef30016171436983b70dbe13f47c18fa11f920e447b88a7f13922b2437e8f111df629cc75e8ea90ff636d440287130c1e1a7a440c0530a691f5e0dd8b7516f22d9c2778b7b00a61f5c440888907361ea436c858b1196043448a887d06122dcc47486bd0d860c4a444c88103762dd45bc83c71d3e3dc40298b671f0613bc7988fa11e0e3f242c48eb50bba1b043618da10a52259c6d4820d1c2a217452084a711122dec47485110b4a1c2c038804891133bcc34f488196d2014c29a473396f619343998633119d13be5bc8b7b1642211c0298b451356190c3468641083221941d68a7d090a1264461860911022de45bd884700a6170443f86c30b4a14a431281d1039a13ba440cb6b0606119a43fcb69024a21ac099487b96f6211c2d287370606119a1eacb7301260f54038487996f626c42f5486f95921772432cb7b1642211c25d48618e56168c1f841b7836e096242ecb4b070506ee11681ba8c4318845b34735848e0be2002c4f9000906de2d889910e6906960db81a510a5216e5a285328b5f14242d746ed86062daa352cefb077d17fe3fb85988377216c42e81bb16d6228456387e5103a2dd45638b790bfd06ee42e885b11d22de428486ed097e0f1c3fb891d0376) (ReplayFast.packedGroup 6 0x18c431380951e62035c28a86ab168621b455b80f480d3019c0158b7516e613dc0328b7b00b61d6448e87a911420d0c452889b1642001c5b4804112fa04a402d8b7500ca1d6448e87a900ce00ac0038b6914da0b1c5bd88a5113601044be84cb16e613dc1d183a1047622841a18e150bba3dc475a8fa11f92098c74f8f831de6345c3c480e50faa03fc20b848f11e63c1c7988b4300d103fe015805b16ea01943ac83a3074208ec0d685ab0b6a3dc448e87a91f422dec5908fc905762dcc27b8263096a08440038f0701fe18c431380951e62035a07fc31b031e0eb446780ff156e1d7c1b484ed06de16340a0813c825314543558b4310da19ec07a40698c761a7a033c05b0eb20e8c0d68b7300d2016c5ba80650eb20e8c1d0823b16f624743838b7309ee001c5b487e50fba1f8c1a188e700ce03d4015406980d2218c1f7406980b62dd4032875907460e8411d800716d21ea45368f71123a06b42d58fa116f62c847e482bb16e613dc13184b5042200ac03488ff08f625c478386310c4e025479880d70a2a1aac06a8b4316822abc55b8ab313d610b40b3406996ea2da453683a1074624745bd8b2116e613dc0c784b5035a0b1c0348b750e0e2da45368b73031e12d40d68a7d11ce218c3a782ef0126159c3b3866907ca1eac15787d30eb60bcc18382be80d3145429f8b43168213b4431874f012624cc3b386690142059c264806906bd03d602d8b7500ca1d641d183a1047638540038b690f5229b42ee8f71123a3ad40d685ab1f422dec5908fc904c63a7c5b984f71f0612d477982111a2e1e2407288ff12e23c1c3188627012a3cc406b851501aa2d044f089eb01d70a1c41c40e596d229b4020843b0e1a08c426440d78b6a17043838b6914da2dcc68b8a7d11ce035c387809302ce18dc0a983070832157a06bce150bba3ad474f8ef30f121c2c2f28d8d06860e443c98a7f0dbe093c27e817f0cde3aa43fd8da115ad02564d58b45093901a63dd82ae80cf2d0c45d869a80cb2dcc3168ae480b7001c5b4805b16ea14445b588a10fca050c0338b7516d623a42888b2f11421f940a18ac70a7e1c2c03289b705c611c41f9406587020194192406796f61c2c09540658ec607da02dc05b16d6228456387e5071e2c2c33a894716e613dc25a8143000e2da45ba806516f62c8443880930b5a1dbc16c861f14f629f438583b10a6607040dc88e709be1c3c1238af107de238c3028a0f0895016e74f8b7309ee12d45b588a10fca050c0038d171b160cdc563878916d22dd47b8806716f63f2459080931f4202545ba8b6916e6019c7d08fc916f63dc427b818f1f063bcc5b588a10fca050c68b8d8b066e2b1c3c4891d07360e8c1d08eb50bba29b4383805b082e123c1f78f31062e06e478382e711ce1c3c495802b02ce18dc1e18307105611a401f855f094e1f4440f869e80b72dec5ba870716d229b4590818f16d60f9403481c30eaa26c43878737005618dc18388770e3200fc3268055096e016c1b3406996ea2da45368b2116d61f94450802b00d21c340b38233048901a65b588a1158e1f940e586b116ea1c1c5368b2102860ad42348199106a1f44419826904a2205427682410a361a04299844b09be1c3c5a18b4115e201a204acb0b0ede146435881cb1c2a14cc42d81c103722d0c5a08f3107de21f435d8f0701a60a0c3078da115ae02541b0839908f613b41a0861f05521c2a04acef3001617143698e9f076e0e4453f866709fa3e0c75a824f0bba05fc34f866f0e261fec754406986be1812033c4130c150196209860a808329b44bb400796ea032418580d7165e03940d681ab11d2057c5bd8847133a063c131806701ca035c0af8b7516f6063c4ce81ab165e0c2c00389150bce027c147400781ca06b400380530a69001e5ba80e5000e085c0d583a1031e032435b8a6d0252027c3a74007808223fc07282170742063c0d580c9000e11bc42c80650e9d001e1cd80e501ae057c5ba8b7b108e24744bb8981058e06b415d860910d626744748b2f01920de428f84690ebe0eb4319862713f619c429084a316862d04003840e808303945ba815f01ae2dec4238217035a18242e085b504c60aec1cd83a1123a0104435899d11d22cbc064847b12e212dc3af862713f60cf4034816909a6128c0758859012a10c4032868f0846281421384f3081a102a034c5c10b6a099a033c0670db21d642c588cb0f3a245443e86bd0eee03d4184851f00d200ac1258799055a0c4a125c6b70ad627941254007800e152210bc1ad0c1217042da886b04fe09ba0afc0e502be06ac56f415f82be1d64072415f81ca057c4f940e581ae2dac10b8b7b0256143c06b821716f62dac3f288a102862dd4423812b0e161bdc5638b2f01ca035c10b8b7516f62dac3f288a102862b1c4748b2f071e0b6458580d90332135c0e5825d0879039612a83a107462dd45bd8847031e26745b587e51142050c56388e9165e0c2c06480d90cbe10f418486f70ace1d0458283f910ae2a7c13682710d520b3c1e886710cf213945a180e50579095658585190d62072c26b825504b904ae3f2812a842f2dac56380d711d21f9459782170a1e14fa10bc21716d61f94450814301ae2dd41f9884505c60e065b58ac711421f940e5814316ea08b41c043f3965e137456388e9123a1d8c1d183a10836))) (q (ReplayFast.packedGroup 6 0x85c423805b0a6a023c08f8063012a1a2c2524049800e2dd43258b7b108e1954590851517e6143c53e8a7b00ae239c20382390bba2dcc25a8ef31d6a063c7d086531c2a3f24322864916d6362c02488a10fca024c1818875136224ac6f68da1040600fc32687331a060f543198383075a1e4c1c8829101661fe436f8a7f05e6197c27e836b00fe13b44728d1708960b540c98377092605bc75587711e623c1c3524057800e2dd43258b7b108e195459085150a1e015c5b984b516d2032410b81ad0c120c2c0c7809300b7080c0e881cd01f5015e68c878916d20c2c2ee8b73096a3bcc75a800716ea192c5bd88470caa2c8428a818f0a1e3e843298e151f9219143248b6b1b1622843f2809300560cdc0a18f3110f219343998793072218cc36f8a7f075a0dac27e813303de3c1c02b8b6b158e1f9406482e903861d2c07b40579d3e093c1df8efb0cde3aa43fd8da115ad01265b588470f66186c0ce88b680572da418580c916e6001c3258b7b012612d45ba88470caa2c8428a818f0a1e124c244846b0d1a0f9409382e90759001e02d800700562dd45bd88470a1e2cbc28a812b009100ae284805a800f2dcc25a805b0a1e001c5b48b750a12143408684f716f6190c590851500ae0e6c43e84a103820e7435b890711962dac01d86bf0fca01c433a802b11be019c3aa405780b614245ba8b7309ee190c086850d00ca03fc03281ad00b614245bd8b73021a1434285818f096a143c0038b6916ea24741d187110e0e0fbc184808900d2015c02986c305ce1af427682f10ace112c3d581fa80af01a402d850b00ca0e8c11d8e150a122dec5ba8263123a1c1c28687110bba3a7c75a850f16e613dc590851516822d0c3218f311f423dc47c184b51de6001c5b4805701aa1f943ee834311ce03aa06acb7506122dec3838e9f16d229b475a8b210a2a2d0c7b88f830d5614fc06a825301ae0b141298ad115aa164434140d792e6177c3d2893d0e1a059c2c382ae81ab38542ee8b7b164214545a08b431f422da407a834301d61cec41d405780b62dd4032891d0a1a1c440038b6914da2dcc25a804112f6015c3f1843b0e1a0fb4157405796ea2dcc27b805b0a122dec0328263123a1c1c28583a30476001c5b4850f0a1a0434321871100d20104590851516862d04227805713020c245b983ef14da2c8445087e500e217940dd83ab10ae24f449d82e70d72094c2b38081056e035a02bc34314da0b1c70a808907de165c74f81ad1e623e847e4818f096a14fc02b84ed01aa112c18682af00fa0bbc0d240ff90fa1d4207ac5e50f35035e05084c880d3016c2858065074608ec70a8b7316ea13dc284864304c6177474f81ad04223ad47988fa11ee23f247c18ef3000e345c3c4800b16d22b1c6c683430b8a01a402986c10a5236841068ad7094e29041558a5b1e0e0cfa034cb7516e613dc02d850916f60194131891d0e0e142c1d1823b158e0d0c55e8e150bba3a7c0038b691d6a143c590851516822d0c3218f311f423dc47c18ef301ea2dd45b984f700b614245bd806504c62474383850b074608ec5638343157a3854286871101120c241f785971d3e06b40038b6914da143c59085150c863cc47d08fc9031e12d44bd894101ae015c06a830d055e0bbc0f5806881eb01043e380eb11ce221435c8ad115aa164434187dd059503ae5b48a6d1f92345c3c480f51a2e1e244f089eb01d503d627f89e713da03ae78380ea81af2da43ee87e311ce28f443b81d880af2d0c5a0844f13022dd43838b6914da3ad45908f710a1e1aac02b8c2311ce21b444288570d721fa4129846880af17745ba8b6914da2d045a18f831de6345c3c480570a9e3c1c7c8869f1e3e18ec4f18adc80af2dd45b983ef031e0c3402b831b00d20aba02bc97b16d229b40ec843b060e0abc18c82bf00ad01a609a805680cb2dd40038b6914da016c2848b7b0a1e2dcc27b8b210a2a2d045a18643021a1434285818f16d622843f28071158e1aac27688df00ca2dac56387e511422dcc25a83a30e220fbc18483e10b3600ec13940658d7621f420b81c10086035427f8b3100560194497867500ce166a032c06511be2dac56387e51142260449f844f127a215c2cd84eb0dde1e82033c88510ee25d2032cb6914da01043e388ff13da0b142ad8167068e284202dc05b0f52016c3ac806516ea019c4ce800716d229b402d82631d3e06b415d88e90a222cbc48e83a30742265411d8069123a06b415d80d680d303d428886c300d2209207ac0f511fe11ec4b884b70f9e1d7c06a82ad0e1503d65b48b750a2223a40d682bb1ee23e847e48e150a2e3cc44ce884714da177475a8f830bf22cbc68b878901ca0b1c3f187d50eee1d7c32f870b075a09ac2f286331e0e0d0c33886930d3e2d0c5a0840f1de2226c4e5885681af119447f85cf16ea23a4597875f01ca00aa034c70b0d79019e0038b6900b601945bd84650b9e1d6447f81ad16f612ac5ba8a6d057623a4597876307ee1d7c1f1843b00560102032cb7300b6001c5b48b7509ee01945bd8b210f521d6448e8a6d0e0e019c4508343005601a43ee87e311ce03d40728b4311762ccc32689eb0c6d01a6033802b16ea2dcc27b806516f6016c3ac891d0f520e8c1d0823b11420d0c7b881ad0b563e845908fc904c612d4108800700d223fc23d89711e0e) (q (ReplayFast.packedGroup 6 0xd64363859c82a70dec0a941c394ba112459b8444837f2dac56384e50902237c2cd411d803204720c9cdd91bda0a8c0c941bb9e3a3c7c32d816708ba0a9a0c9c19313dd06d6360843e8353024415c845b018106966ec8d8b00e20a8c2264099860a089c00f802101322f343f64115822a3bea0d1c70b1005040e75a8102833f3e0c37d419d89f20ca20cccdb31b6a23ac0f7821b02fd05d60ba83828327264439082da80a31164028414d94f20534464418b96ea27fc274417f88a2115c5c2417d88a62e120bac8010d21059e317800302cd015e19b880100ad035618380d482af3ddc0ab4007800e2dda0b7c1bd037e144a0b4ceb50dbe17720b3cf1d1e3e0ca422e84550425057e74f840082bb231437c4157918a3e2a0a9cf171e55051678a86e882831b4436a400b80161b4a09ecfc909f504d67e484f482573f2c27d41299f9613d208fcb4516f5030e00880c2821312c45bc40ff80261f7a07bc5c316f103d632381d480ef01dc5b540eb85c62de2072c1750479038e006813481af10441c540d58cc22dba04ac1a916dd022611b817c80e3019c1be406b8b820fa2034c7b102dd019e1c185ba80cb13bc2b0406384160bb417e81450549001e0038b7880b713c431d8f2480af06d453b4051941e262a024c4fd0dcd00ae0fc84b902b9001e5ba80070caa192c3298b7b108e2c8428a850f14fa29ec0c78049005606b416186090fee0144473871d00ae0fd4338863316622ccc02d88470e5e1c7c452819f034613543c0405b8406018c02d81d1039a01ac036847701dd016e00386550c962dd402b86710c662dec4238b210a2a143c015899d035a18240c7820300c607440e6806d0ed1015e003864b16f62dd442386551642145453e8a7b0a1e0124015805111ce06b430485b505863a7c1ce82111e0e3e843298e151f9219143248b731de6015c68b87891016002c3dc85c50da60edc02d80cd0936121c2488f311b42019c1818d031b1a16c452d89f514fe199c27e80690c4e2aec6f687fb06ee1f0c754806480d3063c3da874e80cf03345b984b5073a06b40c78b7b16421454287820303a207340338627041e01a45b9818a80d31c6c1f284b307d6038a033c18f0f6a1d3a032c3bf154e3bea02dc04916ea001c3258b7b108e195459085150a1e00ac1618e9f0ca638545b980571a2e1e24005805110161ee42e286d3076e12d47798a7d14f6239c0d686090b6a3dc41088fa117e61914324805b060e0c0c17d8d8d00ca189c04a868b152e1ca2032c20113ea29fc33384fd03ba36846818d17035a0844783818f1f063f244b883ad119e0a441ab87c31d523c5437580650a52014c1e588db0c723b2475e86cb14e629e477d8109147637b41bb406583a2133a02dc4b516ea001c3258b7b108e195459085150a1e012401581ad0c12063c5f986450c92080c0e881cd00b6189c04a868b152e083a02dc063011e01b407d405796ea001c3258b7b108e195459085150a1e0124015805b00a32da4064830b042e136445f402b800e2dd43258b7b108e195459085150a1e012453d8a7d0ca62dac01588e702ae14cc18189b10e3219341ed84b6805701240048b73000e2dd43258b7b108e195459085150a1e19145b4802b0192136402883d310fe1a2c1d64049800e2dd43258b7b108e19545908515031e29ec53e850f0ca62fcc0248671133a18cc25b8733075a23fc02b88e7104a29b428883f5080e18240ab87f716d623a440c875f055a193c18c82e901c9015e5ba80070c962dec42386551642145428780490ce218cc1d6818f133a1ccc6f685f91d6a29ec53e8fa10ca638547e48bf30c8a19245b48d1901920c2c09987891e0e002c02b8211035a206412b86091d3e1b542ee83b70dbe210c7988065035a032425a88ab00c607440e6877e80cb3bc427e8d030dca1dec3dc839114fe093c78a82cd0cde3aa43fd839f1b1a07840ef876880af2da41858b75000e192c5bd88470caa2c8428a850f009219c431983ad031e26743998b6b11421f941b582e903861ac44748ac7043e20bc32f4049800e2dd43258b7b108e19545908515031e29ec53e850f1f423f243298bf316e63bcc25a805711ce29b420386090092206474f805b00ca126c798808913621c3c3268733012618cc03481d1039a106438d862100e2019a044ceb50bba385468b87890016202c3dc85c50da60edc36f84fd04222dd40ab8da11b1a2b5c1c887fb0b0205bc754866f1df63c1c1df406596e6015c024805b000e19543258b7b108e2dd4590851514fa29ec473840714da12d40c7850f00ca26c4387864d0e66024c319885900ce0c1c39786370c7a13042b18aa080cb3bcc75a85dd000e2fcc5ba864b16f6211c32a8b210a2a143c02488191d3e194c70a8b7300ae016c68b87890016202c3dc85c50da60edc36f84fd1ee229f453d88e7080e18242da8211047229b425a818f1f423f2432286490f66193c0ab86c31b42363456b83910ff616040b78ea90cde3bec0448065060e1c7c31c82fb1382067c0a485870c4e0c6c467875c80cb063c1018065041601b40a387ee81132dcc02484b501262162038c3070c7901a610183070c6e014c294406780da018a032c03f00c629e404a8f310711016e5ba80070c962dec4238655164214542878a7d14f6239c2038609096a063c5f980c90616) (ReplayFast.packedGroup 6 0x4b45b9850f16f612e41c780d3005a2dac063808b122a24141e2802f0202041c14781910a36230c0bd88de825b2da439f812d16de0b842b383ef05ca1fac13a412d81a61cfc2638b6e81eb192c1c7831916de045c39f8b690a1204b425c80d3054a2db407580f50952134c116896d06161aa208bc11716e606c4209860a8363289c51681d116ed045e08b8b6c834704c44594117822e0e3c5138a2d0362068c5bb851d03a1068e0de8b6f0e7e2da43a38745145a07040dc81b1022e12e41c78a2701a62ddc0e8812d01d6142407a84a90b5a0a9426981a30666188c300888706020bac1bf881b07820ebc0eb808704ca0ecc582831f06ba23420ebc3010a12075c00a832f0be2092457c41d786da04220d8ca27145a192c0e88b76822f289c516811703a22dda06acb6907ce035409341a3963e068a08bc1170c9608b4192848f01d62db208bc02d06322dbc5b58745144e28ac0d8848f022d06c6016831916de2dac3a28a2714562db407581178c16073a016cb67005a06c205ec02d03622d9a016cb6d005a2dd203ec02d16e9010e067804280f71c6c17781ad059201d617781ad03d60c42016cb77005a08bc116818f16f626ac5a281d10c6608a4115871116ce0bbc0d6854300f61c045b984b50ea2159c1f78915061a12dc05b84610896145453e86d90c120aac24d86490b6a13343e9807d022e0bcc17e82be805b2d9c17781ad00ea24741c7848f08ea125c24c8b77005a0c94003854304361f4c24585ff0bb100b603a8b77093211d4247802d000e2d9c5bd8b45031e02f203ac0750c96124c23c849b01f200b45b38007031e2ddc05ecb7b13560bbc2a185570fa60bcc1a0807b061a179c1f2407b96f61c0448c8a650f820abc2158747109e17b203ac02d16ce001c17781ad16ee06bc0c787590a3a149c465850f021a2dec4d589190a86155c03a8b73163e08fa03ac2ef096a1d440f387d307de0acc179830d0682179a016c0190042007c0c7835916ce001c00c802105de007c03a856d102e023405e83a3005a033c1af864b08f22dec07d89ab00f6179c0eb435f96ce02f41d1872300a606ac39f818f000e006401082ef003e01d42b6829f06be06b428e435f96f626ac5a286d9004e261418385d311ad0d665b4830b0fd90a4e5b9807d140a17f434e40bd817a2d9c06687ab091e001c5b382ef102e059432e8b4513560064010801f00ea15b41ac40bd800e2d9c177881702ca19745a289ab0e7e063c00c8021003e01d414f808d0e220b8448a81d70ab202f405b829302721404039866c83af2d144d5856d16ce0bbc0d689850db2182424d847903ae03c21acc0cd0f56124c36c898501c50d5e3da82e080af2da468c813700ad0d163ed8344868f03642f28854864f0c9c5b6434192c6039c2304327864e2de219fcb1316f50cf610d8950864f0b7c5b3432393562dea048cb730122117c22442b3807600e42ec41b383660acc28382f886332de45b682df16cd0c162cc80f70fee23043a642db8c5a233c16d42dd8c96136c315857084eb034c39f82dc81632b242ee4007800e2d9a055c0ab016209d211fcb73146e08fa14ac319028e0a5211fcb7711d208fa153ceb5054d0bee5bc8b670f4604343ac40438746070402142f1834a09a427c814e843b0e0c3c38a491bb208742d842a79d3e1b7c15341f183e21db44e9867b15562b6a176c08d025e1a72171c2ef01de234c3c54291819212d434e421d800e367a10ac09305ea185c13d415b843a0852003c283000e2dba09dc13b02b60a4216dc53b0ba50b3e2958442859b0a0c5b7800716d90b2e74f85c6858b1c045bb42c380d2236456442b9876a0ae206ac2f701a90ae637a88f705710af61418b6f000e2db215cc9dd02560ae20e5c1cb16e90ae61288129056f0e4c07c8322856b296412386b314a90abe51b82ab9356230c3d342a987c61fe2153c7d904e7177414c824f0f5a09ca022cb7511f20114020428385062db2152cb790b6616b2148c10b1709095650185d48187340c06140c184aa3e0c1b9408f811e114c0a380c0850f031c5b4428385be2de2109cb731346036429681ce800b345c6c58ad70f8a345c5b48991000a084a10ac21505e5099e75a8ae304cd09fe0f783a484e7242452a8f1110e60f3454686fb027a0e4c09a827184aa3dc41b9426f8a060942136c90904d72774128426990461fd2119cf07046504463d681530bf20442119c23302a63c4425e426784821772131ceb514b2098a123c5c7107d08ee11d89a7048d045675a811484c718a42ee425d94aa1772088cef314a9030e08882c11d560c9a007c01f001e030a07fc00d01fd05d62c4817516d9095e5b68789107909567cd8b4684a33e645a3424b9d561b3a095cfa1025504f67d0813c828b2bac0a242478b060512122c4fd0289090657586e4847b2bac373423b8b061b9a033c06713e908de31a8efc846729cc77e423185ee0b9434c421b89862d9a10bc6590205077e0ef8b7684270b6c5b640e38042038a038c0571b4216e4384807116d9082e1de816884031b240b4407194de200403841218e02048204cc019013107ee19a81cc80af015c5b641f7809a24520f0cea91081077e4748b1f06c907465bd81d10cc5047600e811c83b306e42c541d596da0c2c0458159074d074661f864c839b10441cc41cb90e6)))) (q (q (ReplayFast.packedGroup 6 0x2dac09880470a7204940bb846d0fa6150a013c22d16f626ac1178b45093a063c012830b051e2d9c11381050232044c2a187a7099a01f40378a4305ee2dac3a1816f040900961168b7b135608bc5a281d116662cc424e818f16ce08ac114822716d21cfc53480bd0a862dac3ab830311720a3c0508079010624643d38b730f6e290c51f8b87004a142c2088065096e233c47f80b709920b1c49980270d82096a013c73f045e08b45bd8b45044e26ac05e8b6b060608ac114871101061e9c5218027006200a401f80ef05ee05ba013cb7305e61fcc03680270926125458581770d39009e0488933049a02dc3b38436804b08b45bd822716d226ac1178b4503a22ccc59882290456063c24e873f14d202f45b583030eae01e445c87a7147e13545218b6712320a3c0508b050ece0b842338221004a011430e8061103623fc4b08971063608b45bd89ab045e2d1424e818f16d21cfc5348227017a2dac181828f01421d5c45c81d116662cc45b3822b17b6143c086891501e6009c1e2804316e62c642338203096a014c01289190c3a206c3db815102922e1c29880a30642088c11280a480f31ed41d3406f845e08b45a2822b031e26ac0e88633013a01bc1178b67014200ec115818f13562d1453280790f7e029c308891500c901e60bb807910d602840168b6b16ce00ec181818f000e024c1488101010a2d9c04980b50c2e04ca042c0650ad2245405583c5040d01e65b9819480df0bcc46786111229019e5bb802d16d600ec03c800705be2dbc5a28b69061603245ba8a65135601bc18d801b004614f414e818308c620442db80a1013e181447f88fb10d612743138851109e138c0338755124a0bfc2e68915080611ec5b985730166024c10a88871202066c029825e80df2ddc5b4806f16ee00b45b5803b00f20b7c5b78b69061603245ba816d1012019c0c78085168a29940ca408596e6024c04282ff16e6022c48a8093031e0f942498411160a1462042c3fb0fda24042a8821f10a501be04c803b00f20b7c5b78b75017e2dcc25a803b00f22dd416f8b6f061602fc5b9808b010a1efc03780ad09c61c02056cb4513560744408815503ee031a042c007007601e45ba82df16de2d1405f8b730116024c4d580df01aa08c42b48277015a021420883ef160a01340aa40df807601e45ba82df16de02fc06f84e30e01037e5b980c900f2001c16f8b6f168a2dd401d823105da0bcc063864b091617a457240d580f20b7c5b78b7509c61c02063cb45135607443198349101a0a1446740bf968a29940ca409980f2150c5b481310192011c03c8b75005a2dac16f8b6f0a7204942368b4500762da409880c905be2dbc2a8869909c61c02041cb6f0a2d01e603c8b7b0c961424316833280f32dec24780ea80cf12e425a82128077003c117803b0e7e27545b6403b96d201e4063802d16d600ec0418b7300122db201dcb7516d2031c3a3800f00760b14271403b801e2da406388831c2a00b46c588751a320cdc2e281371a06019c53f82cd034a3ad4571800b077a1ab403c8f070132177474f87d90c5205145b5874703e621a45bb8a1f037e1abc01d864b16ea08bc05f8b7308261b6a05fc5dd0c9617e43d680bf0c5a139a05fcf7116ee192c0698ef114aa3c4436d847310361f345208f83057102660078b69018e01e45bb864b16ea08bc1c785090c5a2b945b986f311d20264581832501d62db204ccb730a120e3c5bb864b0e8e003c5138a2b143e00b45b587051596078a03cc07916ed025e269812480f32da40638747001e2dec2718b750e0100be2718b7a801f003c5138a2b143e034c0168b6b005e2ddc04b800f045a192c0178079064a123c20e841f02122db204bcb7b012e073c2a184b50fa60bdc1728b6f0e8e1f3440d803b037d025e5bb802f16ea003c5138a2b145a034c0168b6b16f6073c25a80970e7e1cf45b7870b0bc217ac1728653044e1cb416b80ad078a07141f74097801e00b408b8b7b16d6289c0178a2b039e12d45bb85430c6628b450f8a2316d2031c04587470b4a1c2c2f0872d16da0c2c0c7828f0142027404b86111229025e5bb870b16d62b1c1d6897111fe037c3a982e70eaa1a5c41782f30fb60c6c05a867f05ee13b42a082ce80f3289c515802d16d60f3c0e7402f8e8a1ce4143400f822e03d45bd84b9071e18cc5138a2d01a605ec5b480c70e8a1d1c0d18191017e2dcc0458079066a0cec5bb853b0e1618fc396802f001e159c0c34079817e2dcc0c880d3097205ec5b4811701ea2dec06387470e8a21ac096838f0c66289c516809702f62da407a8b7b017e2dcc06387470e8a21ac09684b9071e289c51680d3005a2dac09783e7013202743e4845305d606a42b2889f16ee035438584830e5a01e204bcb770e1618fc320872d08c2110c2498411012e16cc2df802f08ae041c0bf409781a612e40d1886b071e063417a82eb054a169c0bf83c50ace025a0c6c08b0972068c425837f098a0eec2b38133031a0d6c06e855c830f0ac41704107910e0bac1bf402f83460bcc04b81870ace0f140178905020e040414740bf82f62da407a80c70e8e1d145138a2d017e2dda0c8c17b16d203d406387470e8a289c516809316e602fc5bb417b8e7e0a0c5b7412d822e03d45bd8633144e28b4069850f0c822ddc58f863f141a2dcc286850b16ea) (q (ReplayFast.packedGroup 6 0x2dda06ecb67023e233c074850f01e6080c2b68117088603b406e855a846b2d9c00381970dda20420f9c031112e05bc01f41e784ba092c1618152838f3bcc0c68a5902a6071c11981e682f718a40f9404d809a05ea056c04d015904be026812e82ef01340bb4195809a0652118c04d054d08b602682728243013409041d1809a07420acc04d02b10556026815482a301340a84149809a0522112c04d025d04b6026812c81e70134079411b809a046a08cc04d023102e602680b88447013428a4221809a13fa070c04d01c1036602680d8822f013408b4109809a042210fc04d0e05041e0268106820b01340824101809a040210dc04d079103de02680f681d7013407540e5809a039206fc04d01bd035602680d4818f0134063402f809a00ba05fc04d017d02f602680bc816b013405a40a7809a029a10ac04d0645029602680a4813f013404f4099809a0262048c04d0121084e02688fc8413013419f4085809a0212041c04d010502060268080840f0134486407d809a01f203dc04d00f501e60268078823f013408f4205809a1932101c04d0c8101be026806e83ef3e0c0cd41f58cce17240a2406180c22dca088cf07022107ce11d81b083cf0f340f0414d852a1f2c0a64111822217720dfc237037d078654686fb04e200320b6ceb51d3e17743ec81bc80eb2dac38d807482af071c060c157033e0304006416382b6012c0fe41139d3e171c12382371de6002412c404d809a2de207ac16d16e902263e7816307c501b66d08174809b08b4026864b00da26dc5b6404d8c961474284864b0c5a2db407a841d083e2ddc089856d16ea07845b9822d07ee25c447f818f075a2d9c48e838f074611f43a0874f0112013419c88e911822dac3cf82a883c723a44c0877314a20cf20f0c4130c1506660cc8b6c83bf3cc4131823d0d9a1bd4006825113ba242478387ac83af18cc0c78560839f06a40f0416d8bf22a520a2cb751e0e0512029c18d00a5012612289a70091058e319816280c33bc403040898d6e073c026cb69061608b4064804d061e0b72026c1270a12044c316818f0ac2180c4678133024a011c02682f3011205b20e7ca6d16e9072e47f8970838b00343ea8250837f3c440e541bd8c5204420a2c241028a17e432841a59d6a098c52c811082bb1bd40d2412b82ba04aa0d8cef31e0e09120d4cded0ffd03f607e8387088102b605680bf0c990696137800c83470a6c531413d8d9a04f20cdc6f5033504f637a813c833709ac00640b18c5202c43ec8ef300123ad209ec26d001904ae128800d801a04ac09e407580ea2daa0c9c007032505360a68b66832b045c1a08b7a832318b43068b7a822304445ba418d856a045209cc03b0271061e3f08ab70c3d003600682b6830710442b3417f809e0e5209acda116da001c6ec837482530af45b3400d826a0034094417b96f621444c74177868e2dea095c00d025504860908b7a82db003432e41598e022dea0aac6d716f505462a18b7a829314045bd412f84122dea096c5e716f5046e2308b7a823318945bd40e181c22dea06cc0d916f5045e5068b7a822700342f9410992c62dea083c85516f504164078b7a82031c545bd40f78d6a2dea07ac00d066503ae2978b7a81cb146c5bd40df896e2dea06ac4df16f5031e2648b7a817f2cc45bd40bd94f62dea05acaf116f502b658a8b7a814f30f45bd40a593622dea04fcb3316f5026657a8b7a812321445bd408596322dea041ca7d16f5020661f8b7a80fb2d045bd407b96862dea03ccc2d16f501be4278b7a80db0034192406194aa014e0298b74801b00345bc40539e0e17e45274045846203ba014cac70d5e1392013cb6d02b20c2c1d3400d8c5a14243258029001a192c01385d716d500a65728b72804f003418c8b6f00122db2006cb6d001a2d9c11a8b7514ca0f3c5b98b4500760652006c0270a12192c5b383cf16e6003400a80170742262419685750bb623fc5bb86b7005216bc2a28b6b16d22b1c5b382350c962dac4228b77079e2dcc3ba8b75031e18b428480d902421c3c1d6866b15ee0112014c00d002a192c00b8b671312176c35b801116ee1424116862d0b96180c01383a1065a23fc2fd83cf16e615d44248053158e00a432584be8053192c284862d079e2dcc3ba85ad108a2ddc116818f075a046c2a585d10b1e011457b866b0052163400d82da80a7142432584bf16d501165b3823516e603845bb88e90eea2dd432581df0eee2abc5598029099219ac4fe8b3312f20d8a014c22d03ea22f400c82da801b0f3c5b98b6716ea0114014864b071e0034084402980a60f3c5b9877516ea08b431685090c96004c0d3874d03722dac0b98b77057612b458f88e915ee00a4182879f075a23fc55b87f908060d32029c76700a62d9c3b383cf16e608d40308309010e107c2a68b6916ee03640904061960a03da029cb6b035a2ddc4748b1f01ee2d9c0038b6b05de0f3c5b9822d031e18b42848087083e153404087ab0052155c5b480a111fe1a544678af700f60bca022c3cf16e62dd432584ab058a246c0d68b0516d60c2437f400d96ce003400980cd0811009e31685090c962b943168509004d00a6316850912e1009e4b8834f016e0d2c1b340258dba0392007c22f16ce003c013822d16f626ac1178b45093a063c012830b051e2d9c01680c900de) (ReplayFast.packedGroup 6 0x2d9c5bc82df16de00545b58b7700122dcc0c786330f6a004a025cb6716f20b7c00a8b6f03aa2dac5bb800916e62dd40e685e501aa037a021c02f105900ee5b38051007600546c58b7905be2dbc0138d17066e385428280071bb2368456b826916d62ddc0048b730086012c04984b50e8614a40dc83ef002500ee5b3818d002a362c5bc82df16de009c68b83371c2a14140038dd91b422b5c1348b6b00122dcc00d801d029e010c2ee8f7110ea032c42f8a7f0d923bcc5ba810d00c60c5c1f78767070a3a7c0fa87c31a061b3453a8f830075018e03180508077171c01d406396ce2de416f8b6f002a2dac5bb810d019a063c00e801b00320e6c582853701f208d2028cb67031a00545b58d8b16f20b7c5b780271a2e0cdc70a8505000e37646d08ad704d200245b9801b003a053c2ee8f7110ea032c42f8a7f0d923bcc5ba81fb1d3e07d43e18d030d9a29d42e38f83007501160288b66802b2d9c0c6804511ba007c7b88b7905be38540038dd9026a025400a8b7300120d0c42f8a7f0d922ddc0d486ad040e36341cd8da11de208441ce8b751e0e009c10982991a2e1b3456b81af0bde092c1618063025a2064165818080c7063c0718356808b2d9c7b88b7905be38540038dd9026a025400a8b7300120d0c42f8a7f0d9206a43568d8d03ba3684778821114f2009c68b8f8315ae17bc12581c6802b2de45b38007002a063c1ce850f034e0fbc1cd86d90c9206b42d4806b0126077402283310f6a14ec3138063011e2d9c177828b051a061413e408f811e0bcc35382890391018e2da81ad0a92013c5b68729170a23440914045801e2d9c0038015031e0e7428781a707de06b41cd85a90b6a1b64324806b096a0bbc2b3835502e2134409f401596ce003c1cd801501f20e7407f8915097d00560078b67000e06b41cd8b77012612d41ce82ef16ea0054111856d040e25740b2816b07de10940ca8109023607740e182f30ace0114027845301761524304401596ce001c0d6839d045e07740318b67082200541cd82ef122a07341ef823909da065c13e856d1371018e0078b67000e0bbc1ce822f02e201ac0d6839b096a06bc1f7842506aa134410783dd0a51013e0318b66808b2d9c5b98093096a0f640c1855480272d9c5bc8b6d0126063c1cd84b516ea07540228317002608a4286874d037214dc1f2816101f208d414f8121014a024439b830301d901160078b67031a3e0c5bc8b6d05be38540138d171b160cdc3c485c5000e376442f8a7f0d921ab47b88b6307363bcc25a8f0716ea1d9c12183550c8a1344027818d16ce13445bc86451f062db416f8e15004e345c6c583370f1217140038dd910be29fc36486ad1ee22d8c1518da115ae3bcc25a8f0716ea075418487170456026c022823301862dd4276812101060d12061c9330332030c5b38b7905be38540038dd90bde068a061c2450d9a1bd4006825113ba24243d681111e3e283c22c898b1bda030a022cb670142134435b8b790c8a024c5b6818f16c6001c25a8445089213b4073804516da25b429d828102c5011613d832b05d604ec5b38b630c8a001c049827b05d60bdc13c84ed01f2063c5ba81d50b3e05bc0378ac7008a04bc06a82d300c904ee0bf8b6d02760a340ad812282ff08542ac855b0a1e0b4c33f8ac6809f0e9c1708b0505fa05fc02788c91d3e14a43e182450d9a1bd4006825113ba24243d68f1d1e3e23740b3845902b508d65b38b7916da0b7c5ba81d505e600fc1838217024108ce53c80f31191085626886b716da23fc1eb80c70a5211740ad85e283ff2d9c5b680071a2e362c19b8b7905be38546ec81a91bda1e242e2885f14fe0a8c6d081a313de340c00240f796ea0852019cb670066023453c403396ce2dcc103821305de03240198b6716e6081c10982ef0192281414980f703fe29e2019c7c914f229140198254842f0244150421580de02440904027801e2d9c5bc821507a6104420a8026842b2de42108b7283ab2de45b481d508422dca0eacb79001e2d9c5b483d3082207520fcc069027907662e38066838f0b0c09ec18d009203d409e41c59b42095a0decb671bb20bc20c6cf31001f2de45b3800f16de0b7c5b641579de62954119815683032dd47c1803a82a32d9c00c801d00e9016e5718f0716ea063452c81e71e22019c48488ed00b603020a4c7d900cd050e2ee8b6f001e3cc470a82310546113209ccb67071e03140ec839682632d9c0088017074221f208fcb67073607ec29b87fd12290376522819a801f003c5b640679e0e05140de813c80773dc45bb8f070222242406089dd01fa1bec0e2402d842e071a007cb7716f22dd4033802d16d61cfc10a803b023e003c0a481590bca07e401781d1060618cc408818f01b9049611a81d081bf000405b80bb005e037c0e84045808a2d9a033c12516ce063c5bc8b7516ee003c0a88b69061600ec08f84b50272022c03383a3091e0e843888915160a06041f287ec824b2dcc5b38b75023e04e45bc404584f60cac17b814280772dd45b38b7716f2003c0928b67042a047c5bc803b0f4e07e40168b6b16ee05640a885e5005e0c0c0c78031022e1b84022412596d204c402380c9024a121403341a38496098c0d182c284330a6413381a380123bca0a5c1610e99045e3df803e81e72d9c17582190296068a076c6a903a2))) (q (ReplayFast.packedGroup 6 0xa5c0508073014618c406382f30152115402c856f00aa07f2018cb6716e6001425a841101260ffc03d8b6d031e0c1c12680450dc200c40774045802a2d9c0c68007004e03245b68b79000a2dcc20885dd096a0cd44998f0716ea04341d083df1de6034470a8d170f12032c3428a7f1b42095c0d4806915c620646c58ad7008a242404781a4808b00540c68b67000e009c0648da11a2e2b5c0688e150f12032c12b82011de61a1453f81a900d206c47b886cd16ee03040228f11022a17bc389812b1f062772047c7ad033a17ba022cb67031a0a8c013800701922da46f68da11a2e034470a8ef316e621cc1a88f1f11ba1b1402281ef0206340a002cd0300f62d9c01382a3002a001c0c680c916da1d9c0c48b79019a2c14067856701a2385468b87890196368412b82011de61a1453f81a900d206c47b886cd1bda0c1c0d7814b000a00fc4f78a5903ce045448480c116ea0ca44398f071e2101ee5bb8d0316ce009c1518015000e06345bc808f16da033403d8f7101a238540648d170f12032c6d0825704023bcc42f8a7f035201a40d886cd1bda2c143b380f9035e168c0028e9f16ea27bc2ee87d904b2055a03dc00f16ce03440648b79011e2db407c80d316d22dcc1d084111ee23e0c17d810d16d60f7c0808d0302522d9c003818d004e00ec00a80d11c2a032468b87890196368412b82011de6217c53f8d8b15ae06f403481b10d9a2db403d807d0326016c2ee408f96ce03245b48b7716ea2d9c2bb803b00de02440478b671b422db406780cd16f208447b88095071e204a04acb67007600540c68007004e032468b87890196002c34280d11c2a29fc1058ef304ae06a403481b10d9a37b403780911d3e177409087d91b1a055c0db408f96d60482042c02716ce362c19b81a91c2a0b7c5b640818076143c48a82ff0171018e01387890196217c53f83271c2901465b380571a05012e53f803d849e04f201dcb6716de089c5b689d516f1009e0948dd8802b3ad4003c00716d9004e0c68dd91de22dcc7b88b7700d203d409e89090e26290406085ef007a2964030400992120184060400796ce06345bc82df1c2a001c6ec80151b1621d40658b6f004e345c19b885f14fe1b245b580091de62dcc7838b771ee2368456b8f8303521ab400982f50c2e19140f4808f001a0864366401396ce2de416f801516de2dac5bb81d501ee2d9c025817916f20b7c00a8b6f16d60754009803b0e6e2ddc5ba81208097003c5b3818d16f20b7c70a80071bb200546c5887501962dbc0138d17066e217c53f81a9054637b46d081d5002600ec681800513de092c611873716ee2dd4053809b00c6080c0428b6b00122dcc0288415031e18cc3da80bf013e1b243568f83096a012c3b58f710126239c3aa8105062e0bdc44e83a707760bf474f831d0de2076201dcb67000e2de400a8b6b05be2dbc0048b7300c6026c5ba80a70e5a362c0138d17066e38546ec81a900a210545bb818f0c661ed401d8303074e08a428688cf0249018e5b38b79002a2dac16f8b6f00122dcc0038d8b004e345c19b8e151bb206a4028841516ee063c31987b5013600ec0ea850f017a020c04c88cf11ce0c0c4088229074d004e04d8b77014a020404a8b67001e2de416f8b6f03aa2ddc2878007002a362c0138d17066e38546ec81a916d600245b98da1096a012c3b58f7107363c1c5ba821f0cae004c19884d103f607346818062812b081404a40a581362dd40528b6716f20b7c00a8b6f01362dac5bb81d50156003c5b3856d000e00546c58b7905be2dbc0138d17066e38546ec81a91b422dac0048b73096a012c3b58f7116ee024c0ea8f0716ea087c32b8013032a046c26883ff00c6340a055c1d101ed029611180948137003c0c68b671f0600546c58b7905be2dbc0138d171b422b5c5b58b7700122dcc7b88e15000e376443a80cb066e217c53f86c91de60e6c78380f901fe047c0478e9f0cce0a64366800d96ce063474f82df1c2a2dbc0038dd903521f0c3d6890901822774439819f1e22003408982510e2617ba047c00f16ce00ec5ba832916f200545b582df16de00245b988290cb63c7425a804b0ed6001c049839b01fe04c424f853708521434047856f05ea02aa04acb6716ee2de416f801516de2dac0ea80f6811f2de4582831505c1012e5b3800f009603347b880151b162de416f8b6f004e345c19b8b6b00122dcc0ea8e1507363c1c5ba800716c6043408f8537082207341a983311b422b5c68181bd00c72d9c0c682df1c2a001c6ec88750196217c53f86c91d3e199c77987c303621b3456b8b73012612d45b782a31bda064c03181130b8e11240a98f111212030443981bf1e3e2374022827e80c72d9c0c682df1c2a2dbc0038dd90c2e184c2198f1d0f5a242406088731e22044c3be85ee80972d9c0c68b7905be38540038dd9002a362c43a80cb16de009c68b833710be29fc36481d501a62dac07c81a90d5a37b42488f7116ee00247798b7307363c1c5ba82a31b422b5c086804b062e020c072806f100e1f6c07581ff0ece088c16881011a0622a40d8833103f6073410488bb0d9a064c74f811309da1bc456385c702a619fc0ab890904a607c41d280c109f203f2025cb6716f20b7c5b7801516d62ddc0048b731b16009c68b8e15000e376419b80f903521244025801280a3) (q (ReplayFast.packedGroup 6 0x217c53f89c91b42007400d814f0a0a006468180d90bba002c1db86df1ee2083402e805f1b1616c413487d9016205ec366800900762d9c0028b770bca246c5b4802b0b4100260838037000a2d9c0c685a101ea12d4004403796d2345c16080358226054c4848b7502423e0c02680dc80632ddc1038004804700540038023000900b60038015000a29fc011c20b03f100460138010803f2d9c5b480c901e6011c04b8b84802f009c002800710be0804025400596da009c5b38b7905be385400281a91b4205d2008cd03006a16f2002cb67002a001c1518027031a3e0c6f6814116f20b7c70a800d14fe082c779806903622b8c7838b750046005400380270546003c5b3818d1b422de40c78f831bda050416f8e15001a29fc1058ef300d206c47838b75000a2dcc25a838f1ee21b3400f8021005a004400b813108220cd4018850b0bea19143248933065a184c304810b0b661594394855f02ce23443d6807f1212154c7c8819a805b00540038027054606345b38ded02822de416f8e15001a29fc1058ef300d206c47b886cd16ee3e0c0028b73012612d401f80371a2e00b400a80070546009c5b38da116f23bcc16f8e15001a29fc0348f071bda00145b98093096a054c3d6811511ba27bc0f7899115ae362c177803901e100b6484819b005a3e447c98d8b0afe0bbc0358039078e03ec324814c807f2d9c00a818d1b42007c5bc838f1de60b7c70a800d14fe01a47838b7516e6206416c86091b16191432485b3005a24240dd87ac804705b40af890916ee3c441e681e110e63c7478f88dd142a29140cd8f70804306347838b75003a008c010832914f2057201bcb7916e6022c3088914805b00545b382a3031a001c0138da1003e37b40a08b7905be38540068a7f04163bcc03481b11ee21b345bb818f1f063c1c5ba80c103363e447c987130faa15fc1c388731e2204542f78ad71a2e0c2c44a82e90c220274270401f8546003c5b38027002a001c0c68ded02822de416f8e15001a29fc1058ef300d206c47b886cd031e3e0c783800516e6024c25a81c1035a06e41f783f11b161914324859f07ca007c00a8007004e0a8c0078b67031a2dcc25a818f16f206e40e083ef012600141f8859f07ca192432281ad1b160e3c2fa8ded02820b7c70a800d14fe082c779806903623dc43668f83066a00c406b89330c26042c01680070546009c7838ded1de6054c3d6811511ba27bc0f789910b6100b6484819b1f22161411985530e5201fa00fcb050ace022c3d58d1703de2b5c2f78a59022a079c78889090182066c439865b0465003609a8684800b3e0c5b68037003e00ec5b3803716da2ddc7c180c916d22dd40028807101203540068633005a03e40e88091024100b60138b67002a001c0c68f0701a238540648d170f12032c002885f14fe2b8c7b88b7716f22dd408682010d921efc06780cd1de60b6428c8e9f07421c442ee87d90ace052c118867700cd00365b38b73096a2de45b6818f021a024c002803f07ca00dc7c1856112e22d9c01d8b6d16ea2de408681cb000a201c40480d5031e36840648b6914da1efc06980cf019a2dcc25a800d045e08a42b38711000202dc5858755126603e438783030d2e045c2af80b30fe500365b3803b01922da45ba8005100e202406a8b79021a072c0c78a6d001a0c1c08b85b6801b2d9c01d8005101230ac5bc810d01a6033c066804316ce00ec0648b6916ea0014403880901aa2de408681cb1e0e1efc30487f716ee063c53680d116e6024c25a8173008a001c5b3818d004e0a8c00a80c91a2e2de400287bf021a18240ed8d8b15ae02bc0a78ded1ee2034470a8789019607141008ef310be29fc03481b10d9a2ddc5ba8ab7156a0e1c16a800d0bde340c1fe802c808b0894276811b088a19f4130821b0ba6085c05a866a80871d343a087110002010c585401f96d6001c0138b67002a06345bc80cd035e1c440688e150192345c3c480cb10be29fc5718f710402033c40980551d3e006c00f85dd0fb2011202ac02716ce001c00a818d1e0e2de406681af0e223dc40688e150192345c3c480cb04023bcc42f8a7f00d206c43668ae316ee2dd406788131d3e057c0b685dd0fb23c44484806701821f543de404594f2019a01fc48d09222c2a01bc02716ce032468b81c501a238540d4403196ce2dcc0498796800b00540138007031a2d9c0688e150192345c3c480cb00f6368412b82011de61a1453f81a900d206c45b68f710d9a0c1c5bc818f000a3a7c2ee87d916ea00c4282803f035a362c56b85ef04b2055a018cb75002a2d9c0c68007004e3bcc0688e150192345c3c480cb0d0a29fc6d08257035201a4002815f02a6242410081b11ee21b347838f11006200540c6800716ce009c06880050192385468b8da104ae06a474f87d90bba1e2406582010d0a29fc7b88ae3003e29e47c1806680630ca443980c0800b2d9c0038b73000a10445bc83a1021a0f7c0648b6900f62db40c78307019e033404984b5066a0ffc06b8b751266184c30b88ff14da00c4022800716ce009c01d8015031a17740648b6916e600145bc8093096a01ec5b6818f0002034470a8d170f12032c6d0825704023bcc3428a7f035201a40d88f710d9a2ddc45d88b9060e141401f8037035a17946c5802f15ae07cc2f7807d1f06016a022c53b139a) (ReplayFast.packedGroup 6 0x5bc8b6d16ee2dd40ac8031007600140038b6b0002143c00180f90322063c5ba822300de084c040800a800f001c1518005007600c45bb802716ce00540c6800301f200042878b75044601bc1178213032216540c78f831bda050416f8e15001a29fc1058f710bba056404080e300160dc46c6815100ea345c19b8a7901b603a40d4852515c63a7c0a4400380622ddc002803b00022dd4109812d0a16063c28788e902b2000c56380d9116a1ddc0078031000a00ec5bb80d90002084c096850d0a16063c1d187110ace0c24004400f80162454582808105fe01e418985a70c222da453688e7009a1c3c08c81b303160c1c43b886705f2157c0e980768007001c1518005007600c45b3818d004e00542ee800116ea084c096850d0a16063c7c18ded02820b7c70a800d14fe082c7b88b6b1b1a0bbc001838f07461c442cb8e9f0ace038c0f5815113920dc417981451a2e1b3419b81cf0041000e01382a316ee00c4007812916ce00145b581ad042236344748b750bf23c1c000810d1f0637b40a082df1c2a003453f83bd0a1e232c4dc81e50006127c008842f12b900461518b67004e001c002803116ee0b7c000850f1bda38540068a7f02820ef47c18f0716ea17e46c68b6b042206b447489b903ca3bc410e8142801700ec5bb8309045600261b8812116d1000e0038b67096a3bc410e814280032ddc01d8031000a0024001838f10322dac00080251846002c2f2817701b22dd40ac8a6d024200bc3878119040a272c31981cb018d000601d800f16ce00140058003071e20645b580090bca036425c80f900f20b6407f81c103722c141f883ef00021c945ba80d308720b9c47f870f0232272c063400b96ce0014013803b00060e3c40c8d8b10ea032c0088d1710be018c5b5800902ee002c0c782df1c2a02146d08ad7000e00140c68129002a2ddc7b88ef10dc605a403480490d9a3e0c00d80230342004a008c03116ee00ec0028003071e20645b580090bca05dc070818f11d200445b3800f01920e3c25c80f9075212841dc810f1035004601288bb0f1e1e0c3ca806503162dd400d818702b20be401786af036a02b42a3400996ce009c001838f1032362c43a80cb00163e0c16f8e151ee2346419b885f002e009c00a8005000e003c5b38b6916ea17e416f8e1500060e3c40c8d8b10ea032c0058d1900c61b8c0b4833710d6031418580c9026e063c7c185dd1ee2024c09c864503522b8c00482a31bda27bc008400983be3e447c98585001204cc2bd801e802f3bc400b8b770e26001c0138015031a00147b88b750bf23c1c70a8d8b10ea032c0058d1900c61b8c0b482990d9a0cdc0d480691b4203d456b89090bde014c0604017835200b2004cb67000a2da40648f911f2629e42be81270f92027423f843500fe13842a9838c800700145b3800f004e00540c68b7711d2177416f8e151ee23a7c2c480cb00160edc36f800916d606b40d3800316d2346402880c9061606ac03189c91f06063c435811d0c12170400b83ef088e06a43ec806714f2013c464401796ee001c0028b751de200cc01e4003800a000c1098b74800700740138b6716ee00140048b6b035a18243fb818f1f06069c177858901960b7c70a8f71002e00ec0028b67004e001c00a8b77031a23a40048019017a2dac0d686090fee063c7c18d8d0bba3a7c16f8e150b12032c00583b70dbe3dc407c800d14fe2724014800500762ddc32488e90012006405e808311ce2dac0d686090b821fdc0c7863303ae02644b888ff0056000c00d87f880572ddc5b3882f1422023402789810d820b4c2578147000e2ddc5b3800511d22dd453680410c9e1c3c08c82e3137a031a014c1d1005e1b0c5ba801b070629b40d482ad0fb21f5403340178eb22dd400d891d07420e8c3888a6d0ece159c04381e30ff220ac03280a1002d00767c9818d002a009c5b380050bba3a7c16f8e150b12032c00583b70dbe3dc40068a7f1392051436681f7121203d431487d900da06a200bc5931de2005a00dc0050a46022200cc03b16ce04a40188b6b035a18243fb81a705de08840f68673137218cc0eb882f01c62764388822f0eb203e41014009800a00c45bb803b001205dc06c88e9003218cc0eb8971030e23fc01d800516ee23a45ba8a6d02421c3c0638155137a00a42014019804e2d9c5bb803b006200540c68007000a3e0c00485e502ee03642ee8e9f05be38542c480cb00160edc36f8221017a086c473802f040a03e43428a7f0032009c5b3806d05be38540d440198fb22dd478385f90e1e04643028727045900265b38015031a009c0048d030bba3a7c16f8e150b12032c00583b70dbe3dc45b4805710be29fc4e481450d9a06a40028015007606345b38b750bf23c1c43580c91ee21f6405887ad121203040fb80611f223e4c2c28a79096a0f9c2bd87c905d60bd40be4009831e002400c830b116100665b382a3002a063401d80271d3e0b7c70a85890196217c53f89c91b42007400d814f0a0a006468185dd00160edc36f8f7116d2345c03885b9089a1f64058817b0d9a17bc0c6803b000a2ddc0bb80d91ee200d2012cb6700762ddc00280d905be05dc2f2821704360094173400996ce0054013818d007600145bb8e9f05be38542c480cb00da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000a0000040400010000000000040900840000000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000a0000040400010000000000040900840000000a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000a0000040400010000000000040900840000000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 86, 91, 100, 103, 110, 156, 174, 182, 205, 207, 230, 234] 0x4400000a0000040400010000000000040900840000000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
