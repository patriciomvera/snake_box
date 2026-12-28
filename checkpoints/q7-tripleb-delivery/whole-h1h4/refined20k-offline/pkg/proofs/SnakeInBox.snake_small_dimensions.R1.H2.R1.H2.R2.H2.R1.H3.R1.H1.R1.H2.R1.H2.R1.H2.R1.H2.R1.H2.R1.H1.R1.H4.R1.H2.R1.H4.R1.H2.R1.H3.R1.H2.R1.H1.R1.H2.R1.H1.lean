import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1b435863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d44a835) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb4d62234)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be344678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbdd742e6)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14e29451883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d81b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394668c5)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c69897)) (.fork (leaf 0x15623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5)) (.fork (leaf 0x17e2dc53897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4781f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b235462895)) (.fork (leaf 0x12622c41803) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2d459835) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11e80c)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a177) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda1ac2684b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x11e23445883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb6d66234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2ec5589b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2022043f861) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62dc59833) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822f45689d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbfd782ee)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c4748b1)) (.fork (leaf 0x15629c51883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e636c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee39c6b8c7)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee1cc33863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x1962ac45883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xbbd702de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 3 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762cc5583b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b23544a855)) (.fork (leaf 0x18624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744681d) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45b899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc357f2fc)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c4c859)) (.fork (leaf 0x11518f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45b839) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622b448831) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1722dc5a8b3)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1cc31853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xba15426845)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f470881)) (.fork (leaf 0x16a2944a835) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb5d64234)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043f87d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be36c6b8d3)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11d88a)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43584d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69853)) (.fork (leaf 0x1021f43a86d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be35c678c7)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22e454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215422815) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x15626c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10613f) (leaf 0x7)) (.fork (leaf 0x17e2dc53837) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x10615f) (leaf 0xb9d6c236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x131832))) (.fork (.fork (leaf 0xe214426849) (leaf 0x720dc1a833)) (.fork (leaf 0x1762cc5589b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0x18622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2cc4a835) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb1d5c2b6)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44680d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a839) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc2d7e23c)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844e821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722d454839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b859) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1f63cc5d8b3)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31853) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xde1ac2784b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc53837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb7d68236)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2ec5583b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3646a855)) (.fork (leaf 0x2022043c861) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1e62ec59893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x103145) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc0d7a2f2)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de344678cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762dc598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be36c678cb)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5702e)) (.fork (leaf 0x16e29c4b837) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xbcd722e2)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x13224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722d452895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c71867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a804)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b454831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x104159) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc4581300)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3446688d)) (.fork (leaf 0xde1b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x11018f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc4c839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc33837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e22c456891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17a2ec568ab)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20230440841)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb5563234)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0x10216d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63d4798d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762dc59833) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2844e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11d80a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x15629451883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c69893)) (.fork (leaf 0x104a07) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3946a8c5)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x85)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb956b236)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235462855)) (.fork (leaf 0x14622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16a2cc52835) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x17a2744a88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb155b2b4)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744680d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13c848))) (.fork (.fork (leaf 0x10a163) (leaf 0x11e88c)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a3144684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227448821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x10c177) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc5b8b3)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023e460881)) (.fork (leaf 0x17e2e45b897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4d897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11b806)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba3646a895)) (.fork (leaf 0x2022043f841) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1d239c728e3)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x116a2b)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d45689d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc05792f0)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43582d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17a2744d895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1a233c668cb)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762b45588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c69897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5602c)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de33c6588f)) (.fork (leaf 0xde19c2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa3144a855)) (.fork (leaf 0x18628c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2e45a835) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb355f2bc)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23646b859)) (.fork (leaf 0x19e27c4888f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b839) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc3d802fe)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x104177) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c456831) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f460881)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139842))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb6565234)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043f879) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62dc59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722844c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbf57723a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021f43683d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762d459833) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de39c678c7)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde1ac33863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x19626c45883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10ca17) (leaf 0x87)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba56d236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b452825) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec598ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2d459835) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb255d2b8)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f23c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x13623c45883) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238460881)) (.fork (leaf 0x17e2dc598a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb8569236)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c17827)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x20220430841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1722d459835) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2b44e83d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x109145) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc157b2f4)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c6585b)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba35469855)) (.fork (leaf 0x1021fc3785f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10f1fb)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1b235c6a8d3)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10f1ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c72869)) (.fork (leaf 0x17e27c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x108a0f) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62ec5983b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc78881)) (.fork (leaf 0x1722d452835) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c456891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x1722dc54839) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc4d82302)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b7c53b86de864b18fc0fb43238f7e237a18cca7310f2237a181ca1305ef06b456e42f580122a545088a7115750bce4278b9710a50bc65728a471752290a175c983130a07da172c85f10b207ea171c341067a237c170ca7315c90b7e276885f10290b765408ade85ab23bc16a42d987620e5c16bc347069207ba165c2cb118a0b5647981fa85a7049c09481f8859b21dc43d81f685972b8c460818311890b2619f833b03dd0b1e1828246858b0d141a181ee85873dc47c042438486374a15ec2431ba10aee1218dce8573090c6e642b78486372a10ac21519d10ace10a8ce68563085467242ab842a338a154c21519c108a61148cda854f08a466c42998452335a14ac22919a90a1e1148cd2845b08b465e4275845a32ea131c22d197109861168cb684bf08b465a425d801632b212dc23918ad096611c8c5484af08e4629425584723142129c22b186908c61188c2484a308c461142338466305a11dc2331829089e603823b044e2fe2127c23b17e9093656b850084972b44175424994e61f044e4424787520e5a122c7a913b61f62121cdc700023722120c6ed0dde1bc437981fb10e221cc578423f83522b7211ac08b010108be6168c2f013314fc04c8ae2845b32c41018cb28453333c66882258c822b7a10bccbf1656330210accdd040e337a071c58301c62b82084cc9d19362c9463840ff81fe321a005c00b192e321c108800b046e08e464b8109188e315c634800b047208ac64b8109193231f463f8c7118ca315411f8c448423316c5918c5c8213321c61e8b15187d002e12081090472316411b8c4b046a30ec1188c2b042e08541128229045a08440058f7f1efa2eea005c00b179108461088bd6845b08b45f0422984522fba112c22517fd085610a8c0e842f08bc60e4109847208dc1158231046631b46378c5b18ba315c6238c49187a30dc6128c170212089c10b8bf717f22fcc5f380b117c904266038c010211090611c8237045632046418c71047a31a462b8c49047f30d46168b0f185d08f66388c5b163a317211dc23b17c607f45f2423b842e2f9a11ccc4d040a313a11bc22b046a30e2115c237047208ac11382171812302c6018bf717f22fcc5f380af17c908e61198c18846f08c46134235846a08cc1178c1a846b08c461442339822000c6094231983e07fc610422f842a08ac6064215844a08545fe4225845208945f64229845a08a45ef422d845a08bc7be8f7b177108be0058bc6845b08445ea422b842a089c5fd4215844a08545f54225845208945ee4229845208ac7bd8f79176d08ae0058bc4845308445e94227842a085c5f44215844a08545ed4225844a089c7bc8f771769089e0058bc2844b08445e84217842a2f6410b82251eea3dcc5d8422580162efa10bc2111799085610a82171eee3dd45d9421780162f0210acbcf04232b545e5400b95a22ef2004c00916c2002a107c00916be002a106c00916ba002a105c00916b6002a104c00916aa002a003c0091686002a002c0051602001a103c00515fe001a102c00515fa001a001c00515f6001a000c00115f2000a101c00115ee000a0ffc00115ea000a0fec00115e6000a0fdcad715a62bb20fccad515a22baa0fbcad315ae2ba20f7cad115aa2b9a0f6c00b159e00220f5c00b159a00220f4c00b158600220f3cab90015076655b800a83af2acc00541d5955e002a0e9caa900150746552800a83932a2400541b5950e002a0d5ca150015069e4b6800a83431f5c00341938faa001a0c8c7d3000d063e3e8800683071f3c003417f8f92001a0bec7c7000d05e63e2800682ef1e5400141758f22000a0b9c78d001505c63c4800a82df1e1c005416d8caa001a0b5c653000d05a6328800682cf193c00341658c9a001a0b1c64b000d0586323800682bf1914003415d8c86001a0acc6210005055630c800282a7184c001414f8c22000a0a6c56b000d05062b48006827f159c003413d8aca001a09dc563000d04ce2b08006825f157c00341258aba001a090c55b000d046e2ac8006822f149400141158a46000a089c51f0005043e28e8002820f146400341018a2e001a07dc515000d03d6289800681e7143c00340ef8a1a001a060c50b000d02fe2848006817b141c00340bb89b2000a05cc4d7000502de26a8002816b134400140b3899e000a058c4cb000502be2648002815b001c26380048157001c26280048153001c2618004814f001c2608004814b001c25f80048147001c25e80048143000c25d8000813f000c25c8000813b000c25b8000812f000c25a8000811f000c25980008107000c258800080ff1274004407d891e002203dc48d001101e6220800880ef0f74004407387b60022038c2f3000901be16e800080db0b64004406b82f20012034c1770009019e0ba800480cb05cc002406382e20012030c16f0009017e0b6800480a705ac002404f82d20012026c167000901160a08000807704fc0004039827a000201bc0bf000900d605d8004806301f4000402f80f60002016c079000100ae0388004805301bc002402780d20012012c0290001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x326c64e8ca70bee321c6458c750466316c0718c5c8197167c12b8c870422167c065823318ee317c12a8557045e094411d856d049e2fc45828bf2842331c463a82110465032e62d80cb18b916ae74484c11d1506560ca8ada861b0c3418981ee8b532b9453a86a10a31169e06f80db03dd0ede1db893107310c663e08318888313bc22045a595360e522b6c56d1809095e12b8c8e8ac315847a245a38ac23d0a2cfc257192108be1178c308aaf155c620459d95c61eb44a288c08b3703940ee85428b332b8c1db85938f5a2322198ce37066238e22a1c1ff067e150a2c8cd6f0dea35c22c3ce8911ea3a2a2c2cd6f0df635c22c1c00503f115de6d6822d1b5515d671b88611c7115c636f8ade8adf0e5458d839e8a5f0f9426dc42f04b9110e172852f03f50f0e0708288836306c456e42d187362d1c1ca425d881e2d24203425991e223b4578425387460f0c1cf423d95be154c1934239886a104a11bc4e7102108b61688adc84572b8414b827e845307cc0f881ee842f110c572421586e623d4571414b83fa136a07fc14b0c6e2b6a07ccadf0c7a1bbc371400b842e15bc10a822904623334116825904a6002c1158237047232b464d8caf18b608f407c8c5d193a166461740f9986a312407f8c5b193630f407c40ff98ae311462a8c6b18fa03fc649425384a6319412e810918f1096612e810904b231f464a800b195d15be6758cf4842f3424683856f19ee085c67c456f8462332415382b304eb33ac679423184ea15bc12b8c950462096463f456f9956095c6478c87195232745938c9a84af08c463d8c79047a08ce1138c608463089c1298c66844f095c2b78571046208cc2b682268ae308bc619456f8aae310a2b6cc0100ba300a2b5cdb9000e36ea2b4cdf3000a37d22b3ce010fc2380a2b2ceb7079e3ae22b1cf17140e3c522b0cf4108e23cfa2afcf61041e3d8a12dcf6900123daa12cc25318d6096c2ab8237188d094e12c855f045e094a2afc557188915766f287c31bcd156e56e81bb00a20bda2accd6f04e635c22abcc3d066630fa2aacc9b193a182c30281fa8a9338c47228e471c6e38e47158b4f1c45150e0468080835b138c2df41a98fca24e42728810809f2b740d4804f0359150649c84ef0fc6204229fcae514b21a3c523452f8f4e2062293c6f10dde0b92291c8630a45149629b86c88a4721a40fd4521910e14cc294451f933e2e4c4d0451d917e2b8a28ccae5147e2e8c5234517806e00d410f445f88be2b9228ac66f15b511c652d847115c9144e2f881fa8a23295c4ba8a488a1f03841cc450d882a1064577450b8f8223a2284c41d0811141e56d8149036e066a068c0f70ec6012456d405d80ba2b72066c0cd01a207ba282c3ed07d607ba280c41708362bba27fcae3118a2e4c46344f791822b8a0d0c8e90342237a26cc6070c122bc226bc9dd13b2275c4ed81fb0c02180c57844d59df6277c77e44d3881e2d3420444d1824607ec00282d2899f18343078af0899b14cc2df44cb8d0619fc57844c98d021a1c57844c78fc607da262cae10eee1a843a744c38ec61d2a260c90511fe07ea25fc70115e112f64f089e315e112ee17288128973349469d433795be18f419b44b78a8e1b9225ac63f093d12ce4748b7111c512c61f0842d080d12be4648ae2895b0f84255c42f080d12a64748b7311cd129e1c381830b7909fe13f8ae0894b2b7c53a863d0dbe1b9c2a6816d093d128656e81b3165e0bda24fca7505d612764e68b9713a1108e2118ada879705541e5449b8c7e0d5a24bcadf15b60f7c21186e6892b1964248c62b0c45082e794820b1e5512362468af0891f2a5c55d448d91fa23a2245c62b03ed068609781a0883f1f04539841e87831d8c1e0448994862e34524448387322d441ca44819cb639c223fcec304123b12226cf4b089911f65a9846087731ba456f437f902621641dc837e88f32b842c08a9b0e9d113e445889507290f9e1f38f54889b0f9c7a9444593b2275c578444388c62ce422d428195c20a0459b827c88831d8c2b985c082f305e40be880e887f20ec4168812887b19641ed443b952e29c43bd8aba886f2b6c33781630cd910862108ada8863272c5d789ce870f04f41c3442382d205943354387870e07ea1efc3df15b50ff653983fc884305ac0b3866a87a7252c49c839687670e241e983c10765107e1e388de870f0e1c0c8880e881b11bc22f4387827a0e1a200cadd086a0bda1fec7c111bd0fde4088b9b101d0fbe4808af087cf3d3c1068f5087bf05740af866a87bb1ab435581f6878f224c1e343db8e9a2e343a943d9829a07ea1eac6a70d4a07da1e9c7630ae616fa1e8c57b0b7d0e2649c83888797053c33643c7912207da0d9c1b315b90f06570876f03be09fa1dcc13f02ca07ea1dac85b10ba2bc21d9c5bf16ea16f2197c32f15bd060e0a082e503f6060c40743899286252c571833d072d0e1e0c181fa8707239c5d388e0834306840fd4381909a2e6c42542ff8ec60bfa1bfcadb0cd6204c0b482e486bf1eb452b899a86bb0a04570435b96fa0d6a165c2cb15c50d6e31581f70fb61e84408435785d6092213ec27d15c10d360bb81f686732b7c350833794ea1b7a19ac6a115c90cce2ab8ade865f1a8419342ff927216042df42f985fe0be40f7432b83f60b943da885282ff237c0bf88e4864f) (ReplayFast.packedGroup 6 0x1c2e0f281e30d691c26272814a8e0f123c36684e909311c063ce87b10be51bee32d865903ed1bae273814a8dd3051c373c15b02851b960a381428dc729a43d6899c89231964248469795c61eb434b46e183f60b943db88548dbf268c4d087a90dbb18cc0fd46db925a24dc22246d992ee25e40fb46d58f4217ca2a3c5470de21b3e1dc8b810bf91b164bb86c48d9b276c4ee81fa808f2b6c0dd8047032d1b1e18280d3007d1b163d185108d8700f406985d48d832b9423781e508bd1af6571846f011a0d8235dc19d0d7306dc0dd81f88d6f2b6c14f8147032900fe01f85d4877f0efc4a28ae28d6b0c5418b81ee8d6725f44bf81f68d630ed437b82e48d5f25f4354c7bb0be51a5e571893109ed190676e8ef08c3f3b7477642b99da63abc15c461d9d1a3a7a30dce651cfd18667328e788c2f38f4729461584a2389a309ce131c4d15ae7098e2c8acf15ac2b346119aea362a303cd751b2112d625a8d5e8aef35246af45699a92359217cc2f91a75097e12f8d168ac733f468b455d84be344215bccfd1a210a5614a861f1ccd0a5614a861d1ca90a5614a85771c7d0a5612885691c5109462ae8251052a0adc6ee455d8aba3852128c56104a2186c6d145618abe18646c6455f8a06185c6bb4503896a18546b044b5896a184c6a544b585f2184469e42f98552181c69342a984be0aa4689423583fe004c162823484bf0a1c12f8cfe8067003c00681fd00ae0be40194495813a023c25a4493840625fc3558494841f1db410789411416299c55543d79542140a177c3d705dd121e249848686fb124c1be4227844e190211dc227191608ec2b18ca2850f089c143855f1919082e10585608adb15b42b046238416188a341c56d0c4519fe77c8f088ceb3bdc78446739df23c1a338cef71e0d19be76c8ee88cdb3b64773466b9d4e0af2334ce871d35199e7428e9a8cc73a1c74c46619d0a3a6232bce5b1ce519567198e488ca738d472446519c66392a327ce351c9519361588e1e8487365c121464b9b32090a324cd6b1b01191e6b68d828c8b350c6aa400b801634ca321c00b1a6119066458286844f19041138c628c83317c63b425b9eb2096a159cf5704b50a9e7ac8f5c84eb3d5c7ae40cb8196346a127c0cb1a31002e065800b1a3908c61278d008197190413a82b3054e032c1188cca8c83093c6824637849e340a12dcf5b04b50f9e7a683e68ac33cf42b046239e7615822d1cf390b45188679b85a284173c4c105456d9e22082a2b2cf0f0ad9155e7868556857b3ad415e42bb9d660aea23fceb108fe159475e447f88fe3b2230fce510c3b38ec2bbce250ad3157470842b19bc60ac2155cde105550a666ef82988acf376c14a455d856e159c2b48dd90aba37a22b4c5691bed159e2b38e04848736a412142619b4e098212acda504a915ae6d08250856f186c15b856b1b3e15dc6d7456b8ad636f230dcd890c3335cc30bcd5d0c2b351c309cd390c23348c303cd0f0553097c67d4287994208ea12fc5630c0e0aa41438cc3193e097a303cceb19d9158e644855f98be31ca117cbf3045d0b0e5f8822e84b70b0c12d855f1ecd096e12d8f6e85870b0c2b1855f1ec9158e12d8f6c8417082c79385631e39082e1058f308adb15b479285631e3515b61058f2e8aaf155c79185631e31155e1058f2c857b0af42b28ec0857b11fc76642bb8576159475f42bb88fe3b2a15cc2b90aca3aea15cc47f1d8d0ac615882b90aba37c215cc5691bfd0ac62b38e0c85570aac158855d1bdd0ac62b48dfc8557159c705429985320aac2ae8dec855715a46fd42998ace382214ac295053215746f542998ad237e214ac5671c0d090e12182950aee36da14ac56b1b89098615e82610aee36d2130c56b1b85095615d82550aee36ca12ac56b1b81094615c82510aee36c2128c56b1b7d093e12782b10196331c14c424f99d633c211dc23b05560a541308cc4847733ac677422f84aa155c11782510476093c2b645999e3e284c790452192fe18b434c85d086ff04fc1bf44d18aa60ccc2a584d08a2300043f387bd0f3113661d68ae314ae1662040c1ff011202021e7c3cf12160e6a26bc1ff0a4112461018490899b1444572448f93ae276426c84d680130024247443b8af21332122c009087500ae0028244804f00ac0138122893317045b685c683330ebc10784190931065e56d819716520662230c46115c90f2e1e58ada87b70f6c570460388c22b9222dc45b15c9118e2318ae48c031b9c56f45ff8dc62b7a2fec6e515bd17ee3708ade8bf3001c3c745f58cea2b6a1b0c36115c517ce00087988bd7083454645e9800a1f622f3c20f093117963a78ae08bc71d2c57045e191862b8a17ac95905e9176e4628ae28a37000c28d4209841225ca0a1c20302850d8e1b18ae286cb0d94571436986d22b8a1b3c36715c5176610386568baf07fc04045d583fa00ca0d7c1af15b905ee103817a833b067456d4075800601d22e9c19915b5066e0cd8ada8ba3080c31142db800e0b6a2e7c67115b517363358ada8b9719b456d45bd841e2aaa2dcca4315c916ce5238ae48b5b28fc572459f8ea22b82294ca4515c913d65208ae488bb1174572428385062b82142c28515c1128e0ff852884c71d4c57042578e9a2b82119c74915c1084600484a28097012c27a8ada8197098c0658ca50212))) (q (q (ReplayFast.packedGroup 6 0x27ac56e4a2b95c21dc43ad85e4944b24d44954a1f95b60674583819a8b3f0ea4571423395c208cc5bb859e8e9f1a342a8874e8af715ec298868d13f9286e56f8d590b2228666b18d78917f2b6c27788be942f039435a4a15867a11bc2324a0d8c62266a501cae101aa233a353cadf0aa21a9c19349ff911222340fb49fd911a1c162a884a28b0b35bc6b885850e0a2bc24fccd7f1ab2358a266ca73099927de271814a93e715343f981fa93e324e427785c087b305842fe83d911c5030e06180c503dd27b64998ee293d710d411f47618ec228042de49e98a7207ea4f3c5970b2a07da4f2c33311bd278e07f899893c3254c46f49d1844a050a261cae10df6130a4d8c097010626c457049bb8eee15c24dbca5712ea26ba4dac75f0a7a16fa4d3cadb083a269a4d8c75d0df6178a4d7c99d16fa268a4d4c6a114ea292a4d3c049032926963df85f2930f2964525498195ba06bc58481b092e7051c14f821c92e31f8c36a48dd95c208b446e870c8a17254c285496f8f72238a17fc4ef05fd25b64ba8a73149525564ba895492d7179411681b292d311e44b2c22d05ed258e1b28369011a0b9c0f7495981260d924aaca73078e292a4a8c5751c81064640c8749032207ea2f7ca750b59144e2f7851280c708740318220825b04ac0968aee8d832b944a883ed0d8214124a8cae508de180c23181e305891b0616286c090e70b243c8458b8b16196c27e86ea90e311bc1b048438d661b523c1c93f12922bc22cccae310861782161c5991dea19fc461878284630b0c6868add15b633e440282311a2a34a2335c5990f0515b62cc856c8c6f21c433542b990e621c415c45578b32155a23fc87108fd159e161863684a31f542b3422f85861f5411782511c590a663ea82988abf0b0c117855f1b210aae3ea82aa8c9b1f54326424f8586093a4a6c2c30461097e11782c304bd032e16180ca852b08bc3ea82c3052a39e230ac22f05861f5430a44b5858608bc25a4503858608bc281455d845e0b0c2ae4561858608bc2b04947845e0b0c2af8d8a85f30b0c11782f885530b0c11782a8850f0b0c117828682130b0c11781088c8b002c32246838b321a0a105c5990415188e2cc86228acb16642b2466f90e619ba336c8730cd90aee43882ba857b21c475482bc927721cc76a493390e63b5a497c5790afa07da496c9490b7924660fd86cd0f6e273a48bca13080d1fbe3de87ee8bb717845c785da922310bc0ad823e9047295c411411f8192047a486cadb0bea2df428a490b886a101a484cd6f04e235c2180c301060e07ba483cae50d4229dc2d648dd8d422b7a46cc54b11c5233e570829104fd17de64e85f71935232636689750939231e4ba86cd134123160fd87b30341230e26a8f0291831eac0fd48bf8ed6172a45ac22f0586343417c48b1883a22ae2048b570815229e3f488a592a624aa451c3311c56383c70b48a187ce18842268868913b17ec5c28570844f1ddc34f8226913712743e0844514222722443c7db0fbe07da431c0d5052209fa321c96112a6120a005c2c30c86221c685888310c6002a443c24f0015220e4028cf690e73b3c4bd8ed0858732fc07f8cc0845f08bc27982c290e33ab44a58eaa90d33d7c12d48638462032a2c6c0d50f21044e08980b103ed16262c4858d03ed1d4e3a98ade80af015c42bc03d0ba9213e5b585c090872db4257483f885e104a41acae110670afc140482b89e61752413cadd057d1e3e172878f03f5209617281fb0f522062411c9750b711f363e688189043237c3cc88e9025e07ea40fc55311bd207610181f6901f3bbc77f41cd9a3e0734690454d9ade1bfc6b844b79a1a0ada11dcadf05ca149c25b42278a9a15c2084c227021208ea406c2e50ed9202e70b8e2a9013347c33e8d20900b347c0df8d208fa71f4c56f454f8a9e07da401cedf1ddd1ff613a82b28fef35146a647f5857e0d723f9cd6f0e0635c20b0c5fd02c215c23f8c4af027a13da3f7c79f0be50c2e188830b03dd1fb60ed81dd03dd1fae3d68a070e911f664278b9510a110c627d884e82db05840b684308faf398473447d59baa1ebc6eb47d38a9623940a685fc8fa323a409788de8c4b18942e847cf94ee154c11e81610bf91f1637687c48f9b2d9c40b47cb8c6627744cc470f95be1bbc38747c989fa0bca3e3c5d103ed1f163798af08f873a0474a47b58aa207da3d8c30f0e451e9657082bf04f91e6e02c86c28f331ed4474819110a91e5e3c982d511c91e5617281fb0f6a21523c9cb730a961d423c8c3ad072d1e3e3d488148f1b281416f478b8aa215c23c4cef31e051e1e1e4856e8f0b08540fc47838d0615941f3862104ea113415947818c6a17323bfc04b07ed1df637881fa85830b04577477b87362d2c1cb47759a9a358a3b9c6850b991db64098b8f10291da621784068eaf152c56f47558a76232a3a9c6f10a9617f23a8c2d503f61ed4474410189d6204c390810116d617123a7c53109451d364cd816713451d2e3d68749902203d440c473b95ca077c39cc46f08b91cde57187ad14d213da393c4ef140a2042392c94309de14f43b585be8e4710d42034721820203d42e0471d8d9a1b7a2a3c54715bd034e06780d303dd1c66509840a8e2f284c21a884a8a231e94288471181f61732387c63d0c011ac617286fd0d611c361198b830bc9) (ReplayFast.packedGroup 6 0x13da5bcc0a5015218cc4634b758f562cd22f9c7a30f7a17ca2ccc5990595088e151876304452dc66b782711ae12dbe36689d3093a1edc31e81fa96db051c0a14b6b8c7a127239ccae5067a1ce25b4c76d09d6110a5b3c20503f52d8e16a88ca96af2d5c0fd46158c2a185a2bfc57f09ca16fa5a0c4eb03f52ae64a98ab8967f219c0fd4b39878a0e8256cc7c115b12c761f3844d0ff92b664af855314f62afa310c621089919fe5a0867e90d32d0443442c396820b0a45acb39163a22d2335cb410cd5185e59f8616845f2ce458e8ad9045d157e58e8b390abd195e59f865689032cfc240425f963a097a14acb3f163a2ce456c82948c2b2c7459c8614896b2c7459c84b48a072c7459c85028abb2c742ae4561963a2ce42b04947963a2ce44a342f9963a2ce417c42a9963a0aa2084cb1d021112e659c84b88c8b2ce4322400b9672002c6a18d5687cf2d041f3444d968211325b0cb3f1cad2d7e59c8d4096bb2ce469f4b5b967e396214dc29b0372066a39bc9430e6d2d5e3db86e116d221425aac63f13912d4e17287d896a31f044e94b4f94fa2afa5a6c3c907292c861cb8b21073d2d2e1e480e107292d264a585be8efb1bbc3be4a1f80822bf2450c5a70729188e5a086231141088e56d8149143e019c1114007800e2bba5a3cd7b1a8a15da5a2ca57012a2b8a5a1c26915dd181e3038254962b1eb458a461d8c3a388a5a0cf4714fa3d2259fce4d167e393443e8e4e967f2b8c1a08e4e93f335a44fc4279845a09e42f24b3d8b862d942e34b3b81c60f2424146f58dea2b7a138c27104da07e259ccd3503c234da351c41d081107860f08ae10d462b7a587c943161d2cde4f68ef28fd31f9c3f481f6966b276c4d146118c220942598c9db135d2cbe05788509433353450c4b2d879203241cc439d879203241ce4b2b91c62e944704b27940e102a592c1f713fe17ca2cfc895111621e42cf839c964724e44a5839e850f0a1c58ecc5b18ba038a58dc76f1c5d2c6657189430a7a1472348c3ad01920e6a2fbc6910d2607da143c287021217dc6434b1789ca1f9449c8816962b2b8c49884ae962707fc0fb4b118aa623aa587c4e5102d2c3620e840a9617026404a85e09613010456d84f112192c1e570828f15c2077c13f4ab1874a2ac2582c2551af2363a580c6f70bb1095656c825484a32b64128426195b20982325cad90c95090e56c82428c2b2b6430a4aff8996173233fceeb05623bcc33f866b09aa3c0a57ec0df00aa175257dc46708d62b0a415c059105529765728a5d10f216e257cc08d04392bde5728a9b111616b23fbcd7d13f216443fb4af594f6154455f4af39a3e1a14690486b9c6e21ac71c48e791e6046c4734aed93922eac4e54aeb94ae25b23acc7590eca2bc2165c2cb15c527a600281fa91df088c10f82a3013216fa165c9e90595166657188ef0b312ba654d89a88d3708943e346998d321a6c0fb4ae78c7e174256ccd9d0546366a065c0cb1a1a345256bc57d0e111f1e35987c695ab0cf43c84ad38c6a1eb4568c9991756266a567c9dd15c61b3429c82ca959b11c452b836495970354241406d843a01b410f4ac980e20d82563cae5058a1ce2562c0c3046926864ce8b9113412b0e0de81b915dd2b0629984a2957f237c5cf88e0957b25844a9839e957724943f08396957325841ca80e0956f33e42b18adb1a5234ac4028d0b056d0c2e1e4830b09052ab617d8aac8647224419140cd95c20a44066827e87df23e41f74ab5812a08722ccc7ab0b312ace16a81fb0f7223a2558c3af15dd2abe570829101aa09fa556c3a9073d26de3d087269183295c36688c7136e18c44604aab95c2038441a4aa99ade09b46b8436995c60d9c5888368954f11d42f34aa595c209fc58f8284954729842f546478c8e359c6ac493394b2266a3eac931110224aa099c5c1026616fa337c2910cdb077c14442bd857a19ba14cc2bd0cd9095612a8298849f093c69640cb819634ba337c9330cdd0ac64998ee485570aac3ea82b11c4129c61558e1c8edf0aac70d42bb9d4a0aea1aec0e514e10a8e151876f15b5035e4f38ae101ae0d7415f4a67814a299a421c09f10852a2e57281e10bdd29064a18a8a91bb0afc46e4057818a015a3f7c7db0fdd208e4118ae48f9f1f3c56f451192ee1442357c8910d5d00fe184803e846b003411a487f80aa2902373c3e50dcd176e2ed8ae2844f089c56f470d8e1a2b82362c87f0d8927f62388a2708bd158e2b385628d1b1a344fe489d913a2b7a550ca5d0a512a7e53b8528953b0f8c1f281ee952b2b94282845c951714f45454a8f89d6205a546ca5715c92a2e3d68a6911952a26572887914e6208a543ca7305e12a1675182ba95070a4c1458aee950321e453b88e494e3039c0f74a6d90f22b92535c0d501ed299e36686331339296e31685d09497276c3dc89cc93fb14d44fe4a4987920e82523c0e50bad291606c80dd03dd290e3d687268c6f18dc3364a41818a215a518ca310b0e2b8a125c7af049524ee748847f92763a8423f4a3f8ec6095a4f7c9ef1df900de68f84c91a4100d601a8037044128ee2e18b630b8928ce34f869d03ed28c674483791d1504c664e8c9b026121a676d8edf1dea19fc34183e710d2113431088c39186159212bc2571712178a30ece37169e38e215cc61d0571131e3f284c6945f)) (q (ReplayFast.packedGroup 6 0x29ec5be8b6f05ca100e3ec80bd102d067e56e842f15b6284c56f894318f62b74217894315be2b6c63987ad14261f842018315062e1c2c2f9819f18722b04112863d0c7e07dc5c28b0f05ae0b9448c8c5c833f2b6c5708c3f051e067a63dc409185613ac3e08a7b187218f446c8bf985ca2c0a0cfcadb033e1b92583c3ed07d62c1a09bc13719392eee5348bba8c0f181c5fc8254960f2b841ae8b06977714ec5dd47f18fe206442574c7992b61ddc2a38c7881db2b6c01e80ed10ad31e617286e109f60bca63bce910575067e0a3819f033531360638c4c98eb27ec4eb89a298e70c143514c6f82822cf2636c54d0aa931ae0648a488fab25843ea4c6994e238ba633c043032d30f674982ba8eab23cc3aa4b7382b2266a236c46d18790ee65b983b898cb1b644b881f698c729cc16e840c98c3169c5244c5f940e10744d1899b02ce064261dca571875133e64e84cf1935317629c88f3119530162408b5f18092c7e0fb86d90c5a266a142cae1160e2c7c142429784520a5c1444c5b8f4626925a8c6890efa1b222e8c6270ba124662388a5708b90ace5398b5084eb09d41594195832a246262cc63f0fd1010602085048273077c1478a450271315e0b5899898ab286c5e149b5928613944da4c53972a23625acc73916b21032628cb5908b9313e17d8a48826b327464d8555026a00145b84c4d852e04e2625c109056d31267178c479c8a2d7a622ce750c31310e19e8c4187522c8261fcae1051e0d7413f440d867a1032110c46f012a088261ec4690259082629182088c3f3b847778f050aca082c153825b17a2155c7808edb0c3d30ce7078c32987725d45744c3994f61f045764c379d063a5261ac7d9017a1db2619c56b0aea2f92226ceff089930c66a28d5904a118261d6859c8413182410442cb8152028c1654ac18af22b025a1cd6f1ae215645a14c2f9df6277c77e4be79cd22f9a5adc2d705a12b1600980151589192e57081df155d0aae32582aa8487090c155464d8c9619321f3c2430c990a9e1f382a684eb0f9c13a465796b6195a616cb5b1cdd2d7e5ad8e6c849f093c5af40cb81962d7a130cd9504c12d766958b5c97d72fac5704b4d81c62d32068c2a301a12fb65f68ae089ef13dc57145f392ee17ca5dfcbbf15c51aa643b86a89677160459d429b85362b6a615c41d140e1eb41fb4a678152299a421c09710850fc64bd83f097fb2ff4570461792f2185a39bc73715c509e607182788b171f7c2c5491192222b7234ec69d12f218fc2484075808604a40dd805100e930a619e8690984f24c4452411f825a047a612c63f1375308e0f280890439308619e83ad0ef526ee56f85531375307e24782090889307624786cd0a722cf260dc4eb16c5287e1838a1e928f13e43ec409b81b6021604d808484a3251c1284be79d2a39f45f34c1985f60ec45964c179c5e391260ac7670eb61112609cd85178530466bc8606981f39d473e4b0385aa1b3458181fa981b0f74575455f81fe0872123c33d048d09562af825498171b344e9468b95be18fc34585fe981302d40fb428595c20a3c0ef828492df29ec3be82d512dd301e0b589ca980b198474086371d2a2a14601ceeb1db613543c44c0185aa29025ffc4b90ad12c762b2855716392c0e3dc87ab0bd1174e0cd8b030ba508c61188b5c956f2adc5ae4bfd8ae61ddc5f647fd9dbe1594777820b1dfe0f9c3fe45a3993a04d464d444d8416155c1f385a3054e113412d4139857e0a2209bcc9b026e04e25fdc5470e1e07ea5fcc5911ab52fde4ed87b713a51b7636e851e923302b405380ab12312f8e1588ef2849b0174126428d851a0a2230bc68b0c2d2cfe71b8e3910d62cfa079c0f30b7d2d8667c8adb15ba34344028be292a325445b04bf59c562f925f9c7ed05112fc6136817a833b010c0ce4bef9b2609825f6c6890ebe17925f5ca330eee08ca5f4cd2916b92f9e5428e9113da11fc4344be59c822d825f1c2b709712f860f181e503dd2f7e0a4819c97bb012c024881096d3250c5b44bdb9c56363c12a8e1697b313ac3664bd78c7a277431986ef0bb128666a28a189653087c594822097ab12e46a74bd3897215da3fec7fd0aae2f462d1844c979f39f45e6ce4116c239a227bca5709ed2f2e5b8800513e52d1e6a78b46979300142aa462393da3cd43114bc784aa353c6c78b479ab2286c6b18b46978b39f449d4bc39b1e0952042c0850bad188e7798f030aca188a09cc13915dd15862b082508f1319c44f687890cd52e6614781df173120ce57080e110652da61728b68978313ac40947a785aa1e540fd82e5172a1e9c2f44bbf8f5a295c3f84bbd9df6277c77e46178c7e296a01fc055018a00fa309c6130c2d2eee47985da8deb35bc37a8d709517077c5458ade977313a42f88498976f2a0c1444bb595c203843d24bb38f5a147246cc8f311b12b0634f8ac094df29bc578419597020652079c0f30b852ec60f086a104fe0a3c5704ba5878a0e941cc4ba3829a0b925d0c57d125e0b343544b9d929624d41cb4ac18aa22b025ccc2bf07852e4e16a853909fd2d362c08b4c971f21d43cb4b8b929624d41cc46a98f461aa239bc53d0e6d03b60d2819681d703b40754b8781ce1fb258ec20b0b462c725c2c1e316d92bae43c8aea832b029c0558b6e81d703ac0ca4b7d814a02a45b744f78f5a) (ReplayFast.packedGroup 6 0x335e56f87770f9d059e54d8b8d14ae053c36185db10f20c3c18b83050fc21eb456e80c912ea2a243e08c1d140e266c4d180ff02ce26b43668cd705ca251442a83cf0805335e16b84590dcd176e4798879151229cc3e087d111c6258461485da98bb250c62e45db823604bc2ed4945928a0eb43f84c1d885e0f842074c1b814a277466b88c897b310a45c5c417081528b6214840a8d87053c52b8a9b171a1b0c56e8879086a101c5ec46c390f2053c52b8adb15362e345448a350f821b0c43c87ad15b6281c4cd89a302ce28b2361c4090e3211541f583ed08ae2dec2b780d3075a16744b0809907020174361850517160c625ecc97b0f0e115453985b8961f221c3544a2d928630ac2da8c1a829f2e340a78a88933b266c4d1816708850f8e1f184aa829f250c3d68a57146e317451b8a2d146a295c56e8b8d152e2a4460e8b0f0e821eb456d87ef125e2f6466c814f13162b9c56f414f933a053c24e4cd992861eb44cd89a302ce053c36682e509d6206c3f0871904912c3e4a18adb161e281c6158b7509d63362587c7ef19b6250c3d68a130e32103c3f08305062e14140ff8a8f161d336e4a18bf719b213ac2e0848f05652f664a187ad140e30ac5ec89a2983b1eb4256842f07c21f84182840f140e266c4d1816716d12c3e60e88c919b2267442c814f161e07da547c85f151d33663d68c1d119207ec66bc15d1339335624a81f699a7048436746078a06181a668c261168d09466ad82508ba7174c56d4ccf879a0f145614ccd83de1ad457e4ccb928610ea37cc6f90d6128867078c82943b288450e89d29993151425147bd8f7a1b5265cc00d058a02342eb41cd9a3e348456e81cd1971177619985dd023117be57286a10bdd331e02680611301331635085ac95ef2b945398af6998307844674b4f8f822d3a59dc30f167512e63f389e684ab0a1c2b38d1517d20adc25c8b471a8a09546ac4cb783c2077c386486f8f8a21bc1204cb5940a3212019c30f006530ee5728a571875309e3ee8c2698771acc27a426f92962c82042c08503dd030e1758ae6810b2f84061808480b308b413740338066016426647ab8f562cc20ccc475033122064408c3a8fcb120433043218d422baa019cadf0fca016465b8033126a21d44a988a712561f9c65a4033886a1c8c1f583ed079222842d382d707320c840194cb7886a038c2c08b4d07920d241cc84070a0a00cc190c321081532c64eb875899430ec416b8c6a84230b3c1084c5b87da328a3f2ca050f5a250c27783f68ecb1d943f24b8b8666175a5bdc0d3072d239e4048af303f513fe47388f309fd2c5637d8cb6858318c44ee851e855b0ab41604ab38a762d42457c77104b11c1e43a8a5f11e22c52278c97718b5122e45488af0f99016602c8ae5171a2a220c8c7ad14ae32140c884e70d66283202cc30f17162a4c54c8b7b124a244c4908cc112f60fb4559839105ae28140fe80590baa316c2788c8519421d8c383843b0916147a559ccc117162484489891b124a2dec54c8a931566281466083ed07d625ec5c589211226246c492830f19621f043a587ad19560b542548ade95671d8c3838a0512f6147c3188435061e290c586897b18b61f0456f8763158229ec66186fb19662aca660c30f086a101a5c5c3c9061e10d466083eb07da169c450839905ae281457e84f117163314190840a998b1eb41fb4a439286290a661ca7b11b1330621a830f080d2b4e5348a0515a532fe4a184ef07ed32ee3b18cba997b2814315897f06bd2a7e57286a1153d32ee49785e2997307140fc494190122bcc55947e592821f92550cae50d2a2a820e0c1c115dd294e23f8bcf1d211336572887909991f965488a530b7908de3f2823680cb019410d468d8ec615cc1ed40698b2a1a3202fc05f00d22602137c225047d09ae137826b03f132de31585ca8dd3078c37444b7896e220c5f448479e161592420c84710822e0265ac69d158207da659c4e9093203ec48647078e0e123c29c8a3a99630ec46304b898bf617fc5c48ade93df27bc77d4caf83ca0202656c5970b2a31923c3c30f0f0d32ae31889dd133d32a60f181e506192c7e5348b1e85b7099416d4239883a08e225bc563096e2d72653c2eb134919be063866e994b18ec3124ca3886a101a450c3c91141328602c86c68cdf0afc3374baf8382071c0fc498393061fba435c529175e13d2433c75f0b02178a328ce230caa194471b8e3910d638bc433876f13e6327e6bc826084e31bfc4f482709703274c5c089ce993313e44284c2595be29ec6124c498ede31220bdc26502f518e631c86270f8d325e052863316a1325627585f10b8126d62be89b48d9f1b3c56f4c938ee21802648c5530bf931e63ee8adf0d1231e25cfc7ed05112c665cf8b18991f391432b4c8d8c22164461843d587aa055411e4c8b986212d42c886109913281c20e8c858f5a204240dc7ad1035320e71185750c25320607185c498ff0ec459043a7874e0f141cd4c7d928613941fb4be79db62d7c74086670c6e2f9a620c2c9188131ee35085b8819b1fb40664b078c220a9e4f9800316e1096e153825a91cb23945ca88e2930b08a462640d79306261406b49478fc210220cfcadd033e2b6c583842f086a25ec3f78a1315be1f0453d8c39158223645be8b6f0c7e0b940fb8887128d100e42f8402987f)))) (q (q (q (ReplayFast.packedGroup 6 0xc9e31f832696832d041fb4c518e7a1654572859705d62bda218c85f0861311618784b089bf137c599c4f902952ba6019823915b519ae7348e830cd218dc3388cfd0cd5009e509802694ff0fe411f4a0d8a960fbc475499d88fe266e6228e92914f229c5708add01c220d24b3c30f0945229e54d8597111624e445346eb8cb61baa4acc54b11e629dc43c8c53150125165728c5108bd242e11285708fd72b6c37d85ca8cdb0a3c33643138626242a2dec94314c628043b385bc8fab10bc1f0840e8f4b2c340198ada8e130f9420344a3867a128a122ca110489192e1828b0c8bf714c459e424592ce09122f0c959103104be0a6812f0bf5176e3ef8708877f2b8c05180a905aa21e42f0427f8fe62b7a115c4ef0ec61722016c27f10f20fb41f580d314ae115c22a822b077e21e411587dd00590efe56a8b7b072a16744b0888501320c64199810f0bae07dc0f78cbd15b621fc56e422b84fe21e41f683eb01a6295c22b897b0fc21ad40ff86a903ee32f456d822b077e2ba456f43bf88ae0fb41f580d304fe1ad40ff830f0fc225ec18b86a903ee32f456d822b07c230345488a9714e60f7418287ad14ae31d42ed8c1b05ca2c0c4a187ea84ff21e41f683eb01a6295c1f0845708aa07f4282827f0bae0ccc56f83bf0106023c44343bf805a0c14187864b12da0c644a9894312ba2b743d28a9119b909fe0fe80890a0903b617282f2805b115422b83ed07d6034c076897b088e1f5456d822b04fe0efc1d684f70132175c52b802d15d22b7a016c02d12c2115422b83ed07d6034c2eb8333063109fe13f83968fab1eb452b8ad3140a28344cd8355011203fc1cb821d05222b8413fc7d50b2e2672076c3ed07d6034c22b845503de07f443c827f07da0fac0f783b1077e034c3d680ed07da0fac4a28adc81db32d44088a07081603b456e427f933a2b84148827e933b0e5c54d87bd181925160258ccc8fab0e5c1d08a9b0fa90ca64b083290701176e52b85da849f093c68f80cb129a33e467b8b331a41121656f8a7f0909011e3af80468e931d244ce4355876225121a9c35506a5063e06a818e8063131c01846078c0e0952650c2fb1941325e6598ada98d70f244b087c107010be617c8c6a8187023c06142238ebe088a613c2f919d92eee65d8ae0974f02b464b4b59813e329a560c7dd0fc20e5237cc9531a5907a60f486f89417079465c47bd92ee1ef24d2c9771349260e43a8c268d1b1a34570486790ce2b8211cc2fd047110362068ae48f372d64572447d97762b8a165c0ab0595116e572847d08b513d657285b3174e13d2244c48915c90ee656f83b90c01177611685dc8ecb282c3b247078e0e2b8a12bc25715c10c46188879a84e31c0c1384885910a260a02bc31300ad21ee43d8ac0879f252c1e747858f0a3a226a0c3051885006600e801903993326011801f03991ade02486b68a5714ac66446278c4e2682149c97514b21c720ccc293033121ae4358ae485cf0b9c571450d86de143269fc76301e533166628ae4903f29ec40f4d3d840e16aa52fca5f14c62bc269dca7311d1157e3f08cf286a71ebc1a9855f133534e6509884c9a6f2b945f087389a6b0a8c3b182829a671ad456a4d31861e0e72553c41b154d30260aa8c088a2b1a1428a4d2f87560e8c5614d2d92c203241cd47859d1628c43c24d2b86662382023c7630446011a694c69514b216ca693c10301ed0b9e17383609a4b2b7415f855a9a471ebc40a4d1d95b618a445f4d1b8afa1c24272843e8c73224c4488639078d346656e81ef199a01540c484a095932b241b24b4b861e2d2a5b2c05d05ed25665b2881486eb2b8c239837512b1345e0df89809a27152c4704b9f929e21520c7c291173d05f60be818f10313446571846f067a0d82687ca7b0a962afa685c7d9015e1db22e1c75f0b82170c27585370d990e761d6839c9a13089411f4907920e2b9254fcae51536222c483ca9f175a241a683c6b315c9341634a8a590b711e965708229148a1e92681c3ed04b934064a98a730f82222c3e84c7b95ca29d463d4cff95be1f1434486ce99fb3c0c77989ed150a33ee6078e9699eb11c423785b299e7281c204404d809a086c03380530365009e02782f7004e07e2678c8fb12062bc216ec2dd14ee116a4d2c7a1134931b66458c6d0c21192e350864a8d1f2b943478a7505e133be2c38e6099db31ac5e14ceb92a612a2365c6c90d962b7a674c9e50245339e749847e930f1a544c3450d86ee1432026c04d00c206ca672ca0f15e1338e56e81f90d72014c4c04c6798ce07e255ac29f1569338656e86b903f2055c4c049338c6a24ca66fc6b90605011e02381f890df1d2c0fd486d94b2222c4b642f58ef20bd20bec17d03262732120c86f10da090225bc56715ba343468a84b68b13353456f8d690fed00c60fb85890dd500b601680310729336e047863898d70a1c2b38d1517d22d1a1afca0706bd2e362778a050ced128e1d68c6a82cf1a4c251414f95222a5c54d8b8d14ae1eb40a786c30fc20c3c1828317062a21e40b38975151229cc63a87c1128633743e888e91836336a66ec7ad12ea31d45398a8910f225842ed8c29183612bc66dc2e505aa1fae3d686af10f2205c20187eb017a1384509840f05e611541f6850512c2034c0ff839b03ee136446a825915be18fc66cc7710671) (ReplayFast.packedGroup 6 0xc3c3f082e510aa189c0fd87a90bd2329c0fd8c7505ca0c5c56e842f0fc20c3c4d987a9166a281c5988adb081e2a74179805d07ca29fc3ea89c3138a2b9418a8adf17620ccc468859b09122b825d8c22d0ae20cbc5d8835d15c1329e5818ae298f318ac63c4bf3857e2fca0bac9a502ea1abc4d18c1d15c9324e38587d508de329c10e83ff030a06ba648cf3305e20b0c74e847e8edb1aa43b68a33183a2a2263cc9af0f4207da63ac7e1060a0b944cb89950bc126ce4df89b910a9189e4d989ad10a9179e56f81e919260ed21b8c9dd0c4d0b0e76d8edf05850db61b8836d158511d623a82a10756179a5f8ca5718e9104e18284129717016c2004b338046007c00d842f19c1137626e8b3296db0fb45b64a3f95c2160451f484f909e1712371c62d0dc52dee56d80970106281427387ea8f03281c20e8adb0ed61e0237fc6ff15bd28be56e805b145d2ade57288791541286e1f683eb0b4d28661f588a0884f089444d43bb884e2e2a094c3bb05cd010e094804301ed218e4318ae093c329dc648418f857e063a4adc3b105f62cb2457c58917dd1dee43a888f15c611bc22f46e992961dea215c2bf14350cb602e832d07010abe56f83b90ef222ba146c2af05191096212842b15dd138627088128d771d6c3b38af08d6334f43c2465395b6138c486464f9b023a22135c0af04d515363e089e088f325d44c3434595c60d1435e43e987d21ba2218c1b702922fc2189c3ad16f5074e32786530c3a38ba00ec01d190e042455b8b6103a507d66be8d591acd0076189823103a62d841438c7115ba2b7c56d8d57003a07946db86b4803b21fc6db8d4b15b636cc35d86b103be36145e1801d0ebe24e46ac81df0eee078423c8cf30d461f746ae8a7d18f2153450c401d83be36145e18d5912b635146a68d631af207d400e8db10fba10c263cc70f12b6151c63c8a13172e363a6abc23103a62d8456f8db703ca0a1c63880c91a662b64571431395ba36cc18941f595b60a7c5b8804303e90c4e6db8313174e00545f04ba7886a355a358ca13080d0ade14382b6896332a425845ed8aa6257c2f644bf8ebe14f45348ba683d3217442d81e9097e1ac26dbc00f002e2f82412c9390fba15323f9c6ef0a4e20922a6c54d0fe62f025adca1f16b52f061728825978220926d9cadb008a36cc0068add0462074c5b0828718e21ad443f4b7f8f52276c5bf4db5951e217c2758d609b670fac5f04db19a8a077c6a68d8515be35646b18bc3179635e26d7c48f0b851aee0ef8ae083eb2b6c6b7890903ea1aea512c875144936b668a8be8982739846024bc797de077c6c24a1b9436304a0e9c1df1b0a2f1a0dac1d3034e06d45784d499426101a592c97515ed12e62ca8597097235220b5c15f02d61272420c7c1142221323ddc841131a17823d9c9530f76237a3cec7b30f3a2c926d5cd671af936a62d18bca97eb388c2ba8bf49b4f1a7456d4da58a0a1ec2602ce0f0ede30126d1c53d0b9136466c88adc9b43356425a4d9f8ece2a444964d7f9a1a2b7456d8cf91afd36762898d8a980b3b6c71185751c5e19546024d9b8d4216ca6ccc471168a0d8253fc3f514fd365e21a82fd161936564bd8a1307ea274a4e6c97b044a0fe44e64d938d9a2e026c8c15b036206040a14d8f84ba101c20787e1140e24e4172882510a602f4409473d89f61cf26c6c14111c1362e3af8d768327064c2f040079d123a2c1b7800719e135a66b48ada81df03bc42a4cdd92ea2fda463c42d061e101a0b0cadf0eee154c0b047d7975a0aca0aec9dd01520294539897511920acc0ae8d2d118d18ee2c387d68ba318ec2e8467d837e19f456d44c783ee131c66e4d899d120dbc74542e795c6025423782e69b0f0174509823e96ff268c5bf899e9b0718d433b4d098132344252dcd0914b530167228c049b0333c47454d7f900a09526bbc537167935d6509840e9ae72b6c37d88bf940a18d445f4d6d826220245e481cc838f071c5774d6b8a6216fa4ddcadf0d4226ea68ecadb0cb234726b4c4ef0b95359617e8add086a101a53cc7c114f228444e9426b8106023c133c7e912a6212a132c26b04ce09ac132842884cf10a413381f89ac32e4440942db856a0b6a6afc6350fd52e0e56d841d036e065a553cb830b9906ae42581ab10a50ef61de8aa68d6f1adc56d4d5d97c20fac10b41258c0204942b84d5b8fda2aba65ac4e719691ee63dc88f711d12d5e2a588f311d508ee2a3870f04762d5a6abc30d080d355653d89cb8f82272a6a5c2c515b22b8a431c1df10c504b61e6812c9a9307dc3dd8b249a8f0fb418284089a8716ac00187849a5b281c509840e99fb16a456e44f589ea2b92676c75305c933764ff89a498772b9443c8c3a89eb1acc52c84f499770c5c43f4cb98fc212b260eca07183932ce1fb84f31999329e1f08a14926728144994c539722205a5f9c28f17e5314618b82c8885310a42198aee96830f141d1839a8b53038c2d482bf0cd91cf642f82f28e631f542078a13139118e61f682d68b530a3c2d4863915c516a657289750e8e16a456f463995ca25d40718747057e0a245458ae518a21cf40718731112a0b1c2be8adf0c721edc42c802b078e234419346398afa2b9444a89750e7a038c39887430e8e2b7c53a85b303ba076c35a83d3078e18e431f8ae7067226544cb854b1681)) (q (ReplayFast.packedGroup 6 0x2b7c1e788d90e262b7c35083370e5e0c82389c2e50f5a205a2fac3490ade258418c8333195d0c8e0458ae310f207fc27881a703ee32f44d942d9860a0b620d3c87909e2303205bc08b15c621e453980e30a9a0ccc1a48cae811729cc071808b0fc22b5444581e5046a0ccc2a6408b8116254c05b41699552350a05bc7c10116222c0068013058a29cc07188df066632ba045c00d00260b14071808b066632ba045cadf001a004c16283ad01c6308437c87c110e6022c0ff8a730646238418c80b7001a004c16283ad01c6308437c87c114e6238446f8adf0d4221cc0ff863f065e17fc394814d01860594172817505e6069c42a40b783ee02dc05880b305e6217c0b4863d098211bc1b2416995be1a8419785ff0e26053429382e502ca05a437f846f0e162ca42fa4a238ee233fa50bc09512e5279611289808b0704c42d185830aa9277e4a589150735271e08d813b0bf918061728c53178109b610d826d0c01270e02a823e93671c6c0a7499f80662b8a4cdca691765264e2178b0c92af2b9443c8a770911050e0a2815107da050a4a2c0a1078e2d62474c55312ae237a456ce610c36266a1a6cae1018e20d208ac115069922a652c8975052607ec5c88a66913f25dc35481770fdd03be077884a904f13bc099454795be1a243bb8546902b3bec4ef8efc8fef201456e4441964611023b6c85f18691b8656e8ac313011a7e44a8ae48baf038c2c0827c8ae311bc232c3e108c9112e308844780322bcc5e5412995c604a45f0436795ca224c483433994f62c42177c7c109522b7a043c0870ae20c3c0ba87e105ca0bcc17781a710f22b8a177c087061e05d43f082e505e60bbc1b383390fc21ef40ff80af017a07dc366849515bd0ce656f8a750fc20c1418782f317e6252c1a48b97011a112c31341a7869202345078a11060a0b943f08adf034e02bc05e86cd092a0f1a0d3cbf3034e252c22384f901b60f1c24a863f13b20ce43b8878286730ce4199844b0bad111e5cb830505ca1f840fd878f005634b426084470ed9112e225845706c234b4691462781b627942eb43f39a5a268a1b3c7e1060a0b940d380bd16050bbe3f0830505ca2b8c0d380bd1605069e4a18bf2810f15c4572897507e60c1418782e50fc205d42b882f3010e0d9c5cb8ae500260c5c16480bd17e60bbc27c897503fe29cc3138949034e2b9450883c711a22b7c24a863f19b21112313c7bd091207dc0468adf132612544c4881487e72b8c52b83f310f22b921f9ca7309110fc65398d0486cf0c141878b9715ca1f8417980bd17e613ec1778e61190e042427c8f0b1d160e0c69d83c706660c1449c8e751d3a3434127800b096e354c3238e0f061e166c6c28adf1ab20f9c34e8d6716c21fdc7998cd118090bbe44f88ad1a75021e1728b03060a0b945cb81fb005613043d480050d9a004c18b82c915ca25d45098add00ba0c543f0862715b62b7c53a8495119208940d786b9010e0fc457287e105de092c1b1836708e2252c63d8817015e0f1a1f8c3f307e234b42f04627940a17822f4ca050f1d15c60098ae1142e209c14041758fc20c3c18282e5138626cc31382f3062e05d42b887e1061e0c1417289b30c4e05d44d089c305e631d434f84f9015e07ec3708bf30f521edc2f488a909822cd234fc7e1061e0b944d9862702ea2684238869f14ae2b940f289448d3f1f84187830505ca0bcc31389b302ea1f0442a8e751e1626842388edb1a1a093c0058add00ba15d47118e0f15c639840468993133e1a7c3f0830f05ca0bcc31389b302ea1f0442a8a0f1422271478589a115ba01744cf8a070faa35d45728a7f182e000c27d8c8702122b7c4e38d0d049e002c25b8d530c8e036c7308ae31cea0c3c3e081ff00260c142ba8e231c1e1f8452c8a510d4235142c4864d0caa12045d883331416166c7998af71b0a3a745f7876f1c5e39144748add042a0de446881f90f7a2ccc6d381f691d33a2c47483c714461a745f38b6117ca2d1c5ed49c7904e2b8234fca07140a3a241b28231075a0e143ea8d5318e23a746ba8ae51e66191c1438a7f14b22d846a28b470b120984326876f0caa38bc2408e450cc22d7c31b8e811d2a2a144f682c308fe3a4473e8e6917ca38ac70b8bc3057e36122b8c6b5153a271c553805d122208b410189c51a5a267c3d0882703ee2b8456f869f0aa215c2553c7c110a9173e55385ce938f0b9417984f9015e1b84696878e9387270c4e3885498eb0cfc1a48a8d15c5264e23887af13260d844a58bc0982f07ec26085e897e7314c21f4bb18d420e0c2b8877119e12cd62388ae3011a1db23c5ca5912891db61b2836312961ebc40b41758f8231d407f87e1061e2b7417289b30c4e0bcc02e8855138a270c59a84f9017a13ec643878b03fe31e456d8305061e15d47118d0d049e002c08484b71aa6191c7078adf1ab2359c3fb864d0caa036c0ff8add062a0c5c3f08b331a8605d40fb8aab17e618ac3b68d8516c239845f78b4709021dbc60b81ff03ee18b456e80ff1db60c1418785751c46383c3f08ae11b0a2f0c70b8e2b17ca30b4331876d15c639847348e8319f60a64519808d17622b742178c9297630bc474e8a8513da2ec47488e751cf92ec656e81ff1e1603fc21781f7146618b40468c9319211e2e35a82030dce24440ba81e115be08b43c581f6966b) (ReplayFast.packedGroup 6 0x20864bc8a5a8fe71bc43f9425f87f6097a40bce4716bd20367238c2c8caf391c32b47ef9c8a30b20e9ca7103a51f8e5388e308edf1dbc0e947bd8ede38c2130cd7b04c11ece6bd8bc2849f093c6a9400b849e002a065c0cb1aa11e8e0658d528f3b032c0054569916a15a22bbc8b50aed158e45a8d4e850f0a1c2b14567850e159a084c1090ac510465038a1308211e663ce81f68ef702a460d46ef8dde25ba303c77b15c90be617c86068d4b1a9466d45498a922b823b0c99b15c50dc64bc83708e9b27ac56e473597162b7238dc8890f651bd65928ae48d8734a457246bf94ae366235eca650ec10ef615283bc8d57341457240c38d4a030a196ca1306591a3e5998adc8ba325e42e8432994260ca2334c7db0f7913c643b84f08c530ccc2a645cf8fc622244d2459d8fba22922a4c57d1361140e4ba8c7a89a72b6c3ae8d5e896f25d4347449f91261d3a23cc64708f1090e5f7824288f322bc1214307860e2bf21fdc1090acd0efe1f0883e86fb2b7c6ac85911b550246093809101ed0d7e344809d0cb218a406143218b9e2b6a177c7c11a7509462818250822f0c3c59640b7883a102a045c57d01160f1c2bc81f7110e1f04421408b822e1d0c6c287290e821cd405b87c1011631c414385670196002c2bc857d05d615cc64385811d3a39d453980e3014219640a9815515ba12dc5b08adb19f2354c6a7864713f22fbc155837d0e620d7c57182ef064212aa177c08b0b02045c0a9865915b615e42be82eb14e602dc3e0815515ba39d46388e9d0ae6321c3a087431b0a028467c82870ace032c25b8d5316c2353c4fc8bef0016191c155837d0e620d7c57187290e6a038c19082ee86fb2b744028f0b1a1a388c17583e11dd60d5c24e8edb1426276c4ee84d5181a192c2aa8e611c1e309c2ba876f1c2e19542a48e2b09022d7c5f28e811cd219a467d8637150a19c44f68ef31e061594105827517a2155c77f8eef1dbe11fc4568c8318621bd43088da0822f2ddc08b832715c621e41be86ab077e295c361896c877f0df434e8ade86fb0c9c57188790af215f417587ef03ed0c9e2c0811701c60cf41cb83ab1296120c1e283cd058e1f042bc857d14e62b7c1be86a108de0bac1018ae70c7e03fc193808d03ca282c19985ff15ba1afc10f806d04e62bbc5ec849315b50c9e1938add07c212aa193c6a105d62b9c31f8203092a2b7417783eb064d0df61e381f7110e210a1bdc01314150c9e4c5899119650bbe1ab8a13080d045e3e085790afa038c3f0811714721cbc51b82ef0642210c0fb4321862a0c5c10181ef14162b7c199832685df15e42be811715c622140fb8cbd1365069e3e285f8822f15f4539811708f20f1c30b8ade822f15f43f081a715c60c1418a83170af20bac53980e30e1611bc08b87af128a07dc1ee82030ba207bc2a1808d15be0ccc573863f0bfe03fc56e821f0e060b942f0898b183a127a08bc57d0fc2069c571870b067a0c142bc82eb14e6038c177857107fe11dc23d83fb15be1a8408b83210afa1f840d38ae3067a0c5418b83c704061a740f78adb0d7a0e8c1d586e0864326944d481f7149a2944573863f0bce265c4ca85e085df1f840d38ae308de1c2c19e8315062e0c1417582ef147a0f1c10185d103de150c04686bd15be0ccc4a58ae70c7e125407f85ff1316087c3818bc085df1f840d38ae3060a0c5418b89a503ee0f74101896d03de150c56f833314a225fc24a863f1312263412485ff0bc228440f4411794221de44ae80088227284405cc3b515e2283c42a40b7861e2d3422a830f19462b72059c3b1060a0e62058c0ef1041022e04582ef153602c410180e31a662b8c65e89b281630bbc51b871b0e821f040458a730642044c46f87d1022e02dc3f086b5061e0dec4d281f7016202cc179885f10b20b944548713086d02de3e08a7305de28dc08988df022e1f441908a9b0e361d04513897501c62b5457183bf076202dc48b80b90f461d344d188c506fa03d408386a312190df61be884d19462b721dfc89f0f5a221c0fb874d016220321bec0c1017a31cc48640b983ee02e4059895b1095044e19082ef153628dc51380e312c230a4571837b0732252c1d8889f0f5a167408983f686f7289c4ba8ae316ea1f0453987e1060a1eb43a683bf05be26ca190c2ef15361c6c190896118522b8c502814e8643281c1778a9b0116038c1bd8a7305de28dc5138add07da1f043e88a071aea134c2af87d502ba1e64190437b9a661ad4571802d08110c8607781fa85df0bbc50387c1011629cc071837b06422b7a1bdcae3075a0cf437c8a0515b616046108d3304060fb438984791aea0f1c059838085df25d4177887915d61aac3f7892e85df16045718817012a25d404580e315aa34cc1d6833d0fc20c1418a83ed07361be423781e31a220d9450a87af00e201cc03d82df1956092c26082ed05de0df4514837b16622d9a1dfc87903f60b541df811b11c5205e571808b01c6205c10185811a65205e5718adb0f82205c448892e902f25d40458a7301c6261c6568d330e27025423783228beb04744b08ce88647078c4b94251991a094205bc455072d022e05b834906461f842b7896101c6022c5718319066632ba191c0b701162b8c07185f5060a0d2419187c101162b8c0588879002a003453980e301122f8465786270666))) (q (q (ReplayFast.packedGroup 6 0x39d4686800b0bbe0fec68a8987049e191c3af8eeb02ba26fc3998d8507ce05bc509843515da388c1128655036606dc0df8d43166633e40a78c4b1cc22f5424089f90cc22fbc31b8b1b0ce2311c7408e95150a27b47798f030aca082c13a8bd10aae3bfc7778edf08fe3a4473e8e6917ca38ac70b8c5482df383c686800b049e191c3998d8507ce075c52c815d1e1625d43e0822d00ba29cc6058e9d1cea177c3af8059080e103c410804f05ee12744e487e1061e281c0c58d4313b2275c422882d0d5e33e40a785e1189639844c88bd513f22fbc6028f33146e06843e884f9178207dc3c1853102de1b224dfc42112ea08b4539875f17e6178c33686c2864f0c9c27a486b9cc2311a180c017002a0c04620442188421cdc5714421884221aa496cbe5101921ae5728adb0ebe26fc52c872b016a196453983c70a511e3e3af8a9114aa24b22e6c93f10b6204a210c75f08421ca44df44218ebe2b6c502863516ee293c39580b50cb22d1c74e872d1b0a173479a8f0b10d634342ef8e7500160fec68a8987049e191c116805d15a639843c78adb140a13bc2108a7b15bd1e3e2d5878f149e1cac05a8adb0cb22d1c6a0478f9c1e0f9c56f8a7b0f1e0f846028bef14e11e3e2d58adb140a3cd4785833d09de272c1be878f17de152c3788c05085e17f2527c75f137d272e56d84ef0ebe1f843ee84091642281c4a583ad1a3a2d622e6c5cd140a2b6a3ffc53716a118be3ff83cf10a9173668e85cd0e5602d45b345cd8ebe26fa210cadb0c5e0f7c21085cd0cfa128417b8a13139507263e080b9149e1bcc11484bd0392344c0fd4c0b8b02302a5b0c4c1165521ae56d875f16c22b944df8a590e5602d432c83c710d5302e54d81ac96c32b6c1878033086a2b8c19e8b6115b600cc5718b3b0ebe26fc39580b50cb22d1a5b0ca63080e0fac4504b17927202bc6b08b16963f1eb458f417182e22d825f9c0e301c2178a5f6cccf07352f9e1998b4e97b711ec1e6821085f70ea417d8c60902f31a440b4bc39d120ddc7454bb3901215525aece1716b92ec65ea8d6d0ac5073e68f8d21039e04da0e3ce891d161ac41bb836f038d2eae5ea8bfe8da71b4436988de972f18fc61c4b01816a2c044334b8d8f8229ec36b854c97171f4460545c7817e171a5bbc0c1017a17323d2c4350f49177e64385de96cf29644aa4b6193ae276424787830d792d7e35a8b208cd72c6c2408c550cd52d763f189ea96b335ac443466b9c2e311c7158be51cc219aa5a6c437097526fe4df8ada8daf1b5c3688aec89b70f8426d4b4793fe16724dfc635137d2cd6488882e92e302fc05e8970930b201464383fb1a2a2fa45f78c9f1b0a358c4c28bd518e21572302c6051b152cce31a8b8c96632fbc6024b2f92f61a8a592c6cd13992c662bd87be8b8f02f42e34b1195ca25d43614b0f97a23c2c2ab449192f21242580c22d01c219b257bc0a5015202b445448d79e6a022c79948cb81c23612299c7db0d5d135e26b853311ae232a0d6c88b0b39023e0478097035924064ba890091470cf41d48c4e902f311c451881695d735144cd4ae788f611dc5774871812a21c21c8c3911d392a9e09881cc8bf71d7c2fd4a7186fa35142c44a67886a101a531c30f18b525c63af8da2915b2b945f0879a8f7f07dc4ff87bf12e1129e54d88ac830713bc253818319020f0252dc94b0731207e4af881e8977209c25d459d9272167251fc09f0142221c3574a3d8ef22fb2092c12511910c46116877704f901ae019831115b5019603580648feb2b8406387f48f1711c43c546af8f421aba27bc94309ed28e61828c7e882710742094a2f819e21ca505cc4b17a527ae62388170c3b187471549c1851e0a222fec5fd00b22e224dfcadb140a35a2417c6b50959206641e882f1031138617284e1088526f608d813b17110a1e1438b5d1a1a0ada4dcc961073126ce57080e1057e09f24d8c953016114562768514934b1ea459849a38c2207345e9499b97fe1ecc45a499595ba016c15f804e930f2fa4441810892e718444a2cbd3110615da480ca5710f226a2471c42f1a051e9e2a886d88dfb2b7415f8a2e8def1ee40fd45eb92e62b82245c2e5165e122a269cadb140a134a245c2e50ded05962458975062a0c5c4bd86fd15ba122c18287ad12ea2b940b285eb0db2307463e46fd9a6e2b8a37bcc990f1d17ae2a88ade891725d457284ad15b906b64978763035908a62f5890111fa07ea0b2c94512f6101c4ba8ae512f625142078a07060a0c5c18783150fc208a457089bf138226f44dc8bab15be2e2456e816512ea25ec18b83151a6d059657187ad17c22afc3b6895d0f4e1bf437b8165130e0b5c1a583e911c62b6c4cc8a6309151e9e57187ad061e1f843d382d50276330c1a5891912861472245c3b50915261e5728be112322662114c97515ca25ec07089870fc20c1418a831704521e6c5718995057e2b724cac66d14862b6a4c3c76915b925ce37d8a3e89a7139c269496f8f5a24c440c495b911a15324a2c42f15b9231623f82c2916b35645e948af883a10221faccf307ea2c9a33cc9dd0cf22c0236ac8870da922b6570858f098922966b18c9e910b2c3c0fb410982122d746868c4a90ef1cdc57147f78ac62f543fb8cf68e6f1eb45348b190e6d210e1be8bee88f3191423c42438f3a1e8c323837d0485) (ReplayFast.packedGroup 6 0x13e4126883b0415093656f8a7b0ea60b945e085e10b9a25243d081f70c7e0ee4376889a84172e5c44341e786260e242e1417d867a0c3c531817d1141076601781b8837b098c3348c0883732b7c53d870e82fb0fac5334171815636720b7c7c50771057e0af8c0682ab05543448ade82ab24e401787c10fba254c0aa8d7315be29ec3a9870f05ca05643258db5162e1b340a9c6d914f6054c3df4159942610d442a4155911219a20a9c63f093905366ca840a82471a5454d886c82332b7c2c88c9e805f00bc3448ade80b30764537402f80b200bc3958ae514e62c4202cc421005e02d43948e750bbe08b402e811909422b7c3bb8059128625c412683d70cbe1f54503818b0cba1eb4534815316e50166116842f009e12840dd87850e5a361468683fb1a2a261c127837d17de090c02c8cb907c220142ba8e61118e12ac3ea84db1c46281c0c58e0f1db6195458d8cf90902311c62586611d022f5474a8c550532385c7158be51cd239f474882bb13da2b7c1168b3501b63c2c3bc87710e521cac3e08a7b02ca048c0a9814d15be24e41c587f30bba1a2a0a6ce9d08fe21a479a8a590f1e26844d689d9088a179c5cf41239e162d1c5b38e9d1e6a231208cc02f016a1ca4210875f0f822b7c3bb8a7b023214f44a1897110f609341eb865f02ba048c4bd8a69113e2214604815314962d42091cc731286251c0a681f70cba1e7c277815882332b7c53d87790ee200bc395842102aa25ec091895312721f7423586bd0c7e226c61c849d03d6216c50989dd183e192c1f7811882472b8c0aa81231e6a01742108adf1e163984017872d1b0a39d4686800b0bbe0fec68a8987049e191c1168e9d1a820c9c0be8e0f080a0f9c027855b06fa1e14598415d940e227c58f41598cca20420aacadf14f61de43b887c1005e1cb46c284210e521cac73a875f18e605540a981590c7e053424e8c39140e27744ec89d7105a20ec3c185e117821fcc4c6852482ab343400585df07f634544c3824f0c8e31cc70783e703ae3c2c73080b5045a01745a38b671d3a3cd40aa8f351a1a002c2ef83fb1a2a261c12786471c1e0f9c116883b08b6210a0aacc39044a18f41be81b317de06dc6a18c04829b056431f873082470fb44bd87c1005e02d4394872b0ebe302c5b38a5902a60dc40aa89a10492079c422817104161ad404385370a4a1b2c0a6838282331b34275860080ef3bec77e89ef13ea1e0a017c02f0e6e2b8a017c421045a01740ae8ae5067a0a5c217891107c2128456f81b90eee2f6c03b822d00ba0a5c56f8777085e05745728c1d19720f84488833d1272048c182838b07261ad43f985dd023217f401782dc82472b941f084aa80ef06f418a86b50b4e05bc0178123023201dc57d846308ee140420741bd885e2b945ed81bd03720f8419e83bf1642106c1d18ae715f6118a14bc42102ba2b9479a88051cea343400585df07f634544c3824f0c8e08b43af805d0f822b7c2c887770ee21de453d8617052e25ec1f58f0b08d63a741938d411c1e05f43f08317080a08fc02c82f7009e156c4e68c39149606fc3c289dd13b2275c422882d0aaa2ccc3c18cf918962f544fc864d1ab226146028e611742343c4b88b02852f2b7c210815d1cea34342ef83fb1a2a261c02e829702ba155c18a83171a6d155e56f815d15ca0cf448b8b8d12421cec4334297852e0c5418b8d36852f2b946a08e0f1d3a29ec3e0833d1e6a15d4686800b049e191c116875f122e2c8457683a3044a016431e837d0e9a06cc219864d1c4606dc0df8afb0caa350c599845d178e007458d8e17191e38ac3308be5101a3a0474a8a85057a3c2c601417d9a82383c21083271d3a3c2c1f583ed0b4e25ec53d85910f820cf44028e751a1a002c2ef83fb1a2a261c1278647045a01741898643071231c414b897b045a1d7c02e8a13105a20ec6c38059164e204c4e6817d0bc202f43668991131a1ffa14bcaed0dae06545be8225157e35641be855503663984326855d036e2f546a18d63052d11ae4bd84210fba15ec3df846b142620b43258b1688d710845c689211601116e02e8a13105a34b4027855b0bc21e143d68c12864f0fb41f5833d061e228214bcc9f1809075e1878a6682df2b9419e845b08ba11dc2358d2f17d9057602e842102de05744bd822d14e6302c74e88051cea343400585df07f634544c3824f0c8e1d7c3e08a7f1e160a5c5098435080a365457689dd044a06cc0db81bf1a862ccc67c8c4b17aa27e419381d70e662a440a7848f1b0a39845f782ab04163ccc3558c05112a0ea459043278ebe2fcc2f1866d0d850a5e785805d084205bc0ae822d14fe1f044bd8a7318163a744028e751a1a002c2ef83fb1a2a261c12786470ebe08fc02c8821009e0bdc32589cd007627240dd81bf1c1e2774422884910761e1459986af19f2312c5ea89f90c9a0a5c399814f1b0a39845f78c051e660cf451b81a10fa213ac27c860103ee252c0ff8b5e852f1f044bd89c903ce08b43af8bf30bc61b0c5b3817107d607f427c82971b162322105c33d07d60fb418985c312962c820b7c57d0af21cbc193415d845a01745398a5912ea057421789110956103c41086b50fc22b7c50381ff0d5e2de45bf81f709f207ec3be854b0bf905762108c731c1e3c2c26a87c1045a01745398a591db6302c74e88050aea)) (q (ReplayFast.packedGroup 6 0x32456f8a7b0d120cf46148ad502ba2aec37c8c6b062e0c5417989c510be216429385ff0a9622a4456408195c602541de83ad019210bc348879106c2080410c84730dce333c35a80810666042c17b416f844a05ba120c0ab1565083656f891b153e2a6c54c891312422a4c492820d061e10d42518ae308fa108432f420d95be2a7c0ae8a7b0d121f0410682f3070206ac42d86dd023e09044bd849d0c7a03b42a585f11419090656f8a9f02ba1f0438b864b1976101c357831504821f0453d85cf14d21eb40348b57163e1f2c27042419a6e2b8a106cadf15b61d7431a8b7b0589047e1798adf0f8206ac2a3871707c22f6c25587d50716105c20d87c115be29ec34482f3070209044e285e7077217fc106822d0666047a0b7cadf0d1205ba37fce1717ea39a2376c58f0eee1c32374c93917811b8e62a801d189a361236ec9d91356179a076c9530fba03b217bc1af05ee0894116889c8db72b9434a84f48daf2b6c2768772838b2b6c276871082af055c0e289808d97154446f454794f61a243bb85530a8e05842918cfe80b3016444d45f194462b7a27dc4fb0be217b2361cadf1ab2164445246b392921af22eec4eb0bb91abe503840e8d5704245ea8d0d18951a4e32d89f680571edc42c802a830727140c146799c1e388c2ba8c488cdb2f8437381ee8cd7385c5fa4665897e2da222dca9308b5197e3d68a69164e14b43e5886e876b1de41da465d92960ea43ed89b68c5f089437041a7861e069a30eca97147918565348b750d9a1b72305c1f70df627da2fdc63d0cf114964048af30a4905c62b980a902e117e63f7861d1019178e64e860b1935177e71185750c2916ce7118c690b651776305884e8b93386471589508b8f35c437f8d6e8b87028c0528b3e87e32b944ba83f08b6715d462345038a062b922abc6b312ad15165728a75162114b62038b2712f62dfa292c9e90399122e5ea8c5503be3612235ce0f186615ac40642c592a61a743e08a7b13fe237c2a88c6482532b8c0f182c50251118e0dc85dd01f1116e49b86bc82cf1514296816683eb1e8c0fa8bc6888b18445104443950a3cd43c4442185fa1e920a6c14d0811104e06080bd12190f5e21783e108250efe3ae8a051b050dc656f86890a961bc42fe4327947e1ed420f42bb94f615444ad42978db61af4222424f940e1f52121c8751801079e1ef81fa82bb021c0f382430afa15e40ae87d4849b343c172424383ce00bc04384db128625c456f868914f606e43a984ad0faa1f84503844284772b6c67b88091415079e5718087005e0cf456f868914f606e43a981e701c616046a0823b07120f3c0ba423b997230745e041e7805e2b7c3448a7b0ea606e4571833d010e136c21783e1081e231c2568a070fc205d418a87c105ca258442289530bc21a443d48bc109161e840fd83cf017e169c2fd881c810f079c2bc857d010e08ec04381e70ae616047858ad315b616a46c28575190e0fec3ce8cf902121e8c32388051db63a7446b8e750b0e1cdc6a08b3b1c1e388c68683e7189619545ea89f917de2c6c64786610c6e300c5428e951d021fbc5f28e2b1c2e315211dcae50d2a0bac5728a7314b9079e56f8689010e250c4b8802f037229ec3a982e5160507664bc86e2837b2b944ba83c707e1060e56f8a7504750556187848282332b7c34486f119a6362a089c9390dd1021e043815515be00bc04386930aa21b3c37986ed037229ec3a982e50af2127c79a874f0af62b8c785833d0f8214c40ff8e750ebe35040898961119a30a401581e682272384121880503b206f42828119017e13ac2e385c9075a252449f8b210fc2044c077411995c635047078adf0b223564686800b0c920b9474e833d0f8239842d581fb0f52093442a87e10abe2c844a583ad18e2060c2b38cf904620adc3d18bd506fa358c32681191809093641d8d2d0bc1090e3af8adb09de281431a8b7703f617a45bf897b1395079e2e381fa83b30c5c65d8afd01be13cc1c485be837b0c3c0d3c1d714c628620becd15130d05565728a5914e6224c4ba8488810f00bc3e0808715ca1a5452c8a7312ea12242d9889115222a5c56f875302fa29cc01786950ea62b7c6b989750ebe284c41d864b02aa127424a82251812361c15f892f04c505f65768b6f0c7e13e41e34155941e2b7c4d586cd077236d449f87c4816b262c4c885e0810f021c3448ade810f00bc3af808712ee25e436c8d73125e02d41318b98810f2b8c0aa8edb1e160cf42ba84d51d3a3984775817d1c4609345028adb19f220144a68d0d04621e8c1be808701c615cc46b8cfd058e321c6c28e0f1896090c5f78bd50caa19aa043c24d140a33e44a68adf04621e8c1be81d9005e29ec3a982e51ab22b6c4028a0113f62b8c0aa817d1e161f0473a875f1a82069c0de875f05ca2b8c6a081a707d60fb42d38591140a33e44a6879d0c92383c32682311a1a28045c889fb140e0cf43e08e9d1cc202fc27d8c8718962f546b1811903ce030405f8a11108a20ec38c8a8f0d6a24fc04387c51e6a17e412741e79702079c3f0862f187d06f60fd86cd1b2600ac5258a79139a23dc6c38cff057e23440de424f8c9e30120d3ca01172227ec50387c11a5a251c42a8b811b2630fc4a7895d13b202fc06081a70f0509360ec8ae302aa00bc5bf8d4115be29ec3a981fb09d6) (ReplayFast.packedGroup 6 0x14565728a7714b90cb67348a851cfa14520d8c32d03611a0e53b86ca8cff21d4332444d9cfa113220ac4151459113663b8b371e061594331893b0c6e3b7c1588eef089919ce33986108ccb29ec33246738aba2f4a322c645050d19ae5e98aa712891436744850d1d15182e59b84d50c15199e07784c08ccb1f044a98b568cbf15d43f7460b8ce2182a1b9ce6115c624ec6738e891d1628c430c83731346288212dce7504b519263318c370ba9191e3e0881e8c8b220c6d641c78a4e18dc338847f04ea11f42b28f03166e2a143e181c1838e000c0e046238a4e39f431b85350c45045e0848883022d188e3388a850c4518862c08b468c3b1304285446194fa1182221c6610f8618dc221460b88fe3c0c30582748a9f257c2a7841e8ad319d42b44563894e158a30ac579093d182e2b2847c849b093442a4607894609d22fdcedf0a7517c671185750ca90dbe0bf81fa83833a24745878506ee0dbc0e045e79c1e1bfa12dc5271cfa18dc28a8671150a129c59b825b0abf3c0c2af45d58c6e2a143388b370ad3129c781856384ea157e2b284a285630ac4339455b85623bd22a3c9ed0ce514ee4f68ef48a6b3a0c74b45279d02199a28ace811d2d13de3ce864889c31e7432344d38c8a191a253cf330d05128e799862088ff3cd4341447d9e6a188223aca9b15c9118e02a85d487e7101419484828483028c120409f813e1b521ebc013145d055e0ab8adc877b187457043b982122ec21c5c76b16650dc64388ae285ef145456d42cd89ee2b8a161c08309a50a5e445860684bf028435242298afa1a4a10cc4a715c1083e31885fa8287078c0a1415d82ba15a2100c41b08e907260f18b6c8187027406141ab902e16ca0aec2870ac5054e3bb857309f5052e497860a823f2b7c53d8462822f097c5f440f58aba25ca040c4810cc501d64a583b1196901ae707866a80d334346254059844a345a005c00b00b201ac21a830f15be020403480c90792016c53d837100ea0edc32f830f158218e4533407580d62ba41f68ca080b32b7c040800b00b201a65728a77156d0166064800b01022b7c3e0815d00b21eb403a806901ea1f8456a887681eb03d4479853b022e11f43b0887d079e343a07acadf0016057402c807501021eb403480f50cca0164005815d00ea21dc1d6833d041a28043e08adf14f61a241d6833d18521be455f832918d6214c3578a110dba06e44bd86d10939045e3e083ad067a1be4687406994d221d4498875514f601a44c180ed0b2e2f5c36c816a80eb1eb43e080c914d205941f083d7197230740d5884b18d61db44a98c290c2a11f4479853b10fa0f3c3b040598f82002c534808115be1a2456d875d0c6a1a7444f8a05041e2dec0fb82cd0aa214d436486f30dde2bd4276895d129e2bfa005cadf15c6002c18783ad022e128c54f400b95c60eb40408adf0a8a0cf437c815d0f821a2410c8381041a2844179885f10b6149c0dc877104020bdc005829700b2165c2ca815280b3020456f854502ba0bcc42d87c10702284434481b90ee20804293885f14f6116c14b811f076a08a4551863317ae03e40b588d112f624ac69687f91331002e56f86890102151410c815d15c60cf41d686f905861f041c0820d05e6217c293885b142206e43b8820105ee39840a58cf9129a08c43d1837d100a34343bb8c8718962f5436186791c1e1b8c70b8bf51cd23a0c67d886100ea1ac42ba8e230b22356400586490c9a195424086631e16283c53d8e9d150a39d415e8e7d1d2211fc33f8f3512ea1acc0e4863d00b10bde56f8a7b02ca271460e85ff0a961c72161c7c1060a28e420e87190fba212a10ccae3075a020456f8545067a057456d814b041b1f843ee8b2082971f0437c83811422281431a8ae315be1a24179885b03721dc410088710f5e2b42040cadf041a1a240408a8902960c3c3c3806b0c72328a0a5cadf0d120204544815d029621da07ac7c10d122a240ae80c914f60ec4182803f147226e443e8639122e30e4425884d0c7a157c3cb88af020e03d456d8635064106ae4d683f282971f0456f8689151203241d6833d15761be444f885315ea343c42f81b906561cac39785d103ee13940a5408181922b7c53d820d0d122b8c1d681170f82020404382c315be16446ac820d15c60eb408b80811a1a002c32480870f8239d473080c91d3a1a246a0833d1852383c55d86f918d6214c0d581d510b606e439987770ee2361464383e707f634544c387a306fa08644ba8a91146e1b4c02c42199e6a3c2c3e08087075a0cf437c80c91576214c42d886110be1cac38a87330ee236145f78201043201d43588c0485872b941f88975152e2a4444a8abb0df2214c1c0885f10b606e436e8771093a18f40e441b995be29ec0dc8cec84332b6c31a8a050b961fec568420194c2299405c4081841a2b8c1d680c915be1a241008ae507e222543c886f9058a1ddc6438adf0b2235641fd879d0c92083457183ad022e080457283f1112a28e42ba8e0f1122224c7858f33085e05947118e751cc229ec74e822d0e561ccc30b8d851a1a06f41f38d1509a619544c388050d1e12043d1855b1db60df43c28bef0cc219e431b8e811d2a2a144f682c308fe3a4473e8e6917ea385c62a86ab19f2086404042c595be29ec0dc875302e908663d789328403083457183ad022e))))) (q (q (q (ReplayFast.packedGroup 6 0x193450284ef15c6398419e8739081a3b6c4bd83ed14fa071c71185750caa12040b58e9d03ce15cc071857d0af20d6c4a589df07121ad42028e7504c2150c1a28679021604343d78443009e32ac6a141e7838e1f042bb810f15c61ce44bd840d14fa05ac74e846f067a0fac1f68d0d1db6398456d87631e1628142d381e712960e241e7839b041a1ad4202808d0a860d141b28333021604343d788e1047e0b7c4828b2483cf388c7078c710ace351430680cb19ee0a1c2c4864d0aea195424082b714fa13547758d4d15b62814277882703ce0fdc64387a911ce1f1473a86790886149c379863705f2182c035832c86b72b6c50283f706b61e843f5422992121efa0b5cadb0ec6281427789390b0227c43ee88271b6a2f041bf86cd0c620f7c0b585d8838f0c3c571810f0e720fac1f681c70f11079e56d8a0509de209c64a83f70d9a1ea40f3849c838f15dc0878ae316762b6c2e7840d14fa281440e40799e16102c76d8079038d089e29c851c827713547758e0f0ad625442358527088618dc2c3813b0c1505e614c860a8277398419641159cd22042087cadb021e1ca4571410f867a2b6c4098763140a13bc56f86a1021e1ddc08a8813021e0cf41878adf0eee15cc3508adb0ec62814277897514ea125c3f9813b01c2131451389a50792144c220413b89de044c1d98c9502760e1c4d28179145212ca08ac58b022a15c453e84971011045656d858b15be1ddc2b986a10ec6129434e8a75147e1e3c0fb8693044d043e56d88130ec628142778533021e15e440b410f9026045456d8add021e10bc1f08c0b0a660cf42b8847b08ee038415f86d516821f541448a8300f22604250822502b60174249882f04522c4a087c81318160cf4299857114fa2b7c3508adb0ec6281427783ff021e252c590820d062a0c5c336833d03fe036c2a184c3079e0ccc51b83fc8cdb19b43fd80ff0fd6224c29547fb885e2b6c502866d130203fc19086d70ff5043e56f8cb9021d205e58a892e8ff719f42f4411595be3c2c19e8adb0ec63b6c50284ef19ee3bac26a808b0d3a29d440b8a3f0e52207474e8e750f821fec070811512960f3c10683270cb6137c21b85e90a960e0c09e8c6e822b1f0456f8a7515b61d8c27785bf021e1f8444387df022a2ae4341481d95be24e43ee810e902f0cf418783c915ba298c60584831142036c1f58ba6901f3bac26a880e8aef2b74555444b9a8a33dc6ac857715be2b6c2258c3090272aac56e48118c321ed673e8535187a1ed2406c54f07961242404c9bb12be154c0a983cb06dd1ffe4b083c901611ef63de89ea8ffb15cc3b18bb887b32b845228834826331c4098436f95be29dc1e383d906dd1fce4f08ade8c932f4c5834131855204c46a28c7119ee0a1c6a68adb1336192405585248fdf171c1b9427f804202ac13f823b18210a9e15385608dab1f843b4423b99ee31c411d86d48c9335146388cf7050e353456d82a91766266a19ccadf0d4229d40b0895f0f8221e40a9833884b739847348ae504b6192454d8e9c872b1f843ee83948f1f21641728513138e2cf219cc2d506711d763f7855c878b0f143c743b58ee20ed2010ccf718e20adc6a282871a9a358c56d8c87084600645798525179600843358c10884731c415b8d45050e35346b1875c84b73984734825a821f2b6c3b184ef0b7e1fcc25d86fb0c7a108c0878b8884b7302c74e825a8ff7383c63885671a8a183406582870b1219346c28bef0ede39842408d590b4634345ae82b70a4e18dc338806b1cd239f429a8a85166e3c0c58e8eff1dde3b7c1b985c70dfd1fe641482288fe72b6c2778b4c8d67321c63885671a8a032c2c48dab0d66045c3f7c5c717911f2e63885671a1a1912154cd4519ee0a1c6a68adb02ba0aa43e4cb05121235144cd8b050f7f09fc29247b5966e3c0c67387fc8d67159c6a280cb0b1236ac35981168ebb2f4c3da42619a8a321c0848d4d1ab2358c56f8c710ace032c2c48c9f04c21d742bb45a39a8a321c0848d4d1ac631c43df8b050f6600145b885a30aed1f166a28bff0ee51efe0848d4d18e2358c58287b30b8e1b52226ce690899055654d83c902a9113661b844c8f6b321c6388c110eba0952306c0cb09c112f664e8c9b0aaa183425e419b85461d8c0cd47a5861e1e721b1c7af013222ec1b1479f8de60a5209dc51303f604ec2e2479d81c20f24241478f87460e823c4c3c90b4e120a31dc5270baa1a9431d87c28f07038445146ab9a8a31c415b8bd30d551df65c981fa8c173bac305419f880e067a3b9c8b504c116f654885bc8aaf295c2ab45c98b9239a23b6c48f09391d8676f864109aa3bfa3aec5e31b511d562f18bca8e9f2ac459c8a828e6f3b7c2ad86e3094e09d446184a28abf09d42ad855e8e63168c12846ab98da029c35547298f5a281465f471d92ea17ba388c6f30ab91bbe49d86ee8dff35141b9816912751bbe5f184d50ad1158e76f855b0dc61bbc2b144258a02109420746f38b46178c35846ef89aa3c0a371c4d50a8d1b761e3855111c90f6605580a315be29dc1e3854b0fa62e541ec46d58aaa15da123c305048d1b2e73086a51cd215d45f2460f8fd226c225ec60f09791b264cd8b050aba1ace2d18b708c3f19d430f46ab9a8a18446d482508d4b39d42938e7d0a6a1752349c55312be18fc20f87df0f91) (q (ReplayFast.packedGroup 6 0x32c04d8ae30fc2290c67c82870b122fbc4028f0b022504f657188790599049604d8e5f18e2159c6a2860d1c1e043c56e8b991b0a0f9c6ac86b317de1dbc2408adf1db6201457189430f5a3c2c26a8eeb038e161c53d887b02260f240eb8a63086a00cc1f587c1164e33e473a85a70b462d74092890108aa1692092c4431d3a06a4263863f10322bb2089cae30b0e397c63885671a8a183470783e70ede120476d89430f5a321c33c87290cc633e468685a30d5601ac5108e690c3630dc63b82990c1625d443c8a570b7a24045f884af152e053c3ad82588137321c78584d51dd6043c7078c710ace3514306846f067a026c206873912f60fb41f58edb0b4e2b744028b991b0a0f9c0898e230aea195409286b515be356404685430d660ccc73a8bef1636323c68686451a9a358c17f8e1700d6197c09e87c10fc229f449c8953070a2cac6da8b4f06ca241426086cd16d504f674e813b08863a2474586f3042a23fc2ae8648824b044c2ba8e2318e2159c6a2860d1c1e043c56e8b991b0a0f9c32a8d590d662fbc58d8c8f067a026c39c83ed07d6169c1e2838917b2201476d897b081a29f41008c871e16135477581c70c8634343228d4d1ac60bfc70b806b0cbe39d4293813d1cea2b7c6868d590aea388c6438e0f1a8a31c42c087dd0b9e0aec6da8115142604945938cf9104a1aac5108e6b1cfa14d414c860b18ee1e7c61e413d9d3a120c09d844300fe1bcc5a18672822b1f045768b6f171618fc2a589ff11c209ac0a0813d0b89044e0878add01361ce41f683eb0b4e1034100833d08de071c1878b3b086a069c0898a4908160e8c07a8adf00fa29f43e087dd1b6a043411289cd0d9a152c3818b88821b10d402d874d059e1b8207acb29011a3334279818d11dd026e07a83ed07d6169c76d810f067a2b740e38e751816069c2ba8e2318e2159c6a2860d1c1e2e646c283e70caa032c68686450b122fbc58d8c8f1a9a28fc74e880508de3c2c26a8eeb15be35646b182ff1c2e01ac2fc85270c6e19c408a87e10d6a07fc0468543013604fc0c0894312960e6c1a28365021a042c0388cde83033b6c64384d51dd636d40928cf90d5628847358e7d0f6a14d430c8a851cc221e452b8587065904fe08a810f067a2b740e38c0b034e2e646c288051a1a351463885670c8a35346ac8d6305fe01ac7078e23019616245f78b1b1c2e17e456f8e9d190e079c4a1894b030904962778a050d3a1bec21f8ad703ed045626a8eeb021e071c73a8add18163a7407a8edb067a069c2ba8e2318e2159c6a2860d1c1e2e646c283e70caa032c68686450b122fbc58d8c8f100a35346ac8d6305fe01ac70b85f90a4e18dc3388adf07da0fac2d38b410f8229cc1008c871e162f641c484830c860f345a1811514261c6459381251c4613547758d4518e2125434e89dd13b633e42aa85df052a39ac3da4125864e07f427287df1a361414615865b011a150c7308cf90c4e04340858a370606070412f411589aa3bac2ba8e2318e2159c6a2860d1c1e0f9c32a80cb0c8a16245f78b1b191e39d429386370ce21f045398975190e3c2c66e8aed16fa18fc2aa83270aba25143ef8611049a2884730811481eb043c19e8add038e39d460581a70aea388c63885671a8a18347078b991b0a0f9c32a80cb1a1a19142c48bef1636323c6a68e9d100a29cc4ba8c871e1613547758adf1ab2358c17f8e1700d617e42938363024a250c4a58949127e39847348e7d0a6a2a1415e8671030a284c5078d7514223b6c0c085850f6a089430c849d1442277425e80f4824b043c4ba8e7514e62b740e38c0b067a069c68683630fc22e646c288051a8a31c42b386451a9a35646b182ff00d6383c71180cb0b122fbc58d8e170bf22b7c74e808b190e3c2c6da81e7142635d45088edb0302089424e88c9027e2a4456f86a112ea04943b688c90e2a26f459e413f93ba25642a589bd0b5639845c4825f027e08ac67c4185862a1f843e08a7312ea0cf42378b7d15da08940e486b50b4e02342a183cf06ca0ccc3338382830311bc0e489810d6a06140c08af883cf1f846da85751c4631c42b38d450c1a383c1f3865501963434322858917de2c6c6478e750a4e2b7c3508d590f8228fc539897501163c2c7758b7d032a2bb45b785550b5627cc112863f12b215744a287c3039239843088a850d6a39a451082bd03fe39f430c81f703ce24ec15c84e5138e2f8c30f871502650d8e19e81a70aea388c63885671a8a18347078b991b0a0f9c32a80cb0c8a16245f78b1b191e20146a68d591ac60bfc0358e170bf2149c56f8e9d0402321c78584d51dd62f645908407122e3b6c1d1843316fa065431b8b430aaa19c42ae89450c22288473587b50c320a54730872919f10d6e06d8542865b29cc4ba84d51dd63b6c59b8f03163a203c76f893b0c3639843d68c5d0ef62fe2142c93905090bfe6438d4518e21b244cd875d16090a1617f83630e4d097e63885671a8a183470783e70ede120464384d51dd6168c3558e1716ba30cc226423f84be07da0f3ce7509aa3bac2d587c3150a0af4338893b17c63c0c58e880f1dc20ae430c8e610f5a21e452b8b62838f043c142416b963a3b7c407410f821e05ac3cd8ae30e522b6a0b5cadb0e5213547758adb0aee1d8c785810f1c1e31c42b38d450c1a032c67b82870b12) (ReplayFast.packedGroup 6 0x383c6ac8c710ace01f456f859109ee1e8c1be864d0caa12045f78679021e18dc135868900f21cac37d875319f2039c15b815317aa321c62a8c8b00d62884734816b02ca3b7c542855b0dc6049415c8e750c310756131822d005e364456b85a703ee2d04317852083a31e6c08e4193823209ac03e8adf0d1201e439785790afa1d040c9807d04d62b7c34480790e5e047419e83e105ba1d4c0718add049e12ac65c8bc1079e0b120c9c6d90c2e1f040dc8add125e221c04f80870f421f6417985e103aa283c4a788db03a233fa08ec87700f90466135807d00f209bc56e830f067a2cec0c983c916461d7c21a8a6300b6101c29683eb0b4e1e2408e8925045a063408c81fa83272b7c53d830f0d121d7c3bb8add086a0f242968b23032509be43b807c832732545fd41259dbe19043b0812481cf1b7c0fd87a90325039607380e51b49071e08781c684d726cc56e4241857e09f207cc5c30b5501e603c824100fa03e451f869514b235cc449896c84d31bec126c5db03ed061624f835f02df1bec0fb888715ad04e62998d7281f301f403c8af700fa01e407c818504822b7451f8d0d15be022c09e8c871c4615d47078c710ace19143d184e106fa193432a89011cc2120426a8695093e3c2c7758d5918163a744028edb173236142618bef19f219e415b810f17aa18dc62a867100d639a40b28a85166e3c0c58e880f1dbe05ac5108c8b0de6303c09c413d95be022c24f87c10d2a1d7c0b8895f02de04f4612888681f301f403c8add048203e419e8245095a0c543ea841b07c210bc60586950ebe2f6c13482b504f20932134cd910b4e2d0437083ff0ae1097e4a1887914821d2c16a425981c20a34126cb410a010916233847708c9090656e8bb4844f2b6c05480a5119228141ef416f90b20b942898d76827b1cf442986cd09fa3352092cf05163903e6571853d0279026e2c0898280f301f4113824d024a1f7c3ed85f701f201f443b873907d60fb40c281250fba3a745cd87db0fc22b741138d0d1e1609340438eeb09aa1f0463885670c8a1e8c270833d1db615d47118e0f15be0df4326865500f22b7c1f583ed18c61f04378854b0d16169c49786431b1a362a03cc2410bc613ac0a9820d0b4e026c643894b075639d41f98643079a31ac2ae86bd164e210450787f707ee1b0c3d68b1b1cc2323c623844300f23a24745864f130223ec3b8816e84831f040fd8179005614b44698d3882f31b340fd8d950a59049603e8add044e06146868f0b049a021c63885670c8a1e8c27088771db615d47118e0f15be35641be859114f6193432a81d91cc21204120809715ae196c1618cf9100a0adc5ea86c31ac619e40878739173225ec6c2812f160a39d40358e691cfa04940bc85ab1d3a24e46da4241830a2b7403e822715be1a24126808710ee0cf407c873907da0fac12080a31b6a217c076894b05e6169c4b0839a848301f443b8185044e3b6c56e8c710ace34343228f0b049a021c3d1837d15be07647308e230aea383c270864d0caa120434480f90e7225ec53d8eeb09aa16ac73a824115be1a24638856715ba343432287a306fa2fbc6c2824515b6047c277872d0ea617a2120c67908863a7449c85810c42254c22d80ed022a362c31f8a110ed9049676d812481f32b7c53d80f90f4e04ba0ecc75f128626d453484f110f636d40fb81d90c5a0904366424d8f3621da122cadd173108ae5da8adc844f2b745da41e795a62b6a0c2c07d030a21da0e3c6371cd2182c0b28a84831b13ac080872118a5061656f830f067a2b7421a81d714c614b41f5818515be29ec5fe855306ba0c4444e82250df906160d383c9176a016c2d389390ebe2cec344811d045a0afc2f241818a620f4208fc8bf15b5047656f8689023a047c30285dd03f505e677584d50c4505ae30d899c82cb303c29a410f9cea149a03ec07d021e071c56e83e9105e0f84255831705ae1f5420d842f0d5e0c543f0816507c211bc2b8808d14fa11ec23b8b290f36302c56f86a10b4e0d6c5a08333084a09a40b5416595c61eb44a1891902f205943a4416382c6315a0bccae311e6089a0b5c62f0bfd05061378bc081371ce450d848280fb2b7c03e8ad9013504e626a8eeb166e3c0c331893b0c6e0ac40b541258f8631dc0bc407d824a3b6c1f583ed12f62b8c19e846f1cc2071c04d85731e16043c7078c710ace351430680cb15be35643bb807d15ba201473a8c630aa61f044af84fb1a1a23843228d4d0b12358c3268651090203d409785ab098205046c281388283198463885671a8a032c56e86450b12353426a8eeb17de19e4221810d1d3a0adc3ee828519f104be4ee8b6a821b35145e98aeb00d639a473e85350532182c63b8c3d0b5618642e3844481eb257c56f85530f8223843bb86a113760cdc3f98ba30d2501f604d81c7024a0fac1f6810f15c60cf4237830f18c601f456f830f07d60fb41e487890b4e1f0422788e880fb103456e843508160c3c21a8b2715be154c3bb82010ae60f243c485a70f822c8c1e288e9165603d448f807d021a08944e6812f13ba2f02086c10d15b904fe56e8adf0d421ddc4dd87f3044a09cc086412595c6285453e8739038e026c2b98adf0eee1a844dd87f30f9e2b740eb8693048a1e3c3b381e88137356456f810f038e04941878add1732361463885671a8a))) (q (q (ReplayFast.packedGroup 6 0x13c15a82cf15dd01661e4830f085a0086241840701b6037c54e400198e2159c56e8d0d0c8a1e8c0108d851d3a08ac0158ae500b23bac4ba8a730272201456f86a10d3a2a2473080010a6604bc4978f0b1ab229c407a8bef0cf200ec0c2c087030900ee6438e6118e2159c3d184e11c1e0f9c71185750caa120473a802b1a8a35346b182ff00d606347348e7d0dfe1c4449d400195ca1a845448ae30d3a2b741878435045a00040eb840b0f12062c01d8980845b2b7421a876315ca24bc205818b0e6a2604116822507b61a9c37d41d59426279209ccd0d18e233dc15b80591dd639d42b38add0c8a1e8c2708e0f004236141f38a0504561d8c2778e9d00562b942ba87290a6604e473081d51e16321c6a281310b12385c5f787e30f7a1dbc6478adf016a06340358e69049f39f40e640b595ca14cc34e892f0d4213bc5398763044e1f044ba8a05016a224c29585030d060b9441c87ba816b14cc4ba8a050ec613bc3f5862b125e09a44438849106202d41594139940a14cc2c5824e80b304e43478add100a10bc63885671a1a19143d184e11c1e00846c283e709de3a74115802b15ca15d439485331cc2097c711865509022b7c6ac8a71042a1a845f786791e163b6c139863504d600bc2bc857d0e821f1c02c83be84e7043c31b8c871cc239d46c2802b18e235146a68d6305fe01ac7348e7d04c60492017c6350d4214cc56e876309de127c37d83bf07b606fc017898104df176c34d426b95ca1a841b3854909e9098e49d86f31a8615743f7425f8e522b8c1318adc842b2b7c350858b04bd04e6115802b15ca085409c8579093e2b7a10ac7291cc200ac6868c7119ee0adc73a856715ba19143d184e11c1e00846c283e71d3a35142c48bef0ede120410a802b15ca08ac2998a050ec613bc2c5824e842b321c0988b5d021e08543948ae304c62b7210ac06b1cd2059473e8a85057a3c2c0e68edb0ac50636730806b1cd205940878a85057a06320e6ce6118e224ec0b58e891d1628c43798a21042a0734128426387920c3c24180db01be2a74651425f92be15cc3b18adf19ae054c3bb8553087a0dba127c3dd1019075668e82c30379061e638810f0c76175403587c30de6350c664825480432b7407082bf05120a3c115802b15ca2b7c12c802b04562b741278729030e321c6868c7119ee0adc1dc8d591ac62b7c73085751c46383c2b386450f4613844fc864d0caa120473a8e9d1a8a098433c810f1e163b6c31b8021150a13542a384a704ea128c2b28f030a763b7c0d8806b1cd239f40ea893b1d123a2c51886f3042a23fc0e682a684b3185409c41b19a8a321c686827f15b900866868add0f8605947448e8b1cd22414010806a830f2b9456e853301c20afc1448a050ec613bc2c5895f07ba1f042a78491079608940c381b10365093e3d2899e849b28143d08540848b2eb4294418d89aa06320eac11d0aea184a0e8c575188d06e65718a570b25064e0b58562824b0594092418d97c615a20bccadf11220f541e3413d990e006439841199cc2385c5ae811882770afc2eb413795ca296425b4125950a158a08ecedb1cd6059473e8a850ac624ec677816a823338ac365407d8ebe1c940a7407995ba2b7c3448a7b17ae1c3c33e822d0e6900ae03e88770056046403e8877067a00ac319807912f60f844ee89a113fa29f40978ade82332bdc39c40fb8b9e24e43af85370afe17dc4ff852b098d03b656f86890de2152c02d85fc81cf25ec48b402b80fa09ac3af807915be3c2c08c819301ce2b7404380ed093e04e42998185100a04f467c814f190e39840158617049903b60c98adf04d601f456e875f023a0cf4076861701f61f841068887129607fc29885bf09e62bf4282873881f7064c08c807d01ce09ac56f8add010e03b42ed8617023e15d47118e0f1ab231c42b3859109ee343432287a306fa193432a84d51dd6047419e8f0b1db61d7c0ec8e6109021ce45cc897b07da0fac6c28b190b4e2fbc74e86791cea110c2d5885f031a0f3c179402b9dd6135454d8e9d1db615d47118e0f1ab231c42b38adf0b2213dc56e8d0d0c8a1e8c1be864d0caa120415b8bd50d8619e408786370ce22a4454b8a7b0d121cac3a287531b0a31540358e6902ca2a1459b8f03163a203c76f816b1442322c2f18555052600ac47e89fb099d03b608c85751c46383c6ac8c710ace01f456f859109ee039c56e8d0d0c8a1e8c1be864d0caa064c135808714f61354775811d067a3c2c3448edb00f21cac3a287531b0a03b45f78e9d1636323c09287e1041a1f6c4a581371d3a2b7c56e8c710ace3434322875f0f8229ec7858d591db6383c0bc85e309d6054c0798e75109e321c29880fb0aba1bec6908bd519f2322c62a8e17027504de22e835906a2398474486791cea110a092c1190aea388c7078d5918e2159c03e8adf0b2213dc0738add1a1a19143d1837d0c9a195413580790e8a36145f78b1b191e021c3448a7b0e561d4c0768e9d03721354775811d067a3c2c76d81d905e6398433c873907da0fac2d38e75079e110c6da85aa81cf2b7c03c811d067a0f8416e807d0f1609140c981191e1609ac344875f18e2159c56e8d0d0faa093c2178645095a32e418a8bdb03a22a6c51a849f0272097c2998e9d100a105c20d868f04b2398409b8d431b0a075476d85751c46) (ReplayFast.packedGroup 6 0x1eb444f8b2718fa20640fb86d916a9042e62280b5816a15d47118c710ace35143068e0f005636141f38655019608ac56e8d0d0c8a16245f78b1b191e042c12f8e610cf2043c56f8f0b1dd604e44028d4d1d3a04740158d8518e2159c6a280cb045602d456e8d0d0c8a16245f7810b04be398433c8adf1e1613547758139100a15d4711860d1c1e0f9c32a8b1b191e353474e869d024a2b942a9895f0b16107a092cd591ac60bfc0358e691db61a9208eccf9056e2bac0358e6902ca2a1415e811d15ca29dc4ba812f1e163bac0a985ab0dde39d473e411d990e0492085c22b016a2b742178139100a15d47118c710ace35143068e0f005636141f3865501963434322858917de2c6c6478d4d15be3a7408e8e610cf2043c0b78cf9056e2bac0358e6902ca2a1415e8f0b1db635640c38001045602d456e813915be10bc08e8d591cc2351463885671a1a19146a6802b1b0a20140b78cf9056e2bac0358e69019616245f786790aea388c3068e0f07ce195458d8c8f15ca29dc0f08553021604fc5104187990e1aac0c9416f816a15d47118c710ace35143068e0f005636141f38655019608ac56e8d0d0c8a16245f78b1b191e2b7c09c842f023a398433c810f0d1e20146a68ae51d3a356476d8d630c6e085464382ff00d639a40b28a8509aa09c473a8c711cfa098a09cc22b016a2b74572802b15b615d47118c710ace35143068e0f1b0a0f9c32a80cb1a1a19142c48bef1636323c3948e6119ee0adc0e8810f1e163a7410a8c87026201ac7348165150a0af473a8e7d039a3b6c2b141259cc202d40358e690aea388c63885671a8a1834707802b1b0a0f9c32a80cb15ba19142c48bef1636323c74e8e75049e063205ac22b00562b7c572853302de0c3c05a800115ba10d402d818719f20f2412f8ae3040229dc4ba812f1e1613547758d8514ce2f64241804502723b6c06f81250592094a092cadd1ab2201463885671a8a183470783e701963434322858917de1dbc73084811a9a2b9453b822b056e2bac5e98e1716ba096c0928c32830f1a7411640b5816a2b6a0b7c22b15be008208ccae5128621e452b87ad187609142bc84d6821705940878e9d150a0af4730816b09aa09c2015c00103b6077435a822b03be0a4c56e8ae50a662b7c53b828504f6042c4ba825f0f8204bc571828d0c86046444a889307a600ac509832918720acc604863f13ae276449783c7110e139426e81590f2a216c1da813300121aea08cc001045609ec0ed81dd0d6a077c085825f15c6190c56e8ae515be29dc4ba812f0f821f4434182e50056284c1058158805708ac00081df15ca2b7c53b810b052609dc56e81db04be03d46438e751c1e31c42b38d450c1a032c68686450b1219346ac8d4d1ac61944730848112ea04bc26a8eeb03ba1ad478585331c463a742058edb030e2014015811904d21a740c58b6502dd061e6438e0f15be31c42b38d450c1a032c56e8d0d0c8a16243268d591a9a358c328848119ee06c41308b5d030d042e0008adf04562b740ed81dd0d6a077c217811d15c62b7421780e1057e120c2038a7f00aa042c2cd8a9c852707740ed827b03be07841858a8915c5091657282450b5908ae56e8aaa832728840c941358e3a2b92015cc710f8a327c2ae85c70269000611580010056302c572428f857e0a22146c0e109050a165288a011b3d09c61588f0b094e3b6c76f855e827f351456d8add100a33e46388d0d056e2f4c30886ab1ade35c4643877702a6242c13881bb1301049630886ab1ade04fc643411d8f5a00ec146805995ca21ec2ab402195ca0c3c2168059080e2b8c4bd802080772b94010ca5712ad00060108e231c1e31c42b3800119f20a1c3d184e115b62b744028d0d056e2f544fc864d0aea195474e822b00562b9456f8a77023a3bac26a825f1e163984240803b0b221b0c33c8d5901ea321c76d8284807700846388567000233e414387a315b62b744028d0d056e2f544fc802b0456047412f8e611e162b9456f8a7712ea04bc7758e9d0f8a19e46ac80f5007604946c2428d92f61abc63e428598e20a1c15b8bd51ac639d429381190baa30443e186f3096909fe24f8a7712ea04bc61c82b30c7e123c4438d8b16a5049607082bf138104760108e231c1e31c42b3800119f20a1c3d184e115b62b744028d0d056e2f544fc864d0aea195473a8e9d045600ac572868f1e163b6c26a825f1cc2120408e8af70d86350c33c86610f8618dc5428547094e09d425185651e0614ec76f893b1cfa39a4035842b04fe315208ec0211c46383c6388567000233e414387a309c22b6c56e88051a1a0adc5ea89f90c9a15d432a802b0456097c730848115be3b6c785868f085e2b9453b8e751d3a1f1433c85270c6e356407a8423190e01ac08e8e69144239f409286ab12763614692878484ff361407089c084e72b9443c807d154109a656d8add100a33e468684231ab1097e5728a7312ea295c43c8488804308ac0158ae512ea00845718a5710f229cc244402180022b6c0158ae515ba0c3c4ba84351c1e31c42b38cf9050e1e8c27088051a1a0adc5ea89f90c9a39d474e822b0f4a36145f7876f0792016c5398edb15be1a8478583bb0042102c775841b09aa2a24730848104be2d74087812f0baa04e43e1425f95d6315209ccadd1d123a2c6c48d4306ee)) (q (ReplayFast.packedGroup 6 0x1f743f0802f15be00ac05a875f00020074277869d110e24bc5908531169101ae70b806b0bf2026c2c38e75088501f605a802b15ba021c76d8adf18e2159c6868645000200bc0ec870b15be29ec03e812f0c7a25ec6a48c3880fb00843e0807d004200046388567005e00ac56f859103ea398433c8a7b0aea383c6ac84f70f4629c4326876f1c462c6c64780b5015605c4378854b0aaa321c345855d091601ac04d8e9d0b0203ea03ec2e510a2284c593807c821700040178add0e1612b203ec07d028104060158adf005e02d404580211816000422b8add050a04041de810b005e000456e870b0959042e043827f0e16245a080c7c104f607cc0f886b509061da42038087065100be01780b515be15f42bc8ae5005614cc36d892f0e82185a017ce0f0042388c638856715ba343432287a314e200ac0178cf9056e2b6c4028bd50d862c6c0808d8518aa01ac70b85f9016a2b7c5728a7704e6398473481650aea16446ac84f70c9a1954647810f18163a7454282bd1e16127c76d873702d6288430888150d4a2bdc7758add15b6201467c8d0d1ab22b7c05a8021005600040f08c710d1e160c25a8c870eee30940a9823d110e060a080c02f15b602d467e80b500562b7c56e81010e8a044c00080b504ee00bc56d8add03b607740854113810e185c2ed81bc820300ac56f8ae514ee25d429f402f816a2b940158adf04b22b9456f802b016a00042998635005e18d456e8ae50a662b7c0f082770b52127c37d838b037e061456e842f0942260402e826e805f09ac54b802f0e82030c497402f816a00841428add005600bc509842f010e09fa079c8a706ad03b65098b2681cb08ec002866a816b2aac56e407d8fba1ba2010c0210056079c03e8021005602d43af853d1286000443b8b3b01e632a40f184b115be12fc121811c80fb0084572802b016a26d400081e110ee046459d807c816b02d45728adf004200ac00081e112ea145205ac02115c22b7421a800103e607c4186894301ca3694205882b185501e656d84ef00561d7c49c824d030235ca010c02100f2000456e80b480f30c3c56f8add005610d42968b2702262b842c0893914f603b403c81fb0fba0402089c02103be0002086cae512ea2a1a010c02115ca00ac52c800103c225d453982f080432b741878ae515c600ac21a8adf15560a1453b802107e215144ba8895152e2cec5938af707922c8c0768daf178220f4159410b885e1ad41f18d190815039e57588050551026e73081c6805708ac015810b0002078437a8adf14f616044a989390fba36d40f281e30e16049404d8a0719e61c644bd8114813715d47078c710ace351430680cb15ba343432285890c9a00040f0802b0456042c37a8bc70ede077c0f181e50e1604947118b1b191e173c56f8a7b02263b6c40289390fba36d46058d4d1ab2358c6c28f0b104a2c14035865f013624845498a99021a1f7453d8581127213bc3b189f10976123c097863d01ce3552086ccf9056e04343ee8a7b10f625bc33287ad05ca06a436c812e821b39840878e750219026e7078c710ace35140658add1a1a19142c4800103c200ac115810b0dea2f1c0ef81e303ca1c2c0928e23163636146a68d591ac62c14035865f0aea1834326876f191e16042e78adf14f6044c76d880512721f746da8c0b1e16167404d888d1cc217ac0878cf9056e39d4086412595ba173c56f8a7b022600040f086f50b021f7449c843514ce102c593897b07d604bc66686e909e6062409985cd13021d6c3b384268227160456d8a051039042e56e822b0056302c572800103ca078c41740b5834e114c0eb402b98e2159c6a2860d1c1e00ac6c283e715ba34343228001016a032c2c48bc70ede356456f8e9d0456042c71185751636323c0928113021604943e08001016a2b7c53d84d51dd6383c56e8c710ace34343228d45019616245e38e23163618340158d8507ce1dbc2ba8c8f0e16356474e822b067a3c2c590813f100a3b6c0b780b500021c2c1158e9d00563614085812515be29ec3e08f0b067a2c8409f8add1db620144a58e0f18e2159c68686451a8a032c2c48bc71c462c6c30683e70ede15d46478d591a9a358c0f084ef0ec62814394869d0cba0fdc730892f0f5219e42e0810f0c6e061c4a5876309de1a7432e892f0b8228141fb87c114f600040f08457050a25d448b812f13a604e44c6848f0fbe2a5c4aa41878c162a140b28e6900d60bfc0b0851282df33e400e82b700d62f4c32f810f0c6e19c40b7801d00d61c2c76d8bd9067a2c841d583a31e1613547758e9d08ae101c2198b430c2228847358165150a2cdc7818b1d101e3b7c0b58e6110f2067a0b7c60b150a05947348e610b0e39d4221411395c6397c2c387290cf22b6c00e8663100a01ac7348c37150a0af47858edb02260ce4305413f9296383c56e8c710ace343432280011a8a032c2c48bc71c462c6c30683e70ede15d4647870b1ab235346b18adf15b633dc2778763140a1ca434e865d056e0fdc730892f0f92074441385c100d6043c7348165150a0af409f87a915b6281422b8975044e07ec0e289911a922e0209fcedb0c1504e64a584ef0ec6197449784ba824b2b7400080b50e160f84255410b816a000438581e30456042c08ecadf14f62b7421a87c1023a2b743c483eb14cd0476571894310f6) (ReplayFast.packedGroup 6 0x108456f8a7b1a1a05c42c48bef021e0c1476d8e230b0e3bac56c8c871ab21dd406e806b15c22b7c43d8a7b000210843e083050b0224d443a86c50cfe027c56d81b10ec61a7403e85eb0df6036443a893510f629ec0df86d9011e22e428540d983ee2a640578653093205cc06c801902be08bc21b40dd9d3a35045908e5f074a0ebc0798b0d100a2f6459781c508662d0c0978195160a155473a81ab0aba1f945e986370c220372079cd59190e31c42b3801d1a8a032c68681710b122fbc0878e2309aa33dc07285a30356020431b8671029609d423e816b166e2a1461b81870896184409e875481bb061c12640d9960616640fd852310ca297a04fc7c100022cbc0e281d71b25021e0008c73143e18e2035cae308de0cf400083a9060a2b7c53d8d4100d631cc1218b0d165e287c6cb83eb142614144b185a703fe0dec3e0812f03ae0ccc5b0406b80022b8c6a08adf15b601ac571833d00020c141d48abd0f822b8456f8adb0d3a350453d808714f62b8c0008d4107d60fb42d382bb0a9a0ccc1bd850503fa131a043c0871aca0002043c2bb110e245c61c863d016101ae444888d124217aa00ec01d15ba2aaa00ec06b04be2b8c035801d00020ea41828b2106820fc2035c8770002350400ec87701b22b7404f8953003a2b8456f857b15ba059c56e8001083a1f54043806a81b304dc56f409f83be007407089c1057d01f634e807c810f1f844438719172d01ae00087c10e2e192a00ec01d15ba16040718834803b007457288a711161f040868975013e1a6200ec001003a2b7426d806b15be15ec06c8a3f114e03cc0fb8a130406021a06ccadf03be1f04552821301b20fac1f683d881b329ec00084db08de077c12e845d14260d0c57680e713a22912043c25d07d60f62035c12315ba2b6c06c8add00d600740008adb09b6021c15f87c115be15ec34e80dd04ce01f4443897b11121b14288870100320ea41a281fb03b2141206cc11f0002136c04380d915bd007600e8ae08247048c57241678002136c04340dd8af62b6c34e87e912a61f0400080870e2e097206cca7b0d3a152c38d807c812f2b744e1850480d72b7421a806b012e2b8400082fd057e20d406c80dd0a0a101a08fc88d02cd025e04b80011b2e2b7204bcadb012e2b8c0198adc803b2b6c08f86590039025e000806b05fa2b7462d809707d6093a04bc00105fa1c8a00ecadb003a025a127c33d05f501ae0358aab15b901ae5728a7300020fc452c806b11262b7421a864b1ae5089e76d8e230b661f0c542880b179a39f449d85fb0dc6052c1138274849b07d45428b370cea052c13a847d185e05aa11dc2990ce231dc11d424387da142211dcb37029608ea09fcbe302d6200c09f8eff161e09d2120c63703a31f0c3388a8502822cdc0e88274847705ac23e82748473222c11c40b392c2254c0594239912a1e42117c97b0821002e0058adc81f31f0c07c8184845b01cc577422b92a62e3a113c47d042b13540b541839db6060a105c4ed10350826625819283073bac26a8182812f025c263400b801620ca01bc2bb006d073e31b81ce83eb161c61b4037914e0baa017c037005d07ce2ba8e61179e0dca086cae514b204320e1c1c303f107c643c8d3a83cf0b8c16340f3947e229c19280f283b313a4000830900aa1c6418186850f01075e4a987c11872316407741899c4631a40c441cd824a39f43e18637127631dc2fd84d50399073e5428a53039d07460b584a2839b0ac40e641cf97c619d40a08275094613540b541cd828205ac30340b595be02d42ac86108083000456d823900822e0a0e3cb05088e064a0e2c001083a1c620dfc6c50d3a02fc3b18581126a01f40fb80af011e04cc45e81bd8f5604bc0fd40bf8ec6160449a84e90876126405f807c83631d8c2748c9708761bea0d4c97b12ea1cea0d3ca85033f2cdc0b541939756063645a87b2830b1f0c0b285870309036e00980db16b5036657081f301b209f2085cc711a1a05c40858d6d175503966868c7119ee0adc0728adc831315d408e41198b0e04620c3ce230b9106167308bcc83072a1415e8671029609d459b816b08f900de47b803683030be41288e19045d05f600683d682e3159c3228adc82df2b741fd817c82d73c0c423415d9c321f8a0a5cf0b08fd050678584a6827f3c2c2b64139991e149a092c4810a4d047664786608233195c33141018fd20402003cbc3000d039e1208ae08043008407340a18dda2b8204fc0a1013d045e0088300822b10e45ed4097812e0b0a010c0210fed042e0108d0d0aba1fdc0858adc82270aac2f8410f88f217c2085cbff11060572080c79903ee07ec2a5871a81f71df457140b59ab233dc63886ab039e112a04dc8ed129e24f4104407d8fd2052a03cc41d115501ae572889112fa1222017c03711f2239a015c89511160b1a010c11715b900763b584ef1272060200cca7b025d0006015887715be040401085751c1e00ac2c88c710ace356427b8add1a1a19143d18a710c9a000401781f50ede388c58d8c8f016a3b6c26a8f0b02163bac00e8019199220143c28adb00f22b4c74e8e610cf239d4221401d821600bc0808f0b067a01f477584d51db600842ba8e0f00562b7c2c88c710ace356427b8add1a1a19143d18a710c9a000401781f50ede388c58d8c8f067a1f7474e806b0fb6)))) (q (q (q (ReplayFast.packedGroup 6 0x284c61c40738a220dc2033c879037101965858471168a180a030c7d5105e281c4f186e6804f03740008065060a077c013806106960d24033807315b62b744d982bf00fe020403e8225010e2b7c36687c114f621ec5c0863d0db22c0c3fc8750810f284c04b8916810301843e0834b004e330c56f407f81ba2b7426d800080fb019c06e86cd03be2b744d987c100e6038456d83c1004e01942788001060a01f40fe8afd09e601fc56d809d0c5625e43f580ed139d01fe66581f680fb03740308001060a18e448b8d5515bd01ce5cc8adc80cf01cc0338adc80e72b6c5cc8adc80cf009c4a180dd004e161c0308e75067a397c0ef89b3006600746388b9919ee343415b8d450ace032c14385890ffa321c08580d915e6178c12a85b30f861384089808100ca13c4000830500e606c409d8e9d095a060a030c0dd00ca009c27881df00020c140708b9d00ce2d2c1688add12c22e644d982bf15b634d403081b10e86026a030cadf00c203740338add17322b6c07081df057e34d44d987c100020b444b08305004e2e7403284f10d3a29ec43d8abf0df607dc19981fd011e138c04c8437148e0b5428281f100f9018606e806715ba077c15f83c305162e6456d87c1000203841688961060a0e5c1d78ba500c2009c5ce8a0719e62c9c1fa871912f610a403f8469010e117c56f8a7d1a1e06f2033c0dd00c2019c0008305004e03845ce806509e2077c56e8953173226cc15f85d715b60f0c51281b1095a105454d807d12f60234000830508660f341088b2714fa2b6c4a9887505821d42046c0a108d2117c56f8a7d003208aa03ec0dd00020c1420a81df057e0f0c22e825d08d210cc050406181ba0004182802701c22e740ef82470752318c0d487c110ea2b7455e850b0fa22e644d982bf116e22cc45c85d715b626bc69f86cc804f03740ef8001060a01940708ae3067a091c3c183a90332318c0d487c1078a2b7455e83a1173226cc15f83cd15b60f0c14584ad082a2bbc1ba8061121e142c46f837706660da456f82e90a22006432382bb00fa26c402e802680c303740008ae30f062b740ef82bf01c20cf418283a91366091c5cc8adb095a175c55e87c10352318c03280af01ba00045718add060a077c4d980e1048e2e6456d84150ec60afc2eb833d07522af43e08c6308de284c38c89171a060fac03084f3063634242df4061860a038457183a9074206646668307011a189c4b18061052d02be077876310962e2c4e9888d0d9a27740998adf015e1a7408040dd8cde2b72061c12b08da2b9c232406595ba01ac5cc81df15b6019457180e101ce2b7c43d869d110d028614580e10e9d021e238898908be29f40a6407f95c621e452b8acf056501ce56d8a3f011606c2033c0a3010d019600087e10fba310a030c07f00e601ec1568bb680bf2b9453b8cc4809f013c572405b95ca226435685ac80a715d4623404f94ee366a023cadb083a1ada018cadd00620106005801c806310d40188a9b00b61a84011801f14ee010421a80311536016c023804f0116014a027c14308de2b6c14f8149156a308c22b8ba6808f2a7c0184041800203ec37a8995009e2b6c02081b7083a07940238968809f160454d88dd009d014e46e804e80630f2401880e3061e120a018c0310d4229dc18780531a820f24187828d086a00c402d86a1026a0d9c448859f0986331c0278adb04f206dc20e819a80a700044b3839d112a0912018ce9d0062321c1fd805b1992081c21a830f02aa1e9406480df119601ac6388001003a310412f83310c96351476d81450e1205447308cf71cea2aa4065840b1dd60a1c686805f009e11e415b80dd059e03f46ac82610326143464d85610302074c3f2815d125a03e40e740318062000421a82fd00a6192c56d879d0d3a1ddc346865b078e191a029c031000210d42b987770d4229dc54d86f501f6014c65b81e50081014e1118219132900c6350800b012a03cc3bb8a9b0b1e019c53b80fb12ea00c456d81490436014c03240318d421ddc54d858f00ce01840318a7701422a2c13b889711321bec01880c30c7e0432018c03100ba1002086c0ff04d903ee4ba8cf481e70eb41878b2c80cb002c04a897519ea019421887f280cf0a8c14885e480c3018403340dd8046007c5d7817a80cf019c10d40db95360d3206ccd45193e08a43b940bf89ee13842c88d45019502ee2d981d081572b8c1d683708153072c0e1409f80f601fc116409b95b613a4209890d020e0bca035c00100d62b7418284ac810f2b8c43a8935015202ac07d406b95ba00041828ae100d61f040438a73011621e452b8975013e287c0e28249056608944ee81c905ae02fc1f585050b4e2b7c0ff8b9d1102240431f8d4101b62a5c1658599147e25843ff809b03ee1b4c60a80bb07b502fe6398000813f2b84035808712ea295c0458a7315b61d8c51f87ab15be21ec09786fb192e25640fd408780d6161c77580011b0a2b8400e84d518e2159c6a280cb0842388c76d87c115be29ec43d8d0d02e216240878bef013e0cf41a580871cbe236473a8ad915b633dc3f28c870ec61a7415b810b038e06ac3e1823b053239f43388187029609d423e816b166e2a1474e86c512a633ac05f85eb0df607dc4a088f105aa2a4c54c865304a219ec267409f9b0a31c42b3801d1a8a032c0008ae100d6) (ReplayFast.packedGroup 6 0xcc56f84a911e202e2040c0d715ca218c00a808115c602ac1d6846f012a1ebc1b280e715ca11bc18b83930e162a546318629195d039e07382e7063a0c7c6a380d301d2079466640e998c6153419984630a862a52073cadb140a173c3e089530fba0b7c56f82bb0d3a12a426386fb0982139c11b85bb086d038e50282e504162c0a06bcae510c6005456d8921004e01cc56f85cf111a1bec3b1825681032b94431833d15c601cc00a8adb010200cc447870715be02e63e0898315322a4c3ee8953057629ec34e84a90df607dc2a688ed09be1e4c10780b881032b943f3833d15c6223c2f9407395be0204491892701ae2b940138ae10b2e28cc07183ad067a17cc03940e381ae2b940138ae115be165c0408a330d8a2b8a06bcadf0102078407186a1119d02863e88c6309fe2b8a04ec3dd15c902060408a7b15bd020600a8adb01022b8c56f809d15c216542cb80a1067a02ac3d786d90d3a12e2050c9231252091204ec9231252009c122408195ba02841828923124e24a4071801515b6091443185950b2e00cc36c803f0d8a15340fb86fb0f82027419985d1136232bc04040a1924624a40508ae50b5a2b7406b8ae10b2a165c17540d78522035a050c927122a005456d80a115c60cf405587af0f9a217c1d6846f012a0d940138ae10b2e165449187c10db232b432c8ca50c3902860138ae11246249c48e801515b61f042cb85950f5a28143c686d9195a0b0431581a10a3d0276493833d05ae2b8c10186a913cd005600a8aab15b9005600a8adc807b00f46938856812f012c07b85b50c110246064804280fb0a7c2838c66802b302c5728adf0082025c04889211226246c49280a1013a01f453d8015060a039c07685b501d20fb404d40ed99121f5433f86010c7a006461c897b1ae9039e5728a7b012e2b8c389809a802b2b7c6058ae50122246c050807d013a24944898921012e00545728a7b00821f0407380950e26189c0f740e795c61eb407385050112189a074c73912321a5a073cae5095a29ec6398739123233cc20387f114261f0431e8aec80fb0e3c16b8639095a2e14203822500f9028604b8cba813b1c2c00a8be08123302c04e8875012e247c487888f00822b8c5728cbb0d8229f41d6829f0192025402180ab08de0d9403887af04021f0404883050c9604a41e28265044102461d68041053e032404a804319761c4c0488a07140a141c0fc8205010a2a3c3668315029902461d6829f019202540218bdd07ee024427786b917be07e204ec5810b39026e38586b501121f04313409781262b946058add1555024e013806a811f2b6c561809280572b740158097011e078439f8a02811f009c572809b011e25ec56f8a77013a009c57288790135027652b85b88137201456d8af31a42347c33e802b0522025c6648ae3004e03545728adf14ee039c04d82bf0fea0a2439981db03ba1ad4321823910e61f4c02a809911cd026e01580d5012e1cfc660408f811e009c572408f811e1ec4050809d15c600ac04b808f15be29dc06a87330e7e201456d82911a3e0afc14481db03ba1ad42038643047206943e9809a81432b7c53b80f4813b00ac56f8a7701aa201456d82911a3e027456f880515b62bcc6908d1f0cfa257c076409d857e028414481db03ba1ad420381a50139023e074800f011d03b62a982d5150103a6015808f002e356a047c08f0056347c06a86b50502068c203408f8056004c04740e78056025c337808d81b62b92015cadd057e00ac04b80e105022a6c0138ae480571f040738adb0002025c56e8d211a3e1a043438af3004e0c145728a7300562b7415f802715ca000418280e715b62b7404b80e901da048408d8a3b155603844a5825f072e2b8c44a808c81db2b740138001060a1f0455580e104be03b4571402b91ce1b340a68a0911822b8c15f80e1004e2b9453983050f820a04321802b15222a5c3dc848c81db190c0f340e98e8e03a414040e7900a2b7204bc09715b9037e56680710d7d02be0ef8ae503c202bc12240dd80e20dc2066ca4d15c902be53b8ade812f201456d8d1f015e2b8c066802701aa2b9456f8a77012e25ec06e81db03ba1ad4203823903460694323808d0135037606a829105120afa04bc02715ca2b7c57180d5012e08e418b8315031d03664458ae4819b02bc57180cd06820004013830507522b944458b20819b009c5728975155617bc56f40af804e1332050c02710f22b9204ec9590137149447381270f6e17d204cc4d102fd025e5728a770b5a017c660408d94e61f0468087d112c20a3200ac011002a023457285050d4602345728011002a14142038a13012e2b8c4988099011a2b9400880150a0a299c56e40998fba1eb4201809907c62b7204cc011002a2b94282801705ae085c53e87dd12a621d42038a130f822bb404c863d15bd026653e879505aa1d5c4754097802200540468ae50a0a005c3608ac703c2025c5338adc812f2b7c53e8011002a02345728505012e2b842038a1315322a4c4a987dd15ba10bc61c87c10c7a215442e81e905ca152c367877107de2caa04bc08d004e2b92046cba9012e00044588b0d12ea29cc5098add1b2e2b7c12487c10119025e54d834d15b9024e28085d2811f003400a80cc811b0aec31e863f0c1d021e509825c8103141448b407f95c6024c1bc836480fb)) (q (ReplayFast.packedGroup 6 0x4345708d8504be398476d86470a5e3bac28180cd08e204d401c80371a8a34340b8858917de11e402880f7190e04bc0048d0d0062365c6a185830552112c0e9815d0fca014c1204009821e02d400d801f004633240a280090aaa133c5078bf6801334342ae80210b66049431b8671028209d4004816b166e2a143e181651d1236245e18187069e30c410e806d043e33dc150842919c502d66a185830fca157431b8021017502861ae8ae1066a046a035c06b15c6097c57080e080d7009c03580c88053002413a4007800e009c1a3806b03c6034a003c1e107220e3408680f7019231c4000801d01fe091441180511a8a2b8c7308e750b720cec0238b8715c2361401b8add1a1a10540b8858917de046c022852f115e328c08a8409080e356476d8029021e321c20c8a13086603942d980a1016a275c0c380070399046e08680f710462b8c19d85a6822b0434323411383c60b5a086c34b0d3d042e4b0891b0731002e005801c8203002c00e40ff803a3514638856701950026251800908f90036004800c81fb002400640f990f22b92018c03115c90206004808081ef29dc57240f58012089a079c23915c903be004814a81db05e457240e981ea2b92073c15515c9038e1b78ae481bb1a0c57240db835a2b9206bc0091159033e2998ae481870bbc57240b192ea2b92054c6bf15c902863eb8ae4813f3374572409b914e2b9204bc2b315c9022e43c8ae4810f2d14572408580122a52041c6a715c901fe00486c080e323245724067847a2b92032c4c515c9018e1e38ae480c32244572405d90f22b9202bc89315c901464ba8ae4808f2944572404392fe2b9201cca9115c900de54b8ae4801b2b9456e8081001a00dc282803e806f2b9401c87c1006a00dc56d8305140a0cf4571834b122e0e0402e86c705ae080c0218305095a2b72021c043110e2bd456f40438f5a1f0456d8ae5004e2b8442a880710020284071863115a20c84238846102bd00e656e8081147100de5728add060a107438c8081001a00d43e0838100ba1b1c2828c72806b0324059402b9cea161c5e240098012024a014cc8719ee31c415b8131084600ac6c2400980122b741a6802915c600cc56d801500122b741a6802915c600cc56d80570f0e0c3c62d82d6805b03741b2402992ce00260148879005a00dc04980c90012091c1d6833d0df2083404a846f006a2b6c56f89590f5e28143c688c0806b0dac47a82ee805300b401b8027012603240048a3f00822b543858315067a003c1d6809508de2b8456f8a7706ca00a403f8085006a145c10182a301fe2dec36e81f6805300dc004833d004e024c1d68add00820254237836106ca01c40168adb019228fc56a870b15be2b8435080430406050c16981f900a200a456e803700120cf40138093075a0254237836106ca01c4021814303f201440648ad50e160fb450a807b040600b456d8a3f0df22d046148adf05460a9414e809f085202a401c80830aa2107a01ccae10df6022c4b283da8053087407b80390ec624bc014896b140a289c51a8352808700dc004833d004e024c1d6802d15b6032451f8ad50df234cc0ff833d15be2b843508a770116026c51b84c2805b00dc02080930192002456a870b062a0cf400783ad012a11bc14f87130086018c04281f9159201040498009006e032456a870b067a0eb43898d3306b60ccc37c8318801300dc74e80271cea36145708e2315ba01046a28adf1ab22b8c72f88790b0e036c0048e0f0aea28fc0238eeb0116191c64383fb017e032c1f386550fca021c5388bef0cf21f0c54282bd012e2b8c43c8adf008e009c0498009005a25640648ae115ba2584032896115c600240138ae10126036c51f808b019201841a480670fc21ad410181f70dd621144148a051a15019e1db806680c3009c5708a3f01b61bec571887915be024c064806080cb2b6c65d80b100822b6c016887915be1164224845105ae0c8c37287ad12020194112814f11aa1c5419740b18df20f3c1ca8a570f5a25d426c8c3f18be35d204bc09715b633e440284d51a1a19c4625819310162f3473e893b1db604fa04bc2ef11da23c45708adf0eca1bec04b8089110e1f7c24d409795c2283c508875915e21dc41ed408985de1f0456f86a114ee2154058885d0c7a05b415740879a1a05ba030c961140a1eb452b86f9072a01d411f8354808f2b8c0138093001200b401b8a3f01b62b7c4ac887901922b8456e8a570f5a011c56e84590692033c65c806115b61e343664047874e021c56d8047079e019a043c115019212ac3ea829f0836033c3f0870b140e105c04480c31286025c64240478f5a295c53b8adb140a32f444381f70f1a139c3cb863102c60c82004c0db15c6009c049803701922b7401f80b3001a141416c80d70126011c43c8ae115be29dc0458a3f07fa0bbc04389750df623c4476824905661b440048cb107b5036e571802715c221ec56f40d7819200fc47182d8819f0f8425583e90d6900de4a9888b004e024c56e80db15be2b843508a77011628fc01b87c1114e0bd415d89a90a1607dc31f801515b61bec38686250ee21f7449589b1141e06d205cc96112a615ba007c00f00220c5c189406795c621e465e8a0500ce2efc4438190801b024c0068013019e0b62040cae510c601cc00a8adb12a61f042e780d70102) (ReplayFast.packedGroup 6 0x2b7c003864301ba033c37d401d95ba1f045558015005e014408f86590cb6018c0118c64802b000456e8aab023a2b8c1d4830515b6107400a8a1f16420b2400e83e5107d007600f801d15ba2aac08e8d4501fe134c6388d0d02e216240558adb100a33e415b87730556005409185f11cc2321c0008305038a014404b89dd023e027c2aa8d7f0b6600ac57183a91642107450f82c9028e0a6c73a8201005a02dc03487c31b122f0c214402f80022b74555811d15c60ea418287c100a2047c3b180a701ea3a7459080d901ca2b7c003805f0c8600dc3e8802f00020c1456e8aab023a2b8c1d480f51642036408f87c10ec62b7c00386430fa2014402f803701ca011c05c8117067e10bc1fa852f00f2097466681ef07f213cc5848025035e10dc34286f7099100be017841d038a05346c98989131e13a433b80c1020e2132017c11f15ba2aac02880e5008e02e4061802f1cea1d8c67b8071003a351407f84d318e234340b8858901560adc3b982ab0be2007c56e8aab023a398464381ed03d6133c32782f90fca01ea038c125023e2b743e087d115560144072804701721324265807103aa2e2a092c4ef121901ee2d9807a81eb2b7455580f515bd029e0538ade82472b7c053c3c915ba2aac08e8ae300020c1407a80a6814324b4050401f803e2b7a090cedb0235047e00682e081b7003406d411d801a097a08dc00d039903e600680f880470034011404f801a013a02dc00d00b503de00680f6811b003404640f3801a03ca08cc00d04e10456006824481db0034076403b801a00ea02cc00d00b103a600680e88227003412f40e7801a039a071c00d01c5037600680dc8223003428140cf801a033a086c00d12ea2b92061c00d018503f600683668163003405840fb801a1bd2054c00d0151027e006809e81eb003454f409b801a026a02fc00d00bd03be006890681cb003424440e1801a28745724097801a025a045c00d0115021e006808681bf00345444083801a020a06cc00d0d3d01c6006807081af003441140d3801a341a033c00d00cd0336006851880cb00340324063801a018a04ec00d013901860068060818b003406c405d801a017202bc00d00ad02fe00683348177003453640b9801a0332028c00d00a1011e00680468087003402140b5801a2a32056c00d0b7100e60068038806f003401b401f800202b400f8ae30752257c2a987c105c60c1459040ad801a036432340ab803a35146ac87750f962b72053caad000e120a049ce750125028608c802a812715d40c240858fca04943c28b5d15522c12040ce231c1e15d4405807480db2b6c35c806c80ff17ec3718215005101f6686816f15b633e456e8d0d100a0822006c00d15b901be73a806e80f71f0c034cedb150a0a647758edb09aa01a203ac92d030901be08e81390b0e21aa016c0151d3900ae7308e750249009e2d785ec80432b6c14f8147134d007e049825f10662b72009c29f03760672006c0930102004c56d8cbb001a0cf40168020801b024c0098adb197600ac00f8ae3001a043416b8669040607dc43d8ade801b0104049808100262b6c5718cf900de321c0848d451ab21dd474e8575001a383c0138d85129a032c26983e70f0e388c32a8e5f0b122fbc33c8e75024a3b6c31b8587100a3434625818d01e901be56c8ade80d718dc03740698ce201a2009c0930102007c502801300d6078c0f28adf0d3a01d457183ad067a2c82035c013001a024c040806b0e522b8a03ac7c1001a00ac04987ad113e07dc57a80c912c202e403e83470efe3332035c09302fa024c19e846f001e0212009c00d0056007c18b806b00ea004c3948ae280eb1ad40ff81f70d3a2b7a035c70b062e0c543f08a050f82024c3d0866912ee1aa43c6810d19562b8c1d6809508de004c03586f906ca021406984c11a5632ba037c671014101a60cf8028801b024c0408093007e0032015c093014e032464381fd01023a7402087df09aa3b6c015833d15c61eb40fe82d7022618e43ef809314c603f4034822502b62b7c61c8d2d18f901a63728a4315b500ae3c38a39004200b472f802b00ea2c841cd85751c4635141fd80cb09a6009c6c28e0f07ce195476d89611cea1f042c387e51a1a18dc0b7858917de19e407a87c3150a151c56f8d590052343c3ba816b160a2cdc2e3806e805715d471180411a8a321c1fd80cb09a6009c6c28e0f07ce195404980811d3a2b6c67c8805021216245f78679163601a40c9880b02322f3431b81f5150a151c014816b005617ea006ca391832044c0064069990e01a2037c1751dd500b604980c9002601fc3c886911a661c2c4b08be7158900860498a3901922b8c01083ad012a11bc03f87910d2201bc0168365079a035c125807b090a121c17640a783fa02ac0498081014e2b7a055c10d0c8e2b7a053c09315b22b8c064869100262b540888d330e1608d2050c1a70051004e009833d08de078c0424099814e02b404c4029805203bc0a0407d9262296a01ec0c5007901b603e8ada80d7318c170405b810e037c572405388de03ec5724031852229aa006c00d0125008e23a805a804302ac049401f90c6024a00dc0bf15bd002619d8ae3068e2b7412f8aaa800f001c1a380e115c20cec12f8ae2800f2b74035833d0142038406480ff09aa00740008c7100d639d419e80070722))) (q (q (ReplayFast.packedGroup 6 0x16c04a8d0d15b60a7c74e8c87012201f46258e7516e2202c04081f3150a0af426a8118801b0004570800d002e15cc2d08c871b6a008200bc00102022b7c57080bf01ee361400180131ab23514118877519f225340658a7117de003400c811500c2015c013800115be2b846c28003002635640808d4504621dd467c894d019629c45f7800d003202fc5158adb1c46383c58d8575021e343414f801f1d3a250c4a585bb15c601942f280951cea01bc64387790122005c03e8c4b00ee2dc4405808103e62a1400e40279b6a0084643877700ca019c1198c09004d0086000800d0aea36140018cf9129a04046a280cb046229c45f78e231c1e2c6c03e880b125a043c0508d0d18962b7c56d8ae1002635643ba8019003e02fc07b8115053e3a7405d8ae31cc20eb404a85e7012239d40498e7d177a2f2c5428373003b0af408c401999f225340808d45019608c423c8adb15ba000405880f700320eb457180b500ba039200cc001003e32ec0588101053e3a7405f80f7000e2c8406c80091cea02b401d8471010e31d45718e61012207bc019801d10be101c3e08158801b00045708adf00062b6c56e8013003e0ec40248021083a065c01180390c96264c50981a50d8e001c00c8c4115c600340448ae4800f25840858007073d008e57080bf003e03dc08a80198002036463f401395ba00045708adf00260eb401a8ae2802700045708adf00062b6c7118d5919f2253400d8d85003e0c1470783e70aea195418b87e1020235140658e9d017e008c5718e610052004c01780d90592080c73a80cf125e00645708adf0fc202fc07b877712be00b40b081530fa613f41954019990e0424538877517de19e4042803309d636d442f85b70b623b6c382863703ee13e403e80190fb2146c2f3811b1dd6284c0ab8784805f00bc56f8ae101ee03a2017c00115c2000c56d802f1db6105c0148013003e04040118ae3040239847118d5919f2253400d8d85060a383c1f385750caa3514065829f1d3a321c06483a70d220f340848e75168629c43ba8bef160a2c6c04285e7010218dc73e8a8500fe24ec5e187850382023c09682da806b014401d40338cf2388c2ba865517961ac458285e7024100be000802915c2007c0018adb00462b8c100809501d6174c1cd83cd199e0dd4239806d06da0d92014c00100462b8c04a8e6100062b6c0a48edb00522b7c57080f701d100a60008e231ab2000c67c894d00363614570801f060a383c1f385750caa04046a280cb15b60a7c74e8c870122042473a8a710f0a2fbc33c811b00fa179a011cae115be02fc06f401580022b8405f80f70192008c07380148047000457080bf003e03dc011811515c603646984015802a2b8a011cae1017e03dc08680cc80332b8400f8e9d0bce05945428b370dc600a45de816a802b022c06b400380062b8c5708adf017e03dc02e80d68007000457083ad15be02fc07b800301fa045406c80610df600545028051009e02a43d784ef07ee16ec2d08256802f000405f80f7022a036402d8051009d00560008adf00062b8405f80f7022a036405d8095075a0054174805306c10056000800315be2b8405f80f7022a036400f80c901fa018437d83ad0736010404a801505a6040c08280f1177601340218cf4802b000457083ad15be000c04a80c9017e03dc08a80fd00c21bec06882570d3a24ba001cae100061a7456f4003805e321c1fd81011a8a032c6c28d5915be34340b78a710eea2fbc01a800115c2007c06480e7020235146c283fb019634340b7810f15ba02547118037007239d41d68e9d1db6044c7308003007e383c33c85750066005c023880b00bd000e0008ae10192044c730805109aa039c0808d451b0a0fec065816f021e1f0404a8e231cea0eb400c80150146000c2e180231c1e0b9418280b30089017e5e6811a8067000405180a5003e2b7401f842f0192039c3e08037075a2814172805f0fc205d442882df129e1be40198a0f01b20f940ad8111081e260405c899703161d6436b405f80021f041d6810b008900fe000842f060a00fc3848c40808b0bcc07980dd110d008e7758edb1cea2b8400f8e9d1b0a2c6c0428c47004601a440587c302d22c1201acd85005e321c1fd81011a8a032c686816f14e22fbc6ac877515be0004570801f0192044c7308edb01ce04046a28d8507f6032c686816f021e2b7404a8e23006e00e473a83ad1d3a15d40678a05008a00d400b85b3008e046c5e6880b1c1e0c1401f852f1881011e02887c101ee3a2474585ab11f6240c4ee863d041e33944ea403580022b7421780c90f8213e406080bd00c607dc08880dd006a20dc019878d07ca056c4cb840f1302062c190404580022b840898e6100a21f0473a8019002a13e403181f70222037401a8845106e1e344c680e0802b04046a28d8507f6032c0b7810f15c2007c74e80170b56005403d403380020eb437c8c510c85005e000816f1b0a2c140e38bcb189633dc14f8090802300040088017062a21ca017c00115c200bc019801f061e0eb4596403395c22b7c07b80e8805f2b8c56c8ade805b2b7c3bb80bf01ee257c0b0855302a6038a011ce7500de01d4035401f81f6173c04d809c803b00040228a16802b1f940c480331cc100060008add1556047457183a9060a1f0400a802f0cb2196c031801d1642) (ReplayFast.packedGroup 4 0xd32002c005003e2aac56e4005800e2b7c07b800d022a0004571800f000616340048acb12c2001456e400d8002078405f8aae800b0004001800505a62b8c04a83ad0062012c063800715be03dc55582bf031e21fc05f871f0e8a1ccc01287d301320032007c0130002003c0008013011a2b72009c00115c6000c0638011062e063c56e400f80e6036a002c0050006001c05780010006031c00782bf15b9003e0008003000e0a4456f80ef050500160008003018e0a44002828f15b90016000800500062b8c04a80c7000e0a4456f80f703c2076c0ee800f003e1c7c3a2873304ee00441d686b50fda190c28787d3007a2b6c277800c801f00041a68adc801b2b6c0fe8adf01ee033c50284970b962b740fd862b00aa0bdc0fb81b3044a020a003c00701f22b8a003c0010006035406c80c5001e004456e8001031e000e56f801515c22b7c00687df003200045708adf002e004c0018adb15ba00343ef87db003e0eb400380c9041a32ec43980d9040607dc3e080dc80330164571401780262b7c011800d0fbe2b7c57080bf01ee04540bb80170eee03b45f540178002388c6ac800319f2253400d8d851c1e0f9c2ba865515be2b8405f80f7022a02ec73081011a8a032c0068057046229c45f7867900562c6c06c801f15c60eb43ef80d3009e)) (q (ReplayFast.packedGroup 1 0x14001800700160a440068ae3012a2b7415f8aab00aa0444238804c801b2b7c00680de8013007c56e80010006031c15f8280800b00040028add0226) (ReplayFast.packedGroup 0 0x100060024063800515ba2aac0c7801102262b8a002c00115be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00080a000000040002000000004000810084000000060040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00080a000000040002000000004000810084000000060040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00080a000000040002000000004000810084000000060040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 54, 86, 91, 100, 107, 122, 157, 174, 205, 207, 215, 229, 231, 234] 0x4a00080a000000040002000000004000810084000000060040080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
