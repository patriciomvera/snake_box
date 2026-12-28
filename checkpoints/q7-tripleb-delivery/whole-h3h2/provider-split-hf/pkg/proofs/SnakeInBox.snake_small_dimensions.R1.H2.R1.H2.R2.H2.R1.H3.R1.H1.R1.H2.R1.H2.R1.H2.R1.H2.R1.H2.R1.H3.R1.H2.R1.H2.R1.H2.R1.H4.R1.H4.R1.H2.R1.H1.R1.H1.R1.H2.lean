import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba354668c5)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe45c1380)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a473869)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xde13c1780f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf83ee)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2b44888d) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba56d236)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf25dd256)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd95ab248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e29c4782f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1338b6)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x102145) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeadce252)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3345686d)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd1d9c336)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfadee25c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b736c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2d44e895)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c738c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xce595242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b45282d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x102dfe3fa)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbf57723a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5602c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13a2544681d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023f44087d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10e615428)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x101147) (leaf 0xb6565234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f4768dd)) (.fork (leaf 0x15629451883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xee5d53a8)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd5da4246)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc6d8623e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x18620c21803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f82e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10615d) (leaf 0xe25bd24e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ea3945a8a5)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de39c678c7)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe65c5250)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b45582d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf45e1258)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdb5af24a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239452865)) (.fork (leaf 0x15623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb4561234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x110a1f)) (.fork (leaf 0x1822844e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xecdd2254)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x123896)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c4578ab) (leaf 0x154878))) (.fork (.fork (leaf 0x10116f) (leaf 0x107607262)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a452889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfbdf03de)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2844f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe05b9370)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x14227c4e89b)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11361f26a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1298a2)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x122894)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc157b2f4)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5d03a)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf8dea25a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63cc71873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdd5b3364)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x110619268)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8569236)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf05d9256)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x124898)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba16c2684b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x185703604))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10a60d264)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc8589310)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfedf63ea)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe35bf37c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17e2ec578ab)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x115623444)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1288a0)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1121ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2744680d) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbc5712e0)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12581a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10ce12266)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb355f2bc)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844e899) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a824)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x106605262)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a452889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xfb5ef3dc)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdfdb836e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3545a895)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13583a)) (leaf 0x3b03e0700d91ac3504c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728e3)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe7dc838e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2744a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xcf597242)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2b45288d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff3fc)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5a034)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf7de825a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb2362)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bb))) (.fork (.fork (leaf 0x102175) (leaf 0x1348b8)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12b826)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x114a27)) (.fork (leaf 0x13e2744d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd65a5348)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2c45782f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x109e0c264)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c72869)) (.fork (leaf 0x12e25449883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc758730c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfe5f525e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe37a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1622bc568ab)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x114e22442)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x12622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1a233c668cb)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe6dc6250)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d239454869)) (.fork (leaf 0x16a2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1025fd3f8)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11d80a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7)) (.fork (leaf 0x1ca2d452825) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xf55e3258)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422744a81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c440871)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca31452865)) (.fork (leaf 0x19623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023f47d8ed)) (.fork (leaf 0x14227448821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22644a889) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd4da2246)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1328b4)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12620c09803)) (.fork (leaf 0x1d22c454889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf225c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689510))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe0dba372)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2043e)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639471863)) (.fork (leaf 0x19224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe9dcc252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd159b244)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11e88c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x79072)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12e82c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdedb624c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be33c4f88f)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x110e1a268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15a2744888d) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb956b236)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023fc7c881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xda19422825) (leaf 0xf15db256)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d893) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd85a9248)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ae0e264)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a626c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x120890)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f73ec)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe3dc037e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x104a07) (leaf 0x1368bc)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43683d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668c5)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x128820)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcad8e240)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x10f1ab) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1005f93f0)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbbd702de)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12c828)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xd9dac248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10c611266)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c71863)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x103145) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e899) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd259d338)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde19c17827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfb5ef25c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4d897) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdfdb824c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3544e895)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x111e1c436)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xced96242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff260)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf75e725a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdcdb224a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b9))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x134838)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x104147) (leaf 0xb6d66234)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc588af) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10960b414)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c728a9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc758723e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12222408809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12f8ae)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe2dbe24e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c578a7)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x114e2226a)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe65c5388)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b4558a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1025fd260)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbdd742e6)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x85)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb024a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1141fb)) (.fork (leaf 0x1c22844e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c678af)) (.fork (leaf 0x1722644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd45a1246)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc5582f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x108a0f) (leaf 0x132834)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfc5f13e0)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe0dba24c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2ec4f89b)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x113e2026a)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x112a23)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe95cb252)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd0d9a244)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11e80c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x6a054)) (.fork (leaf 0x1111a7) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf95eb25a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12681c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x10313d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc56831) (leaf 0x63e))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x110619430)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb8d6a236)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc7e881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf0dda256)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd7da8248)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10a60d418)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a473869)) (.fork (leaf 0x1a625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x120810)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xff5f725e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe3dc024e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x17a2ec5a8b3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x102a03) (leaf 0x13683c)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be35c678c7)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe5dc4250)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1131ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1308b0)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf3de0258)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12589a)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11a804)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1422744c821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x123816)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x106e06262)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a452889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfbdf025c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f897) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe05b924c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be35c4f897)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1358ba)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x129822)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140850))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x122814)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b324a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x2bd))) (.fork (.fork (leaf 0x105175) (leaf 0x10fe18268)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb7d68236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c62ac51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12b8a6)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124818)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x109e0c416)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13625449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfedf625e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf24e)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x17a2ec568ab)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x11562326a)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b235c6a8d3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3945a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c7250)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcdd94242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xba16c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10216d) (leaf 0x102dfe260)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c71867)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d88a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b124a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19626c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14e29451883) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1722844c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x108e0a264)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x14620c11803)) (.fork (leaf 0x1d22e454889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfcdf23e2)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x10215d) (leaf 0x12781e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394568a5)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11462126a)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822844f891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xea5cd252)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd1d9c244)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce31c53867)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12e8ac)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdf5b724c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de33c5788f)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a432)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2744888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb9d6c236)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf1ddc256)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd8daa248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc9d8c240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xffdf825e)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xe45c124e)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x116e2626c)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c0d58bd488b31d3c506874c88ab1b0447d88308387070c4ac44198832256a229c41f073906fe0df8958863f0c7c1ce444f84e21074365875480f301e424b895a8897254c087839b029d10be13b86030a7e14e2216c2ad055209b2215c2ab07be0a72214c8ad02a305444a9442792aa1d6c3ae86190c4223e447a89690c4e1096312841c88471d445048754884323fc4808284883f207c410826a883b1d7c3ac8270883711043af8728882f1f3c20b4419841a1e7420bc7d304e110564ab83e9010e0672209c6bf10e220ca208c76f0ee609aa106c95b0f3208343ce43cd879a1862207c24506c110366e58dda86ab0d54619440986aa30c2203c355185d100e1aa8c2c88030d5461542bf857e2d3a1ffc2bf16990ff615f8b4a87f30afc5a443f7857e2d1a171c2e316810fd61718b3e87e70b8c59e43e585c62cea1ecc2e316710bbe1778b2287af0bbc59043d585de2c7a1e9c2ef16390efe1778b1a877b002c58943bb86862b021dcc343157d0ebe1a18abc875b0d0c55d43ab85e22a7a185c30b151d0ea61858a8c861b0c345404345861a29fa176ca71068a0bb453143a7868a297a117c94d045d087e4a4821e81fb252407e40fb929203ea02dc94d00b50e7648b86d710c10e4617e82c486c30b64163435f8a3e14844b4435d8d7a21c441a435b8d7a21c43774357988a1b646234355984e0004614414f829e254a187c07500e10c2654b8a9905ff12544aa408b8116255a177cb1704ee2c62171cb35166e04464a9811112ad0b26592899f164d0afe5a1827d168904065828b0313322b6a069c0d315dd002e0058aff15de0adc005831306862bfc0808ab115822b4c005834305e22bfc0808b0115ce2ba456d8acf157e0d5455742b7958a265c563410195de2a9c4c48aa880170d5c080834315860c4c55a830f154a0c2c54a82c9057e0b8c17782ff056e002c6ec8dd71449002e0058a32856f0adc52042ff85fe292a177c2ef14b10b8e1718a68857f0afc53c42c986122a1a080c34306260bc4185830d15ae2b645638ac115622acc5548aa1151e2a041ad82ed059229845318a5d14a20404527435b94e213dc536435786860c4c1788aeb15da2b6c1a98ad315822acc1aaca9f152e261454c435395b62b144c88ac6868b0d145268273149d0d161648a5086872adc13d8ab886270bc41878aa285e30c4c1a182f105da0b245398a7514da29845318a5d14a203bc5274343861a2a0a189c30b15210c3e187830d06122a12187c30b15250c3653d800314f90c2e544827515150c2615f82f114ed0afe17182bf14cd0b8e17782e314ad0bbe17f82ef14910bfe17f83091bae37545114309801628c217fc2b7147d0bc615f82ed14c90afe17182bf14a90b8e17782e3148d0bbe17782f11baa374c51042f1801628ba177c2b714790bb615f82c914a50afe17182bf14890b8e17182ed1ba6374450f42ed801628b2171c2b714750b2615f8a4305920b8c6e78dcd14350b8e0058a2885930adc51b42bf857e0b246e88dcf14390b260058a2a857f28e415bc94d1469002e4a48a26801300244e9800a856300244e8800a850700244e7800a850300244e6800a84ff00244e2800a800f00244d8800a800b00144bc800684fb00144bb800684f700144ba8006800700144b98006800300044b8800284ef00044b7800284eb00044b6800284e700044b5800284e3253c4a5896484db25344a4896284d7252c4a7896084d325244a6895e84cf002c4a3800884b7002c4a28008847724c40054239923e002a11bc8b9001508d645b800a84671bb400342238dd6001a10ec6e9000d083e3738006841b1b94003420b8dc6001a103c6e1000d081636f800684071aac00142018d52000a0ffc6a7000507f6352800283f71a7400541f78ade001a0f8c56d000d07962b5800683c315a400341db8ace001a0ebc565000d074e2b1800683531584003419b8abe001a0ccc55d000d065e2998002832714c4001418f8a5e000a0c6c4b3000d05ee258800682f312bc0034177895a001a0bac4ab000d05ce254800682e3129c0034159894a001a0a6c4a3000d05262508006828b11e4001413f88e2001a098c46f000d04be2368006825b11ac003411f88d2001a08ec467000d046e23280068233118c003411788c2001a08ac45f000d044e2168002820710ac0014101884e000a077c425000503ae0038423000903a600384210009039e003841f00090396003841d0009038e003841b0009036600384190009035e0018417000103360018415000102f60018413000102ae001841100010286001840d0001026e201800881331004004409787ea002204ac3af0011024e11d8004812308e4002408f846e0012046c235000901ee107800080df0834000406d840a0022035c201001101a608f800480cf0474002406582360012031c11900090186075800080bf03a4000404f81ce0002026c0e50001012e0718000807b02640024039812e001201bc095000900d60488004806701bc000402f80d60002016c069000100ae033800080530194000402780c60012012c0610009008e02f8004804300bc000401f805a000200ec02b0001006e0028023000d00660028021000d005e002801f000d0056002801b000d004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc239466b84fe203a334c27701d90a1e143895a85130a244ad428d851a256a145c28b12b515c613e85708cc309d4038403184e600c20a9c15312a504ee09d8950826b04d44a84137826e254209cc13912a114e613b8538834306844ab41a38346255a0cfc19f12ad08260038208834b06944ab45998b3225422d0c5a112a1166e2cd89508b2b0ac449944498cd22562205c61912a907160e2895887ab09d423f43af8cd62562186c66112b10ade004840a808f011c2248950814b0f540528b0d1606146458240a58d220ebc57782b7075e2bbc34880a5061a2b8456483ad0a5a0c241d483450c7e0e9c52d897d14b90ade56d8adf056e0c32052cac5014a2b1a128c9590cf61652099c13312a1092e125825104d11a8e05980b104d11a7e33a849309b51a764a98109029d133e22184ce8d37254c082815b02ad1a6618e82688d2f0024205463f8c7e29ba1d7c3af15ed18ae3158d9e8d2b18ac6ce4691875e2be2184c309153514b62968aaa8d1b255c04481f303391a1e4ad86c10fe61e62173c95b05ce1b043d04665870222b418883728cbf339c3ea8ce88cb700141364657981a07b4605465197c22f045e44649992e1d8464c46478fb225a2322c2c5131e0b3a307c95b085a138e4ad82d90519131e20e860f04e105560aa8952886323e447a8968877b0b2c4dc82c487730dcc4dd836a87571f443e6896886a70fbc0ce42f585a60bd4167434387460dd20f6c69512b207b44ab418b92b2072c2b441898316062413443138a862552178c11d02621c8a177c27308610b8e4aa862113e21872164c95511fa0afe2a1861881a70aac153896680170b2432282bf05c60c2c59982ef07720eac00582f106260d0c5898b03162a2b141a980d3158e2c142638a9881a72a7c55980d3158e2c142718aa881a72b045578abf15aa2b9c0698afa87570eac56783bd02022b8a1dcc3bd02020ee45738afd00162c52322cb5116b50b265b78b6d0c8a2d741648b5e8c8b0c2c59783f507fe0f5e5a88b5886170f5c32283af15fa0c2c1dc8ae88c8b2c441d78af715de2c3c582899b16050ebe1858ae515c60d4c186c2ed15950c2e17683ab15a10bb61d786450c8e0c2c186863f05d9191e1848a9c8c8b14b4556463f94d61174536463d9832001c60d463b98a6001462a463998c21bd463146339a2e201c68c462f9ae2226c6b7462b9b3617046cc46279b760ac46de43bb9b8600246e243b987562b541dd852d06262ac21d5c3b90c4e0c241d546278a5a2aba0cec19d12ad18964aa88fd0c2f152c30c4107820e056c0aa452d954e022c554452796062c14296852704e118566488ca5194e325c64c8c8b1382320a309c22904960842307c6bb0e5918363f787e912d1182e3ab8751040e182622882708bcb1d8c2f245f5891a188a2f4c61f12a9179e2a5861e8bcb1d9c13845e38eee122423f44e789ce136a2f0c111011606722efc5bf0bbb12d425b826a8bb7123c13a8777093212a22ecc95511fe186a2ebc95b0ba228443cf45d5906a281441b45d38b9a189c23145d18f2e256a2e7c61712a91736315862f0839172e040826c8b932f4c5ea863312a9171e6738ce90a661f844ad45c591ca284447641a7834e255a2e1c29b011e0a7a2e0c90f12a916fe284814d0b7b144c13845bb91f6204447745b9865e0cb413445b786f60e144b345b58ed61db4138414d8a12053428241c18382071c4d7866c8b671e644ad45b187960c641e045af8a5214ac4b4452390e621bc436887104e2148c29289688b5b355443a8d568b571f743f182708b530dcc4df836c8b4f20741b641b397a606cc5ea45a38912135a2cfc5f50be225a22cec5f30bf225a2031c06304d916564ac85790c0e198a2c9cda107e2368a2c8c41d04e21ac4395458d8cf6198a1d2c95308520e942c3c9a102a5160e36684ad0aff21dc43e89688afb2e2c5d045778a2a15d628b84d08ae70c941cc836a8adf1e844ad456d864a15ae1cd836a83fb07f410187248ad307044ac45678a2a17ac350456592a6055c4d181508ac721945048868895712ac4a8446b832e11aa2b0c5790abf150429c455d86d6271c1b744f789ca13dc26f4557922e107c4324555829205cc28545539b060a046c2454f924a24e229bc9ab038114d64ac81e708dd14ce67382af19d114c66aa8d5711062214138452f84e21aec3d0452191d227fc477451f9972333a27dcd2304fe349227ccda509f107fe36981ff10cd12be253847b10cd125e24a8497095e12b4253827088fb11f46d744f988fa36b2251c4a312b513b6437886d12d1134648a891112d1133e33d84b909b113364a983510696054a264c7410e6e1c9a259c925122a1a4c49c44b1895a218443f891512d1075e4a8859d03ae166a253c4a712a112be366820f095b218c50c8866895707940ed859888f711ec4a844a9896a11fa253c1f103c21662252c7f9058d128e14489b305151286138841d0de21ac4394449b92a60e8c0a844978e6a1cec39344958e4a2834391447d9b520a0c6d5447b8332066c2cc44798c12181c13544698ef611a223bc66513fe19aa23ac75d11261c9a238c67b0972135a237c959030206fa236c18d0f9511ae0c7859a88d31de4135415782ae254a233c68512a911960bc81db04e1118e3ad875d12d1118626b89e909a9117e3fc82c688b7) (ReplayFast.packedGroup 6 0x227441b49198e221c2441c4913815202b4134490f915a0dba485c8ad07461d32097c83710aa04740978598834306844d081a29203061c0c287c691c320740aa48d5830205aa45dc8ad06dd208e1e588228d67254409a899d027508664ad821905520a32273c48909ce1aca186c30d13ee199a45cc43905dd22de04580890a0922d6347869309d922ce0a6850902622152458c56d12a522be2bd857904d522ae21d82ee914f042c334415982b205e428548a5921a1b04419455f8af2157a450c48f0a22136a444c271083a1b343ab4887907220dc35e88858a9209c2107c837041e20c2441c813102a09aa43ec6b70d5121e64ad84910c3a0634348487786fe0db20b5c0af0fa105960b2816b085921d60be80ec90ab21c4439827088ff126423f485383da079c33341a592ae06944c581a68b0f254c2c3815090471704473469986361a6240ec1e303ea259a40cc08b093e0a72407c2130421203601d80ad0061202e0c3818504d1202610a821090071a3c33786668ff7056c0af842c8fcf042433447e582b6057c13647df816a0bf416847d787960f023eac71b0e3e20c23e8c1e70396071a3e7c957020a06b40d047cd92a2010c0af81368f9313041ea42eb85d61fcc4ad47c784a6095413447c19032206c13547bd90321b4636886a88f6733cc67a85330def336c65e8cc6880734cc68784028dcf33ac67e46e599863372371ccc319ad1b8664e8cb08dbf31cc643463d98e6323231cc63d0c711b765ec8bea8db72f645f846838ace2f1232bcbb1178918ee5d88bca8ac315845d043bf877e2df2317cb6316f910061df8b7687cb2d8c5bb43a986ae195c64f435786ae18ec644435786ae0ea41f2840118790d5e1ab8c74875318ac1d486e7180518ae31386e517d9189e31386e317b5189e2b386e1178d159e2b386df1765159e2b086dd174515861fb86db17190fde1df83f716f10c3e13a830e877f0f641df8b64814f1a0c003856680e309d4053807502fe01c2254c77b090e09d4302849f0951156e13b881b0c0e15821fdc91b0ab50e3e1fd838e84430fec11041d987f6076207fc3fb01fd0bb617686f6868b0bb457983450c5e2c2a1ecc2ed07b2189c57a45538aa618aa374c6e90c551bb62a986ec8f5b1ba437647ab9aa635823d3cd511ac11e966a98d5e8f4335446af479f9a72351a3cecd391a891e6e68384088f33339467c479799c633e23c8cce519ed1e3e6718cf68edb32e4668476b9976333a3b3cc9319511d8e64a8ca88ec33254655474187fa31fa1aacbf706a91cfe5fc83548e6f2f445f1473397522ef2005c00b17311c5e0058b968def2bcc1ec42ed8dee0bb456646f795922b821ddcdb307750ffe6d883ba87eb36cc6db43d79b6236da052c0a517010e9e0528b7e801702940058b8286170e9c5b340a58dee0f5c1ff83f5014a0c2c59846f7874e2daa377c3a716d10eee6da83ba88fb369c23e462b9b2e18aa376cd950c551a566c986948dd7364434a45539ada154a374cd6b0aa518fe6b4863e8c67359c31f452d9aca14b2204cd150811101e689840689f7344427d86331a3913ee27d8d288caf321431dc35718e10ff662183fc87f331041fc43f3987e0fca31ccc3b07c90d5e20086390c7630e41ab8c488c7718ec62b46398c7231921aacc0906a90f4e60383d2875b30141d6463d98020ea2200c6e7080218f45ff8657181d18f631e8c1c8dcf2fa4372cbd70dc72f0c370cbaf0dbf2e7c36ecb890db72dd41fbc3bf16c10f665848344877f18bc36d83f707b22ca458383be8db72d445a9462f95e2189e5648adc86132974184440d94b60c221ddc40d0776189c6e043bb87763722206c40d0c5e189c6df462f8776371a2a9c5531b0218bc6bb45538aa6362a31fc63f1afe18bc6ba463f8aa63622296c52d1afa18bc6b9452d8aa6361a204c4090c663482204c4fb1a59101e20386331a3d101e27d8d2a8807100c3198d1a880713ec69343fd87fa100c1ab8c50880718ec62f43fd8c7231b21fcc3f907fa0d5c62743fd8c7631721fcc63918d50fce1f983f906ae31321fcc63b18b50fce31c8c6887cb0f941f9835718950fce31d8c5887cb18e4633435586aa0f9432b8c1687cb18f461243d388120f4c32b8c1487a718f461143ad880e0eb432b8c12875b18f461043a988060ea432b8c10875318f460f43a7874e0ff40528b2d07e50e9e5a88b56868b0d141fc83e507a62caa1a2cb5116a90c261d6852d06120ea41a283a70c7d15362a689548c8f35e44568d7a81db09dc08480ec8b8f339c67485c70c8d0b9e16e82e6890b0b744ad88fb05cd11fe13a848508fd1b5640382ca8c270004309431784ee0c5c07980ec8bc709d42f144b584ea12d42f1455f84ee157a2d7c275010e01c2291c86d10de16bc291427f84fe1f5c40746c784ea01d4038454f84ee042c07640098012153a2d1c4bd0b451b0e40382c48d6709d4254431f86220c7a259c00909650d6e002835a8d5f0a7c4db82a08d5b0a8c4c3829c8c4313644f184de8c3f255431089e50c3d11ae235895088ef11dc4ac461d8c3a255230dc61b12a91aae31089548d43001c3504285850a256a354c0010d5d0a0614088ba8d4f0a0c4904405800a1bba158c2b10809199e33389588cc7198c4ac46a58f36256a2acc111129e1562108c00104211a463ce895a88e7))) (q (q (ReplayFast.packedGroup 6 0x201c15140f792aa03cc07b89510ce6102a07ac0f301ea20ca012c139004a018a4c1c95b051a260c143458d92b222bc2c64a898156028454489589523022414f4a8f91f620444f74a8d8cea2552545c6750926135a544c673115e198a4f7c83313de20e2543c7e310aa2a1600182b504d92a0e47f840a950323f4478497f92a6054c4bf8154944f09ac3e08a2694ff012c076895694ef29dc4aa4a7d9022245c4784a75902229d253dc95501ea23f42054a798a9a04da33cc6730cf204d253bc5ff0c4929d648b846911e129ce3248ca08a5f1cb4297821d04e1060e0c1895694e31fe416745bd8a2216f2032c13300ca04d2407c22b101d024e049826c94df021c3634a318976136a517c4c30af6115c455427d84fa09c24b2c7ed0fee25a24aec6c5146e1aa2323c6471a9e1eac523895c881b191c5178a31194e32dc6508964861710345b9895312a22d7c4dc830b16f62e3a3cdc64712b91ba632386e88ddf28bc3cd4403946228bc201452d8c8e14b227dca2f09f518e620686ee8c4f267c31c43f3933e0fca184c40d0612189c5f843f9933e0fe23a0c99f0e810e9e20683a694db103418543bf861210341df40a5881a02921abc40d133e0c241ab4683881a0c2434143a9861210344cf83a919611006184840d080118ae20683090c5529ae184840d0c4e2faa2b0c40d061215821fbc40d06120fda1ecc40d06120f62080c40d061204022b3c40d0612159c5e5473380161cca3d6c6470f59154e32385528ddb191c376463f8c8e18fa319c6470c651e7e518879e8f3b28c43ce4407945e101a204ca2f1a121022534ca311a6912f65188d3687d712f425f826a872f1fdc2ca41f987d60e5c18281f9056d299e0868668804b04cc012813894cb256c10d82d905091ad64ad826b14b21ad42d94a638bfe25644ab81e7038929863288bab176918b6318862d04e1297e17c82c494bb09c442a86cd10cd296e4a881cb02652806456836a8d4b1b4c4d746918d4a28043484a598eea1ddc1354a578736042c0a749d191f62742123c95b085a128a120c241048e09a252ac2dd05950a4e4ad82dd09450a4614882930339146658285191605294e56284bb158d29464ad8cbf0a6626f2527c8551022158a526c81110aa20da525c9591493079c0e24a478b5a356a522c6bf04e1290e342859a911735544458d5694830c24206856116e528fe1c389cb86da272c1b74371870e0dc251ec95303ce28ee08781548be72e144dc85f312a128e623e86eb09f228b251bc6f10de609aa51ac24505c20b1a515c67312a91c5e47d86b91061002e2068717146a2dc45198a2b001528d61d3800a946726e45ae4a319a5e205c698440d964a153459343098612111c2064a2f9a1a1fe46854a2d9b720eea515c30b014928a60578970911b256c24887e30ba1222e446888b04e11ab611382a90d591b2635886c90d510b4616e82d0944f1adc418422d845a0be41514a25807600c2511c2ff09260a2a510c9550a92186c0fb8832943f144c21f8939143b278426c4a1b8a2a145c4b44a1785fe124c2514a0784e211442df4a0585f2201c20e8999111127ee4aa80e301ce152444381f70bd127e61cd837493ef1a1422184608d03145434084de93eb1a240e141db8816076c30e494192aa1a144a049f3807e00c24f6c80506be1ff42cfc59f08e501ce03e807293cb0f6c4f1c3c30781147628e851b12d1277e1c0836c93b709344ecc2f90c8925be20e896f04e1265e20e899692cb32d46668cdf12c9274e20e82710d7a1cb24e8c81111d1273e1f383c086ef0ddc4b349cd92b2079c0df49c991fe18724e2c27704d5270e6a58d5882df2e140b78b86937f2dcc1f243d187a20ac24deccc7068b336c67742ed92aa186c4f6861c82030bb4080834493772e142f78b8680ef256c03b82ad094526e65c28163170d26de67382bb19d101064a8826d0fca010435949b59a7a352a0bac95512b605d424885d893670f5c1ff45ab99ce16ac6744175831a05d434849b18ade05dc2d949af8d6a1aa24d6c17d02fe09a24d4c751140e1d4a4d2c4510ea1268e29f826a934306a40fb84ac933f30d43628c36933b1b0441d499b97a618b45ea453b8a7614e24ccc80708a2108a4b2c7990f661e6c681879d080e25924cbc271098e1aec4ec872a93271524439882e9323122c13549898a7209aa4c3c1e10bd1261666f8cf280e701cc330497d99e6340a4bcc24d125125de4ac81ef037d25d602b880c92e7047408a850688df07a423746cb883a09c4365875692e30b74163496f8d7a1ca24b6c54304d525ae2cd811f0b4125963d08d3712ba258e6a089619a9a356a4afc3030c8925763d6863308fa1bac1eb84f907fd253e2a585988b0b046c098850687f70fec2c2494d859626f4163494b976a2f224a4c5f70b31251e3938a010e51251624583d492870e6c1b549418a8a102a49fc48707a924f605782dd059524ee41881e110711c96360852f8e4a04b4396441992b6106420b84910a5d24e621f851309b924de288849d0a150d0e1c08342926b256c360890d0b6524ce22188990e4924c624f83d487270e4c1ba492f8fe2110c495492d8a261192495c4930d0a135a494c3a306d51a364ab83ef021e1a32493c131025a1362490c40b02ea17a248fc511091a136a48ec855110d246e1c389510a96) (ReplayFast.packedGroup 6 0x32b465a4b9b96aa2e9a5cccb5517492e5e6568cb685ab0b544b382f3059d2e563f8844709ad2e4e3f88934971b1b3444489dd0ea52e2e40084510d952e2640084570e992e0e21f84728ba71b5c43544258ba610942314b81897216f42704995858e26541674b7f81e619a25bec6a305892de617e82c496ef12e44008937140d0ea60d481f710cd0d5e5aa8cad14a60d5c37086e7075128e62c986ed14712dd64d6816a96df001c4b34b6d8a86267a5b5cb5514a610042be8a330ac11b6e36d83ac867f23f456a4307860e0ada19dc33b067e0a12373c6e71905164e2c9895696d32f3c3284b6792aa1d643af841d16cb12340b3c46516c505960b2816701a5208e1e585c1104628644754b6389b6275c26f4b6191da1654268498783ee261a5adc1b112ad268e21b89a288cb102c232861c96b303cc3f34b5792b61aec59c4b559736060c5ce4b53870e0db2530cbc1179a2982599c7f116652d4634c836c969f2a6c6a646dd90e220e2222c6dd0c4d0126222804912a101c60438070969b1b8c201498b90e227ba150c2a113160a8a5a5cbd3035a2f525a4c95903d202d40df4b4781f204da5a2c54d10650b3605182cc9687226c1b74b418632203a59fc31d0d452cf63fc82ce9613294c577851907ed0f6652983d88c032edc5e48b088307060c3008958960302245804b3b94d2323a59cc95b0fe2124c2e84b3781460b2a59ac269010e0a6a2fec5fb0bfa09aa1ecc51907b12cce21c872a96630e1c1b74a0b88f22c844ab42df90ce282c43442d585aa0b7a597c951007604ca13ec2b50fba09f2596c047008a1caa595c3ad17ba2fba57cca5115651ab621686ad053e01fc136403d850a00f4146431792b6124c595410d821a0c5a1d6caf90759189e57c862687a72be41e9473f95f21cfa1aacaf906a90d5e57c835687532be41d44b2b92b623fc2d948f391e6286a10bc95b04da10b410b828a84fb09f41364b298c5a0692593c29f053a201c36c8756964b02ec1634b239a9213ec6a687ab0f3616b46ad4ac992aa124c5644b2192b2079c0df4b1f816601540184b1d87920ac258dc20f03ee09c2019c02f006606721acc10f06b12c6622e814e806f0a8c01b829a962f110c4a84b1591fe1dc44744963849a1e361d1855c8ed731dc64886150ec232dc3b58ccb0f1e337c3778cf30f422afc4b1879a8f1705dc3c6878b0a5d2c4e47e8954962318b44aa4b0f91360dfc2ea4b0d870e0db24c6c959149626344e64b0b970a17dc5c3499b933625523b4cc970ed23262584cbdf1756195a50ac89b06fe20ba431c861142a218a583c5ad1ab12c164aa848b0c0a102a581c68908152c060f4819c95ff180c302826a8b6b325c2da8c9895fb254c0f3844a95f7022417e829a84ff149413f4af997fa1a245fd40a5814a2dcc5bd4af792aa23f420549898f82262257ac9550bfe23fc249854d0cea102a579c54b0d822bc64178aed942a20c21d8c5c1076223b2047c45704d50236046808f0515027604e830e95d720cc50188368c0318044aa44c18982130c135416182c205744b34ae9900e0b3a573c6f5058d2b264aa88ff0d0a180c5644ae185f22b82572c959015e072c29bc9590a6e070a570c23d15c111be237895895c712e4336465f99de33c432f8cd30dc50b7e16f896695c30b6416749338d6e24ca56fc0af1469291647d8855149a2a3c2a38a4482db0c9c1948aba82cf059c0b6842c93db241435347378e6e2f045e6499f91fa20c2470c95511fa248245ac4d902e6135a459c8b511651e7e4a982ab054e1fec47044bd89da25a44828832881311444f641c18382198a1f9c40909790eb61d683f2874f0e9c5c940a5814a2e5225ec4bd0f3d13ee25e8d4287fb13ec6758d0087f30fe44cf83fd19012b461fc8c7c94d30fe463d44fb89f629a2203cd05080d2aee05b8aba8d131a244aa4ab981c62ae2552c24b04d21a64552487990f2255253fc7f115a1013e0278a7e8d4b1bc435249f58cea27d24ccc6750d12070a48dc2f9133121de25c868f0a2a1422401c37f12351f2640189588f7b1de43de43158bfa122c3e4422b862a08ac404480f848a21da04fc055013d090e1218327101d184e18d82150c25229e19488a68d231a444ad4add82fe02dc2d7430d861a256224cc5fb0a7e15e429c44838bfa126424187c88be717cc5c3462f8c7218ba477c91711dd2b6605a82ca95af0c9c194826895ab17fc4734ad38d4e286a568c49315952b3e21f872a959b16e41084acb8d8224343d14ac98a7e102a563c771122e2742562c95509262b0e342862495830dfc1b64abf9a06101a55ec05700612aee05c8268957321542a48832956f150c29c41a792ae079c08481a68f3b21c436788648ddf1bbc3ce409f813e289210fc6c5043d2ad66778ab394d233fc27d41a18342255a4eac4db13aa1372516cd3b1a7a353c3d587ad08fa28b427c86eb148f291c31949c1920e16524beccdf12fa101a373cc9713823262201c6e708052ac654c8952948725442218a42955f02dc3e34963897a258a083c10712a52ab60d9845b12cd2aae2a38830955323f4526437786fa0dda553c3e90b612a96114880895472f4c3168bd4954325440e58134953f0214330409d813a027c1344a9d99e6356c6818d4d080e2a6e25e8d4095330e8c0a74a978cee2a5644a85949527)) (q (ReplayFast.packedGroup 6 0x2c321ffc9170ba50f5e1eb83fe97af29e42054b9f8dde1ecc5cf4bc383da2dda5d9c4890b652e9e21c826a97471fc421c8a8a8bf725542fd867517ad2e6e08083e49733323c5cbcca50d8d292616c89948107020c33047699492256214dcc1b05361da436f8aa308892e4663784f88c7b338467944f98c7a192460d409d9ab213e2009c2f905890046008801301391cfe37984b717450fe639f83f886ab0d541fc47418e7e1d0223ec3550e810fd623e83f487af11f41eb476d972e1db24e4cb9719991b1e5cb8cca874f0e9c5cd40a5814a2e6a1e9cbf507a50fc65c88b98878f0fc44ab43c3878e0f0a03cc9550cc21b1c03c89c912b52506106894085db0bb45d34a0b8306282a5d0cbc312b52e4e4098bb28edf2e844ad46b98ede1ae25b7c38711361b0424a4ab981ce2ae24aec0cd01ae2572531c18314c51736188838113f1075634481d486470c8c2e647eb9726256a13fc7eb04fd007e00e8807003e0b12517c6f3145d013e02f804e94af295c4a9405b88ba016a07ec54d01f903ee2a680fa96ab2d54528410d821a30a4533462796de189a61ac66f08c5303e6638ce119e61b946074c338fe22a2c21c85fc86bb30c4138885506ba063c16f4c3190e6154416f4c2f8a4619ac27649c18a4621542478b62857f0afc4aa47f58fea2702535ca6b0c4d21ee43d8d568ab3063c2a48558985b2f7436d4c2b97821802367c41710aa1b3c13843ad9056102a184c309075915fe2bf886a9813040c13549e78b7a279c2df462997a62f542e4862897531e3c66f86ef19e62e7e55f89619a9234ec2d68960973b105c53f457d8afa18ea5b7cbab14d52c9e57f8b1493e718cc2968b9e92f72a6c69e8d4d1a96356c6ac88798c6613e2367c6cf0d7e10121a2c345080d18265d48b6f0b8d0c5609c897b026d0c2e1858b988537328c5ce4279862a120c045841d174a2c9c36c827905361a4440387dd0c121d42302c955041a18140ed887886af254c5b989b906ad26ce12089f2926b021c49a86608d2b154c559847d1a7a30244d944f98aa614b423e869507ea13e41dd4c298a9a20da613c389078e0b940e882b0984b1aec3ac872a9847286c5b1413b8d6604ec2a68830843b1b34103886a84171b345d2821d04161e8a51cc1bf0d1228c2442c8710d9a21aa166c8850ba906c617e82cc835b2f4c5ea8aa3036206b432d47ab9a9a1eac2d68a389843064c2054b3785fa2cda5fec15d17f9307e27d8d4c823b047426b4c1996be25444a98b7313723062539ca73173930766458c1a85670acc15c8966881b320c324840c840f088c1034bf38d462de21decbf307a50aee17e80b5077909f615d827c971f2e3c5cc4c1b99422e721afc35f10a930661f2857c926b0bfc49a46f78dee33ba5d8c7f11761305e0bd87a2982b10fc42a4c0f957e33bc6074a9d994a1e3c5cb86ef19961e8466f8a9c982715f45db4c11853601bc11745c381020682117c5c305361b641174c0f9566294a606c57d0cad302e21685ca9813352c27c8d590a5a1a52603c2fd016a0ef2602c69509f11f8e63c8c8a84fb1f8c13e450f8aee143a601c6d90e9d2f0e47d8bc297df2154433440d9916103254eca9d0f35172e151829f044a172a049cbef075900de151803701251a0e56d8aef0a321a0a51ccd5b0c6628e2108c22904211dae33a876a8c5718ac31349618f422a6c4b0879a976310745d84c01887e1c9a5d0c6c111f626c25aaccc919b6197c5d08cee878725441e18b5517ff05845fec1cf02692e9e30e861b0d122e9a5fdc66f0c3917360c28b58884b17342124bf984d62fde24f831497e31b7c3704bed8fa61a425f5c6bf10752b5647f8ad48c2f2554486861697d32f4c5ad8bd492832554342894110f321e413841e983d202d40df4b019602255a5f1c43d0a2618825f0c1e712ad25de4ac80b512ed18a6314896897b716f431045d18d821742237c0b508dd047608e84da97b3255424982c897af124c15fc90d057d1b463fc82c6819f034406781328d731ae43684b9389262e4a5e8c1110a9a19a25e6c8050ffa13b2060c0c301812e7e2a98695173d2f2e4db826d056b339c15a8ce8978f11740ab4bc581ca281a060c0c1026509ee13d87e4950b339c67489b7150a16aa5e1c6c10b652efe07180e70a9229325dec6bf0db92ece35c86d30d5116ee1f883e90b75081e1038ba493cf279c2874bb1928e10fc26342058fe225542498461087e076c0b38b670d762e9410287a28d6b1fc435a4baf93aa13742238132971b2e3413846058c06181435a41df83be256216ac3a105a907760ee895893c70f744f141dd839207740e24ba999ce0acc6744ba78a9a04e25d2c75313ba1d5a0efc1c903be07125d1c45711712e862998cbc973f11f427c89b28b2f165c2054b079a92352c58346eb8dd613e25aac3c3078e259a591c66915751dae249892f172a04ca2c9ccad0b261daa529c593164528b62c98a2c8c8f164c323440d995a164c2064a4196aa294c520479b8b261e6a370ccad0dc10c265298b5506111db6656876c8a3f32b428f43bf94a60efa341ca5316aa1a0a200ca53080118ae5298b550c5529ae5298b5514d515865298b550ac10fde52983f68203294c080457d96aa15f22b3cb5514a6159a399cb550e65002e5aa800b17522efa23ec59308f913e62c984f8973b) (ReplayFast.packedGroup 6 0x29400589b916e62dec5c78bbb0e6e024c1aa8c770ece1854645876d1836272466f87990f662afc1f98a5315661e4c30f882b0f15187e37a88110d82187c41d89550a921bdc3f8872c8f2725441c083bb06da0cdc18e831518e6056c0af8cbd179626f23c5c9550926102a37bc41d12aa1094248861c8c3f1b04414887312aa187c20584250f161cb467487930ded169e4a8838118ea20444b18771122e1b5c63d85a706e6082c4568c7f07fe209c42a875f128e04543a947db8fb6286a642c0e5087e2e02640c95112a62d7c53680a513722dcc5bd8b8f17762eac5da8bcf0ca20ef41e98be51856255c60c8b7502020034007803b163e2bba535cbc114d531fe3b889170dae2544456838118f6082c4aa84910c3a10945d24c7d900212743e54315862a254263dc817063223a22d3c2451682169c474440d91fe2552182ccd308190bde18282f702c12c7e13487c7163d168e3f885a298eb0c441cd837290fb31bc30446ed8dda1bac1eb416f8da621f20b4cb85170e254c0b7816898e7244c16e82c698e3060c590895698db0a7c403874c98d7057c029858698d3256455d89ad16412d1e4a8842d0ff62d1a1e8c6d710021d321c4c38907a1313e4aa88fd0c35231e2188c4e917f22fc463856298cf0bf41654b99849a25545cc84c514bd2e664ec892e904322bc5cc46978fe2110c26a435392ae043c1a945398ff226521f1c8210a710c0618083e30d2d1afe35f898a98cb11e44734c638a3e1e3a3fac8970fe925ee197897a98c30414136461792260b1a245c48b0c2d317e4dd8b0b04e131762a388730ba92aae2a687e693df07cc34e477f8d822aaa20cc8ff08311df63be877f13dd2bce4868af298b712e433d81d717b516864aa85450b42079430f4c598926185a035c10b14ae01ac0a94bdb8cf62f6a579c89915e50c1e1f6830695572aac221862098af17fc47f88ea98ab14240a6835e8a0f14344f5850698a71fc422184948cc719ec3314ae38cf62b8a40dc8990a82206c22a466387d6198a0b4c16904d931460f681e715d92aae22187f111f622644f78aab0e46088c2de4aed8cf612e423b4a1595da2852627c6a712d130e60c280ec97f310445fc4c318aa22ffe5198b8e97bb358c319495f849a257a5d1c54710e620d2110c221046116162c2872287c30f844b34b9f90aa200a1afc86d10de0d7a4dfc6730bfa198a2a8c62f137e0fc229dc5510a7525ee1d1836a880f334c5aa87b31566101c4bd487b90f635525bec30316f92e662ff867308912d463af891a9433207c35248eb91d6286447344498cc627ac2244acb97ba0f4a507c75f1749278e5348b988d67323c35949c5887e144c26c46b399a61aca49ac4bf1745207616b82f305951ebe5ff89668f4730f451a832d065e244a397cd3b19a6337c3cc8b9e8dc3283c59c46df994a1db2359cc6f0c9231dc652876d08191a563598a7916050926360872e842309241084609990619245f842b999d20ae430445db95ea04ca29ac7f1087212521fac2fd01460b2a1e1ca35048a02a40568b508777094c18d836c862f1fc418b42ed848a2c320d5c3f5077503161f4895106460e0418c8253184e1f1c48083c1122616bc4f182ff018a0b5c06383c2818b0b2c179881d12ce05841e181cf05da03140d5820884f330e44aa420b8dea0db2102c953040a254c1058956840b0e8c40b8319065e0cb44568955121a08144aa8369065e0cb448989710fd508164ab82051881050609e81410829082e4a8839b074622b44aa82790416254457286d710022fdc22c845108ae220c352826b04ee30c429a86f504a624043e386cb122629bc2b7453586da226c1c0853484171b5c4aa8a7f0f5e1164360890d0fe21e8c105845106da215420b889b0702314213cc955121a0e8c4a888ad0bb6254461e839b074635241d0839511aa2f9434a895512a22b942ff83e9074622b448083c110221fc437a8b9304aa094c4aa890d0d821b7c071875f123609e45d2872b0db210d44e28b348dbf1b7c07680f50a9a21542488c4f15951b7e12987c7122629bc49a469586da19141c282f3155a19246418951187a31bc5af8a6d014a002c5d58bb90e6e11f43b389b90c8a0bf457781010c5e2e3c5da8bcf0ca20ef45348c8f194a1db41b683811a76334c6b185ad19f62f045e48bdd012631dc6458c1b1392337c60c87990f66195c3778abf088a1e8454d86df1a9a1b846ad86948bb71fc4105836d11360e045b7843f087214d4066881115fe176c48e4c518a9220ba29ac90d0d823134628420b92aa1fac1f4890d0d821bd448087d710222ae44aa84930fe208141058535149616f425d868916c531465c98bf48d2b2d543198694989f063430d40f581ea03b2626c6f10de62fd2619c6d901160a72102c7f10d4a255425c8675143e30cc54588a1123a1c0c102456f921a15ba625cbc10611312633a82e284f3122c13c4afb8db21b5c57d4c47883a2e323d8c6d90f620a8a548c2fd1521311617f868697db244c53787c68adf12445f6452f936214bc2b74c43883a222422884229883256455d8534987f223c4368838987b09145a94c3b95a2323a61cc4930cea076a61bc1d1163930a600389688f47123c3e987a29753147c3638ba885e310fc17884dc95230fa45484bf584d6220c2a188308ba7091405b80b90b72)))) (q (q (ReplayFast.packedGroup 6 0x7441b683b3056104de027864512a60124027811f13b60eac4a8856b16a635246c68b5f13722dcc17e8aef02023064641864918de29b4052800b16f62e3c5dd8737176e2f3c32887410ece16b43608d3b19f6358c4ff8c2b07a61854049813717ca1974287408f92a2191417e88070ada1a943d186c105ce187c32282fd100e254435286c1187e1e8c26280af015a02a42dc836d1402226c418883910de023c34789570c1a118c1f4872d12aa31344a2881909fa300a047c477032616140a6847f011d187e4b882c70fe61a1c4d8843511360dbc1b6890f076a169c41985630a9a06640c78315140a28dc0a18275101a16e22d3c87310aa0d7c20e84510a0e30cc3a744358d8220c441c849510aa10d4294895485cf25441d6864505f61b0461f852b05ce0b1c05680a90b720dac102458590aa0d7c22885088a571f6415987e118510ae615c8ce6875b0e541bd836e8757205c4ff840d0092013c4ed86c112a60eac1cd836f113620e44238841109623a43ba87770c8a201c22c845717ea25521d5c049102e10346c689ff009e047c4ed8d63124a248c6a483ab119a19141d68be50cba143a1d5c6c1102e30fc2d68d8d0c92320c69d895112a633ec5af8a6d014a002c4dc8b7316f62e3c5dd87371782298432282fd15de040460c860107a60fe43b381370c2a0e1c51a895515720304249854d075612e43f88b8109c21b343ac87db06b514a62a189908a1f1cfc263cbd914b10eb617e8aef190619245af8a6d014a25444a989b916e62dec5c78bbb020230645db8bcf0ca2002c39b83bd07f21d9c6a485ad0d8234ec67d8bc10c02024c30a8387146a243c442895515721fc40608493170215341d5c72108a904de0498be514520c5c4aa411f809e0124206895112a627fc4928923023e0e8c4ba8b3112be0eac563411f8ee2013c024840d12a627fc4928923158e2364467856d0dae0eb43b886a50d8230fc4a8889b106220e45de81e10dae1dc4400811f1402218c22c818f08a2115c260813704d50eb61b6890f065a0cbc43183ff0c2e19140e98485100e105c228845887570e8c1b588170d820dbc44d8839106207843b8897b0b720cb41db891312e2185c3228c3f0fe6121434388070756105c17f868f0cc2022c4b98584826f11fc138411f83c21dc4360832d065e185c3f982dd090a2dbc3b785b3082e0eac1af811f0d1e1a843088954809f12e45af895316e625444dc840d00922b6c1ec8c19026e0eb46c68a6d014a2dec5c78bbb176e2f3c32887f10d8234ec67d8d6313fe2494491800b0e6e187c3598c830c9214a437a824504aa094c63782810e82222c3b38811158e1a9442a89d1098e30fc4ab8bc110660f1c300854d07a6013c42b885d0aee1bdc5d2404f9a9218540498be50ca626b40f3852b01da013c1b48b01033a053c045845d0a1d14ae3e3827512aa2f643c545298c3e04dc4ff89d1124624944ff840d009204dc1d6861f0d661b046b188cb0b4e1fc4360843f09b214a42958c3f09a1169e3c9888b0c92320c6c68b5f14da02944a8895313722dcc5bd8b8f17762b6c1ec8c19176e2f3c32886c11a7633ec0058737115a0e6c6a48ac70b4e21545e08839106618042a683d307f21d9c41384470e061c84099861501262f940db8279140a0b12413c7f1151625523c9c36f113620c441c81e104e208cc53f89548f1724d413546f78e2a1362263c8311072078426346b38fe21b044a8895307460934598836b06de205c44d88391382249c21f87228c3f27fc30f843917b2296230fc7f11516255230acc8315a21aca2d1c3270ad50eb63f884b911410926633899504a61a8a09bc7f10d82103446d8249097204da124c8db119e2364024840d12a6249449185a309721fc44a883ad11362dbc5de843f04910eb635286150fe21b04456890f06e61bd412282550b7209d414083ac8c2b1fc444289c50491169e3f886c111362dbc60a88388b471b042b6839b064a1bd41228373113620c441c81e117610eb64e08a4f049220cc3ac818f166609aa140c75f159d092636089c1149e09c4062c199106501262068953009203146c64137891e305c26d40c591b625441c083191432082c5a089ff026e25441c0831906e60e841ca836d018a255a09bc3ad17b20faa024c95112a6258c1c08c75081a27fc49289231022092457a87f10b4e243c1b684b90c2a22844e289c100921b0438287071076168c51b818f0a7a2972024cbd90c3e1fc44a8838100921c643908439026e2e9452c81630da631ec140826b0aee122426d461f9516255230ac2490b4e25441c0836d13fe12e42068925124618544a889530702243c4aa86f3141a1fc44a88af510221b041c0849315161a7c5ca87030a4604dc41d81630a860a0452c857718f5185612489ff081a12e41d645a78972092412289ff081a1bd41d6c7f10d82255413c8b6709260eb4396424992a625441c083bb081a27fc49289230b4e09245f2861504aa2dd44ab461592a2072c1c083bb06da0cdc5978b7512ad09264a8838112a60f0c63783bb190229a4669861512a6258c4a8838112a626e45af8a6d16e62dec5c78955185630640808aef15ea124c13c861d081610944158249008e04cc0688b36849312e43f88b810492138436686f509ea13bc487874e8c2b31d44b18649190633ec6b18b5f14da) (q (ReplayFast.packedGroup 6 0xb2a064c4230eb61074063814d0bae1a3c34989190fde13b2063c17b02e2141a032c22f06ce031c064823100ca04cc07f80fc856316bc4ab41a1826a0dbc0a1895280e71dc44ed8319076e0cbc196891314b2206c4a8818b11c61b0447d83b5102e01cc37a897507220b1c4b8880705f60bac1728b8705fe031c16485d712aa19dc2a1895303c22bac2ec83ad05ae243c0c682b30966169a039c771076e0cbc1968913063229641da881715da0d9c039881706320c941db832f065a244c4ed8aed001a2964469877511c623ec1da82bd16a2255c15880870b5e03a44aa82ff0a86313c4a9862d034101ce1658a5512ae0bac039881b0d8223ec04385af053e255417f80c70192150c2eb8065150e2baa5c3c5af12ad2bb652c88e30d8223ec1638971058a0bac5a889570b5e255417f8543189e175c575818d10a928ae0438956942722642208a4484bf201c12f8458934f1a2433a8568874f0e9c5c280a514da2d7c5ae89a7170d0e3644d838c92bf257c4a9456198b62542184c309081b158420647938ac21e4a4f7c0e3190916862d0895080d701ac4a946638cc625624bac6f505891f8651587e083c30e040f043e38c0e0f8a37bc6f712a505be409816e91cf27bc4a947f595da256218bc31712b515be2b7895a86570cac0c28a6685d323b450988e683a30744174424f849e25d2345c68b0fe91126224895894331dd450c47738ee62fda36ac7f90da9300e4ac818103b92ff600b801502d1006e00d801902d12fb64ac85ff0cea11225d7c1ed0339136e26d8689175d2f46069828c979f05642aa8c4e82c30fb41ef816090d310b415040c590e60314434453d8a7a2baa5c1c81111fa2472599c31b101d2c1e41b8bd110d1225e44b88f7160d2cbe4488a1a95ff25542a58aff0d0a2bda479c8f711e52cb637a87c2960f1a2c2ca41498a22052428649bf92b222bc4df4b0184a62b3e12a89ac86871a641a14acd8ebe11ca561c95511fa2384297841d17052a0e0748a6e9503065c6044a7f85b60b4c0b0419f807200d40cf4a778e2a107438888b494df16f4138849d0a1927062758b62937b17fc47e88ec932305b44fc456580ea1f1c4b8415180a6054229fcaaf016e02e455d8699101104a64a8853f148501564a98269163e01540948564931f256c16e8075050925ce50f82708e53275c394496d92a60e8c0f3895f8b0e05540298c60928b1b14145492782aa008c0a748cb8cea136426d843f091a2152445c111029d21e62a588fd041d218e14582ff15862552413c5ff11fa23a240cc9550bfe25542a5867311c1203656682688fc30bfc53b47db8a9623f441b47d99ab6353454d8abf0f8b14cc679448b89162552109c95b04260a2a3e1c89b06d91ec631084df09b20bfc3fc82848f5f1b6436b829c87c715e41f14793881a024a3c5c5ff15010216541895480c702144aa4027804e018a3b7c54b133d1c96575883911361a4237bc15b020a0552328c9530ca210b2376c72504e102162ff86730c49004604280108d67153421346918a9a152c09c4651820a1e7a30fc953074631aa1b8c39b06e116966a48d3f1a962c1c6ae88788a5f24844c382708a57254c1d1805913dd0ba617483888a1f205c2dc883104e625b20e5c6890396135a242c63912a62dcc5bd8c3080ff006400a807f085a0a7a209c4bb058910361ec863916f62e3c61543ab86520c9c48942d797fa25420f0c89b08a9047e6ad86330dd901e61c083ba809f110c44c85a480932044024808f081a27fc492892312aa1bd412284930eee1dd43608bd90c3a09ac2128b328093023c0278049081a27fc492892300f2047c3f58954823f33ec16e8b3703c22bbc0808c1911d21b0469d8957023e09346418649048a31bc5af8a6d014a002c4a8895313722dcc5bd8b8f17761cdc5db8bcf0ca21d043b3825304aa2dd45f283bd14d2323c652876d0a9a14cc1e3889b104a0c546ab87fb178218040498c7705ae35241cd8ac706e60ca41a787c7010e0a7216bc24d0c9232946418c8b183627243c886ef1b1a091463786f50d82358c18287a10f7a1f0c3e2879b1ab6353454d8abf19e633844aa8bab1992150c32b860917f2111422b8bd5084a1d5208fc11f107107864aa84930815047e08f824d190619241228c6f16be29b4052800b12a2254c4dc8b7316f62e3c5dd873715de040460c8bb7179e19443a0876704a609545ba8be5077a29a46478ca50eda358c5e08601012631dc6c685ad158e0c1208fc8471a9101e6047804f00921b0420689ff124a248c4a988cf00f2226c1b388311072153408f83ab12ad047e36086f5048a07843f8852e80f31bd41268245023e0954360895112a60b9c61f80790fe60b7416b898f057a1214343876f05fe04dc20e8b2d0e56104c4a888ad072a0e84442852b04e204543a987b107b61eba209c373076e16e42d7895680f3254c173825304aa104c287832f076e16e4489895714de16bc04382ff00f20634348450f86e60812209c24d0d4a1bd4129825505620dcc10243ab84a624040768bec85cf0e6c192837285631b0409b841d065e16e448982750596201c5a8842304e2293c22b8413031e09aa09bc0e310e60314527411f8d8225441c282e5186e0c5c4aa408f809e012420689ff124a248c4a98951023e276c09b88d9119e236c047838505ca) (ReplayFast.packedGroup 6 0x254c135893f12ae13dc27487e70d66108a4e0c0a7058217fc4ad8823043206f40db82ff090e285c4d78285055a09dc4d8826b145e00964a8838101e600945bf49b1903e1b4c4ae49af814e02dc3e34981816e1f1a4afc21d165124c62468b6291eb22b41b948d7891a09c2466c951115e22642a58a428db7254c084869d124e016a2bfc45d14ad151624384d68a7f1dec49844af82ca257a238c43116c10ace1e583e9078105464a9815f02a10a6610d84e284230854108429785f229c2053c0a71252254a053c0a712a907fe36984af0941029e4ef8951158228bc05784430cf6157445687c3098a254c4a1812903fe1f0c4ef812912a217fc0b884430cf61fb414b81d70a8a12ac3278599014e17b421885e8852f11c405787f70fda0acc4ef89510bfe254c4a18171088619ec2ae88ad0f860db40dd84c5167a201c14b89810a9a0ce4025833d0b321ec426585bd01ee1b3447a84590b3a2f1a14bc0af0fee1fb40b884430cf6256c0de81bb098a2aec29f8001115e121c5b186810b7a0a5c14c858302220672238c0af13be25442bf82b312b606f42ff8953145e110c33d855d115a1f0c262866d0b36255c2a687e7157614fc59e80010db2201c1358459090e27020ffc471092a269424384a708f607fc135412992a215e409444bd883e12f22bfcac113be254405784430cf61f0c262865d03ae255409489a512a6250c32e87c313be255409489510db628bc159855d115a256c4ff867b0886075c2cd854d124a248c2628b3d0fda201c4c080af157614fc00086d904d6116424384f716c61a0449f85bd119a235c2bf49a5945e110c33d891f08e2271424384a104d5260643a89568db724a44a945518886166a184ca411756195c1ec85511856255436d830917d22a8c0028168856702bc4ef89510566255248ccb7312a62b6c28c8b6a84f7066448c413b887e111c138827b027525d650187268aab25d42aa81590c3925d64ba827108a2241c3a8497592aa038c2a48a4f123306a42f44907829a142409882708537322c60d829b1931240e5e08bc886032fa4180482190422562477c31106e5047e6a687a5023d08d63a682350ea922ae40382ca817702bc05d892e90371a1424989531036152c34b8959015e31c457b481b9156226440888fd0a961b0441d881b10aa11043f88494915722ac4ac85ff1589239634c880e91572b7c34bc92f0d0a124c4f48696907b05b41b6481b8a9619cc47e85ff12410cfe408833e873f227450a43019546255c0018b4b04d907ae0f5839f06012016125836a8fd3254c0aa898102ad1f664aa88ff092618723e0c83911360dba3cdc89b115a0dca208c41117391d964aa82e3084a242444a83968e5b1f0447e82e8813f095404f47298f8e0b1a343c6f50ad9198644d82e68c8322643b7462d800a1f922ecca030e55169e1c08c748b2b0e541d089668adf1d7c2114013849a004a2b2c2690d322dfa2b0c75f1349113632e865505d10bbe22682ee8a1f02ac5a9836d12a2226c45784370ac1139e51b89ae8987331c67087990dde1e843ec879a897b245c47789fd11c90a6e60d829b0eca325a259cab3091f14cc677443592a604445f0814e87c315ec45543db92a222bc2cd43b5920621bc57543138fe2241c44a867d0b290af61cd832506e50ace25c892e856317fc33a885284930fbc59a423186520daa0b8c8a902e108be3bb84e683430914598401f88ba007c3a6418b890e2d8a0b8c8050965052e4a9839b1475051e394872c82671b6436b82a081fb0bec15b40f987b60f82064c95101f2056c18a407394b22b52032c4b9091e1fc42888029888619ec270401186321b0440b88fb187e0cbc1db832d122600a403280110dea1f1c13a816f04d6206c4a8818b08f201cc4928923170e1b0447d8c3f05fe01d45d0895505921fa42a1866f097901ce47d8a2b11e20c3c330891512220bfc4aa82c9174219bc306401180520cbc196891311f60edc4b886170d0e0bfc00885af12ad0046014832f065a244c4b883190d8223ec30b82eb13620b14403868705c2019440b82690022276c50c807312a2289422e808f106614a44aa408f908620f422c40738d8201ca008c029065e0cb4489897106321b0447d861705d626c41708073102e0c6447d86c100520cbc196891312e2185c17589b1143209a416288070d0e0b840088065076e25440c5803b08f223ec4788923124a2864360808f086a1a243208635113604cc2c28b4480e72264509849480230cbc196891316f20cbc3e38029065a244c47d83b7166e2a7c0088c4480cb019413985b9065e0cb448983b70b5e255a032c2730b7200a4197832d12260c6436088fb102e0bfc03a895517421a1c55c86d5058e253416586f505fa032422b856f083a108a014c32f065a244c18c86c111f60c941db83b5102e1dc447189db00e609cc2dc82b105fe1594014895514422bcc064824905fa01945f940738ee2276c471832f065a244c18c86c1102e23ec1db83b514b2206c4a8818b00e609a43e3803b07220b14512880701fa1dd43bb83190d8223ec44d850f12a903f6487831306de0684259883115d61a2444a895311c2051c0a582910b4d03261db831904e616e44aa8af312a2062c01482ff13b61bcc36088fb076a205c22b84c30192276c197832d064a0c6440386c300ca))) (q (q (ReplayFast.packedGroup 6 0x4f428989550bfe1864232862d0d211a0617f80630042256c2998cbf004a019c6b180b515de02bc0b680b9016e16e4178895307462f040808639014a002c2428bbb0e6e24645db8b690c020f4c1fc85191b1a2b6c5b98cd312a22d7c4dc81a715a233ec079465b8cea255228dc1010c7202942428bbb12322edc5b4860107a631bc534800b0e6e0fe432487630a32363456d8b7312a616b469d8cfb0c2a1acc28d42f185fe02d457781010c7202942428bbb015e24645db8b6900ce002c39b84c50cb631bc3a08681016a2bbc0808639014a12145dd80af12322edc5b4865b00ce30ac1e982f08d03256c47d86c10fe233ec2d989390d022f04300468187a625543bb8775004a1b0447d80af1ac6205c49a8ab90db616ac34046db86d60dbc4e3889b0d822fd2359c67b0efd0bc663784c5004a008440b8d6302021214057816d123202e405b85b91b1a18e40528bbb176e2da417f800b0e6e1d042998cfb0d020dbc44d82f1052e24e44aa86750d650bc66378a69020218e40528485177624645db8b6900161cdc3a08cd301e632fc47d86c10fe22ef43e0893b05e2255435588548d67247c5c146ab8b7a142a340cc6f14d202e405b85b91b1a05b4057802119a6009426281b706ce093455780f3009a32fc3b589548cd3093414b40f39a76320c3248c8f0ece03ca32dc2ff0342018c4a8423f874608fc59845ef902e22b41a5886a86a3205c088835110c9146e4a88b5f1372069a1afc9651389096e12d851b06bd176e284850d01162eba23fc47f1489019e4a9897900cd166e4ab87e712aa153454685ff092618622c8c3c707d223b22bfc10502b61fa2033c0af00cd154633d89550bfa152c243840a8247042c0aa81230cd1066608487e7024605520bbc8a1148903ee4088955103223f45cf406780ce22b422c845101f61f0c01284c502ee1444285895482ef2e0c4aa4113970603fe288850a81f722b422c845112ae06f40dd86f5155e1d5c08487e70eb206942a68a8d1622255447e83b080cf255c05a80b9004a06f40dd836b06e62abc08487e7034a019c0aa86db0246017407f80fa804302d40cc8021098a20042a88811122e05dc500847507fe0e745bb864b0c6e194c2bf859114fa044c010895312f205dc50086d71002114422c411394de044c234818f0a5d164647e89548aff154448b802112a625e40cc8177140211d45bb865310221a3c31b83ff10de1f0c0b886d710021d5c258c46311ee0e5a0bbc02112a625e440080af12ae06640dd84c50dea2abc13b8109151a15cc48b86d7100212c4074851114de2d8c22b817708d231f2258c8010962310a2b9c4510add1546010895312f220044ab8199037a06ec262894307361bd4557837314ce15fc44d854d151a052c091895109ee110c3278599029a17dc227845d15f9142e33a89308447088c0a344f78aa2254208dc11b0ead11d6408888487330e6423a44e9849a15ca258ca0104321bd42274475849a0daa0ccc9571626066401081bd0376254c4a1814b07360da41b9889b016e1f1c533854d151a048c213c951088616620ccc025004221cc07380e3122e204452783ff03321e6c52643b192aa17fc2f4436982c617bc4a8436588ba044455840218042255210cc45d115a053a0fec83913e220d2010c0210bfd069e5d58c4a8043008440b8025098a02e405b80b502da16e447e891705d223a43298923124a07f4288851304320dbc45681a683fb009405a816d015e06ec26281fd122e23f433a881706ca0d8c44d8bbf06d221c45bb4369913620e443281110d7a2c644f3436586de2d8c456848d034d086644d891c83fb1ee43da850a834f20042c283fe827b02bc2628b6280f72adc445402186d2008403d86f5102e06ec26280b7157616e413b805f029e23f448b845d089a148445c846881e732945d440f18a2610fc3d840a785f2302a025c5770d3d00f61e383b0807301ec0108268806b2d2c32d8aa2804b009418d831d1575009605780a7058202dc01086f5037a06ec26281b7004a196432e86430e7e05c41228253155e093413b804b088603c42a680f30b36255444d879b112600f424380350072254a078c9530fce255a025c951070215940798373027204f44a9403d92aa2d8c340840b0a2e10c201ac41f04d61b4c354870b174900960de80a7006a2abc26281bb015e0b04012824d007a254c3f38956807b28bc13b8a59048a1bd402580f112a600e419c833d06ca086401e892704d900e64aa80f101e628bc13b8a59088619ec47a8c75007225542ff8a2f04ee110c33d81710a22144c28a8517034e121c265841f04d611d436981fd0b2210c444f827b0961069e4aa85ff0096153407b86ab117a23144af403996c6136417f848d090e091c20f826b00061b4c0ff8711174900d60538951006a03cc4c0403592a20e040de80a7036e04e44c0895116fe254c09e8372804b029c12680af12aa19d426281b7004a02ec2498951172a0e042ed402592aa02bc05382c10dea06f40dd84c513820094557867516c6144c28885ff12b6208c10c8427006a00e40d38952884f05c433a895309d21534078804b0d56109c1368927165222b40758b8c89d31f9c4ab4025815e13144aa867513822d8c05382c10bfe256c411821902e21bd40de81b7135e128c1428277055a26c40128443145e) (ReplayFast.packedGroup 6 0x2e8c079883681ff23f44aa40fb804a204443988990fb62552079c6c50b82138a048c54710aa145c0b88811149e0f1c0d18b110ae217b426888f31246225c11d883680d3009c6b18cfb0042256c2998cbf16e60e9c00580af15b60f642428bbb0e6e02d45778919176e2da405b80b9004a334c5e0860107a60fe40348027015e009401b80531412131437a88990ac2044c4aa406986d601a40b685b905b236340a8406996e60e9c00580af15b60f642428bbb0e6e02d45778919176e2da45e0860107a60fe402980370da6009c6b18cfb0042256c2998cbf0cf602dc05c80250d9a334c1b5836f059e05b42dc889b1b1a05440d080690c961954303847908ae10dc0eb85de80d3256c16c80251022254c034895b016e02e4012802119a606f40dd8291020a042421680030f8e256c67d8533197e358c1b5836f0b72363407d815080d3218c362876f12a9009e02980370db2008417c8953037625e41d1824d17320c1c4ad802705420b3c3f482db02c900de05a803680bf16e44bc403799f6014c366803716e60e9c4a9895113722d7c5368b7b171e2eec577810118322edc5b480af15b630ac1e985191782069c568816d016e02e42dc800b0e6e0fe40128021098a358c0348c83191e1d846a48d8d0a322b6c57788110b5a334c69d8649194a1db41828c7900be23ec3f886c10cb6228404889c504e102464cd8ab9175a18aa02fc95b197e14cc079403799f62dcc1d3800b12a625444dc8b5f14da2dec5c78bbb0e6e2bbc0808c19176e2da461583d307f2014c50486cd02e2008466980250376131401b86590ca6190c49180671ac625e461e8c6f009229a44ad8cbf0a66017c39d8b2d029a2e0c4aa405f80be117422580f31b1a233c461855480bf28243668423116e14243ae819f0aee23cc2aa403780a600dc37a873d0e761cc45968c9919062dcc1d3800b12a625444dc8b5f14da2dec5c78bbb0e6e2bbc0808c19176e2da40578adb18560f4c1fc876719f6146402986cd004a20442d6802119a634ec0de8d63187a15ac6378d4914d2323c0d38ca518ee18543b68c8b1b1a306c1f483c11392170466f87990f661bbc55f87a1153635346ad86330aa60f5c602852d1ab2352c69e8ab314a21fc4360893b00bd019e06c8066806f00dc67d8b73074e002c4a9895113722d7c5368b7b171e2eec39b8aef020230645db8b69015e2b6c61583d307f2014c50486cd004a16b401081bd037625e461e8c6f0c921584534876301222abc08487e712aa153454688fd16520ec2048c649190631bc5348c8f194a1db46b1851915de25444dc8b5f19a634ec2b5836b1a92069c63b86151916363460d89c919be1e643d986ef157e1e8454d8d4d1ab618cc2a983d7180a14b46ac8d4b1a7a2acc5288204806f33ec5b983a70016254c4a889b916be29b45bd8b8f17761cdc577810118322edc5b480af15b630ac1e983f90a3202dc05c805314121b3401288110b5a1b640108cd31a7606f426281b7006e0b0c17c82fb05e6320c6b18c3d06da15ac1d687c318de0e146a4864916a229a45568bc10ec6323c0d38615194a024463b8d8d0eda339c64588c90f1e306c37789c90f42337c20386090c562eb407f891c806f33ec5b983a70016254c4a889b916be29b45bd8b8f17761cdc577810118322edc5b480af15b630ac1e983f90a3202dc05c805314121b3401288110b5a1b6401081bd037606dc150813b12a60fbc087814b07360d6449380368277069c048c95112f230f46418c6f0c9229a43b18c8f194a1db463b8c8b1836272469d8cd319be1e6437787b3157e2a6c3d289511ac635243978d4d1b1a356c46988c90c66154c1eb8c050a5a35646a58d3d156629443f8859b0d821f1c40680c506da1f0c048813b16dd00de0ad8036833f254c1f7814b0ff61eba0a8cc6f14d203ca0a4c49309c1048e0918952803b2b5c00e844a827b25542ff8c4880df19f4491839680cf038c5e24053816a2bbc0808639014a12145dd80af12322edc5b48adb00a62d7c5b9895312a226e461583d30a32255c0d38ad100161cdc1fc80b900ce02dc2dc8d8d02da358c012802119a61314034806f102e35245e089510cb604f445688fb0fe228640248459138a228422b885518ca219c575818f14b104f66b181a10a3501be4ad8cbf0a6633ec0794069817202dc2dc8d8d02da35244a98d63004a16b40108cd31a7606ec1d1824d02a215fc0d0836f075a2f2c637838500d206ec4a983a302a2008417c8651004e0a8412e814e80d332f467d859280bf13142df85bd0c6e28c44e2814904e1014e0338953004206f40dd895700a60be41d18b9912b6009c0a7892702aa069412e806910d1014e05a80af0cf604f457781010c7202942428bbb12322edc5b480b900ce02dc2dc816d00161cdc4a98d63102e00846698025037a13145e0860107a60fe402989551032018c2ff88fd0a96124c2f4895b05b222644ad854b11fa17fc3b78879177e2aa436285bd140e000c228828b0ca61434216859101161f3a029c67b1b1a1314637877f14d2256c65f853319f603ca013c24d12a60e8c17c805f020a2aec03782a105520ab4216896d00a6009c131413d80ce05b417f82f1115a1a040cf82ff10e621c42de813d0cea25520cfc5ef095a0f1c08880630376067c47d895306c60bfc0db89510cb6)) (q (ReplayFast.packedGroup 6 0x194418f426984d211aa328c1d307fd192e231896911461d5a323c8ad0b25002645480088c5b25c448081948c3325542ff8a3702e2107c2d883c10b82289c57588950f3621c44378ba5186a14ba304c59b1565176620e85d90349181e44d8381162e12521bbc59506ee0dca300c2fd14a90ade1d082b68bcf1b9432f45e185ba2cda134c89b06d905064ab831900f20dcc134880b0281177e0f681e70619175633f86a084b7096c27645d1921a17422dfc2f914a916ee01284c508ed166e6698a508b270e041b9448f997e256c372848e8aff23f44088b8304e2280c55c420390261ae410186a48237046c3a64577888622d22b8c9b912a5128659e84ce85930e6c477419584a61f1c48980750b5d054e17f802d0592269c4aa410b8f3620e207bc917104d034e57c8a5280fb22644b7406b8dea093420e842308ba01f4069806a80fb256457e895680d71bd4126841d084601ac228827080d701ac03e83110dea0934122841d0aee039444488590f3619944a8814704ea1ac4135849912a9034e20e824d0dea115c211406b8dea093420e842308ae1bd4126841d0846117403589550bfe034c4ac406b80fa15c437a824506221e6c20e806b028d034e57e895680d701f42b8866512a2110c12686f5083a108c22e85bb048a1bd4126895300fa0c442b8879b083a1c9c3fc894712b61b14332895111ea0df41cd842308ba1f1c0858153012a295c0f6806b04ee164c2bb895703ce07d422884a104d61304186857f0ef6051446080f701a6229c1468195079e166c35745bb92b22bf44ab459b85e60dda2bfc95b17a217041e585208ae31bd41268c4280fb1bd4126841d0ae215dc03e857e8b27215c42e87568aff2bac47e8954899b1af420287dd055e256a03ec6f5049a1074211807d0e8a310a03ec6f5049a10742118451049a1bd420e857f12a60e6c2bb85710846117412a8271000a1af44c584050dba254444d8373069e0d342668ad70fca164c13880050d7a15fc37a824d083a15dc4c5895112a6108c22e839b0dba226c1b984cd0fca095456b834d069e0abc03e825512a60e6c37a824d0aee1af436e889b06e62b5c21182750f7a25542a1845704d5164e4ad86cf0fba01f603e829c8aff27c44aa457790a2213c3ab4571909621043ab453d90e614f22aacd3b1a7a191a28dc8fb187d143e12283748a131c0438987508867201c167405980b2126a177c43305dd08ae129822a89bb287426e44ad8a8622921edc9510156028444c843b07b500661228a3e802b006400a895b05b2091a244c89b070e2544342894e890303ac588447f92aa1a142f3446f935a020a203c32d16f9047e54d811e87cb256c102436385fa0b121acca6107790c1658d85d485e31f4c63e42c38ff22532130c45d04c21162151ca1f0225098e2bf8952848309041d1895284bb19c433e89688483090433a8954848302bc0128003098a0904403824d14e227140898954848309345a1423b90221e2a0f8c2dd0c2d075e3b087630dce323a0ddc3a3100906a61ec83e4834b107460089d2833f29a43b38c8f0a3e2a720cec6bd10e207f20cdc2810ebe10fc4ba41778a46232a0b2c7c70c8904ee5bd8b8e820b0904170861681ff22b41b540fb85460a7440388b712ad03ce0cd81f10ac5024636b88a90e9d01a6237895880cf320c3248c1c80a7205c1b640378a922972001c957004a204401b805314121b640de84c5017202dc057800311f61acc12280670cb201a4048885f1092216c54789d10d8a16e440687c3160d02460338923006e014c26280af000619ec369855b0122131401280af10221acc122867b17c605c42888523148a226c448883d0aee158a048c621086e09ac2448b6280d3019c4918653004a204401b8053098a02d405780030d66091433d8be3037605c436681bd0eee01a42ad8a5908ae143c43b88b70a1205342df816d0121019e0128811006e014c26280b5015e000c3598245037605c433d80b701721b4c3668953037a1a2c0338777115e03cc00184c5037606f4012805312a600dc05c80b7015e02d403387770d16204435982450cf62f8c47d81710da61b34325847911a2115c2878509029a16fc62a816d148a293c3be889103522b4a079cae30d1e01a42ad8a59086e143c3108bdb0b72145c62e85c511221342034cbe311f62044088884910b60694547877d16221e143c486a702ee2cbc4ea406790221acc122867b17c61b342dd806711f62044369845708f2319447885b910b61f0c2ad847f04d5019e43b80670c9622dc2828509029a16fc1a985e10121019e40886b3048a23ec36c88eb11e216e44218a8f0d8a0db44068aab161d009e45789888007000c47e8954800700dc02986cd004a204450480af004e1314369800301f616f2001c00308ae114439a873b0cf603ec033827116c61204135854115d5019e43988190c15000e4a98025102200dc0298a09098a06ec05a80af00d20e6c36c80271ac600844ad8b73074e002c56d83d9090a2eec39b8aef12322edc5b48bc10c020f4c1fc86cd19a606f4033864b0ca603ec2de8507011603fc2c8819d053a041421685e10006206452e406790ee33ec4ad8533197e05c433d881100ce22dc2828509029a16fc42a8547012204442f081a907d236340a8824505b20b3c14880f3112223cc1d840f38a8e) (ReplayFast.packedGroup 6 0xcbc0468171005e254c36987c712aa0edc25c8957056210540888351003e293a055cb43121e17bc5d2886f0eb6097453b401f8a46142a000c08d0d6e00bc4ab8953103e1b4c05580cd01ae1bc42f386a912b6236c46988e307d205bc25c85e712b625541f4881f0da600042d8880b1202280400f86750562112c442886b10521ae20b7c16f11361e6c330836d10d62404412861882df1bc42f3895b12ae1adc4aa86d3103e1aa4464808d097200bc4a988310a9a044c61c862c811b1bc4046895712a625640c08a4b0d120004620832f01da15340b781090d6e00bc40f86d316fe255447e899f10662cb410386a911c614ba046c9510002254c4ab8c41065e25640c080ed0a9a1adc40f86d30156033406b85e70d52256c46482b31132289a017c6cf12b600bc12282d9059e201c228856e805f255c4a986c70d9e05bc00086f10d6e1ad43af8281028e246c3fc879b0cc20fa453882cb07660c6412a8039166a00ac017808d050a3044110821e8adf1bc42b7416f915a0cbc0c280ed06e61e6c2a6834102de1adc4648af08c5b0004489862c8d9f207c36980cd000e139a363c6f10da61d7c5d2410b8c8e042a35cc95511fa23842f489a104e1179e0038b92891f179c247461d8c3a102c4968b628d6b1adc3de46b3946e281232bc7f11741143e1c3850e8c0b334c5aa45a98dbe0cf431d4439972e195c19ec6e7191506be4aa895b092623fc21f84390c09068e04083df035e068a19cc95b0eee2eca183c1250b0d0ab615685a906360c7455d824d14bd0ab61268381138e0df44a886b3017202bc05b82970d6a2a944aa80bb13ee0bfc4a983a303ce21d418382ad06720cf414346b58d660e044a8895b01762552359c24d05f20b12358c3e9053d13de0c08aa6804728f40118afc87e3254444c84f687b31f1c4ef41ef87b20fc45b981a8837f256405a81ef037d1abe5d580931782303233cc67917ad0e2e4a8838b0d2916862d0892104e221545f546a78d7a262a156c2ad12a51a965778519080112be5c78a330201089627d87aa802f0be400b822510d10ab615682a9095d1a8616e87f913ed1a4621884d111d91a2e6068a330aa1029e0af815b014d1a0644c899c8cff17445304671957e19c233ec7110ead19c654d866595661552331c7c306962d0a32fc6b512b5040608083f116e62e6a32dc65b12b515c629e8c130ae22d7232dc6c1121a1b843f5415d8e6605720c4c58b0ba21cdc530818880f7205403d41e183c225621dfc0f5077d195e65386c68ca3329c4e4463b994e1db231ccca51391075e56881d68c5f2b44648460794d2075a1e9cbdf07a5024e5ef8092874f0e9c5dd400b874e002a052c0a5177117460528bba8b1702940054569948218ea2a8ca410cad14f65208bb687b30f64317440d87b218e2080c1010c5d06660cc895282a700ac0a941a7881a069a09bc0e7026d14d640b865088df0034237452587d22bea050c0a10aa1007e02b801e89cf035c27344bf881a312a16bc2d712b1121662c895489031fb42924009922a0022233c37f0c0d0ed62e8895a86ef205429e43599532254a02cc05912a50d564848a9684c322b4130425f915a097a0b7c6f102dd0bbe0718480812f2b7c5f28b73074e025c0518a34812f2bbc0808485012e2eec1aa8a6107790b5e25f8a8881f32dcc1d3830b012e2f941aa80f90779057639b815c83130ef41aa415d86b20d5207ccbbb14c103d60808638818b0c944fc403597d22ff45858034812f002c5dd8736808f20442c8400792aa284446d81890eee238c46f88d305de15a452c89530a6a196c1bb8663057a162c51b801111ea1b04062836d04a605c422b84b9000e02bc48987c912ae240407a886f179a197c21140079422236c0c487770ee2238c46f88d305de119c2b48a5912a614d432d87a306ee198c2c58171146e1b0461f8097000e073c16b815d008e1a441da84550c1a2254231872a812f0af400888f5018a0dcc1ca83a106da115c40e866505ca025c4808956812f259c14180f90cbe0f0404b8ba508461b6454946659422236c0c4877711c6237c46982ef0ad229644a985350cb60ddc33182bd0b16004447a86c1018a28dc10e817108ae12e463382cb115628142118907018e1d6c32f84250d1e13b44f646638cee1fbc54a465f883a118c212849117f50dde23382ef031215a452c853512a6196c613801106e60e841b68af5062a03040ae881d06ee24044ab465b926a25522c5c9db126a25522b4c5fb031107864aa8bed092619d4610418992b2162c13b88e303c209541298aaf031215a43448bd883c3162c17788df11c625540f0865b06d907862a181e08cb709dc4ac832d157625541db89a717b1162e2c5895683971fc421c81ca8b17296417788e31422162a042c955092602122c5c959030209cc4a98769139a1a2405b89550b72124c205854d01da2abc1b68535870e226c360853488cf0bbc4ab8ac914b228bc572869712a90bbe1778ac912a110ee4568aaf06d50dde4f2837685df254447188db0eee1dd421d8a590eee28dc3ba85dd05dd10ee4ac88af0cc50bbe4a8843b11c628443f8865b15be309423389550fb2124c27081db081605e42328bb10b160bba32dc9510eea1ddc50888e30fe2255434284931256268c20546559906322c53945258eb6149433546518622))))) (q (q (q (ReplayFast.packedGroup 6 0x32e06580ef09261fc433a89ef06261b0448684b51432204420c851b04d62fd426884ad0e2a09fc42a41d18cea114444c854b11fa20445c187db072e073e2fa818d090213b20c8c01512a21144070c89910322e0a00ac50115de03d45b98b7b095e19fc5e0895709fe13ac28c89eb0d1e1a4c6b18cfb03da117400a864d0ca62f940c483bd040226e41c0844b12c6320c22884570c921d9c070867509261fc4014804881c3256c65f85330522147c4918d8d0412256c4b1844b0cea085c4ad80790d360b740e8806305fe285c12382ab054e1fec0ab8587021216540f8819501c2073c0c84217899e2d8c0c5850b0ff21fb450b841f0ff6055c2148111085e160c1358a3704e21b4c325887f10cd08265af8b9b18262f240d68adb0316142c3c98627083e30ec63c8655172e331c3c88ce10f8a2afc42a83f314a6303c559887d0b36091448783fe84030054326867507e106b64ad82911b1a14cc65f89630c92320c03c83811372358c67d82b305ba31bc59d8b970f22070437a8bab0d5e303463b829b198e33843e28abf07e6294c6078ab310fa166c2228bd317aa266c0d6863106fa1b2a0e0c617063a0db20c8c191041105065d5894b0db904de1bf83c281971fc409b401596e6002c2808aef01ea2dec25783a70e6e19fc5e0895709d614644f58d6319f607b422e844b1a9205044ad8cbf0a66032c4dc81c116be2e6c6098bc90522080456d818b0d06069c1e983f903ae147c1af80cb03820804275867513d62d8c17f895703da11740a0895b07021a6c16c801514ca085c1a387cc86bf31bc63b862f08721e444b18c8308ae19246458c1b07490c8e6aa8d5710f614c4440835e84032dcc2808aef03822d7c5cd81ed12ae117406589eb09d6112c0a0895b01ea2dec257867f1782080432482b3064628a40b58079159d0c8e65f8c8301f21d9c28f895b0a662f941de8c6f16762e5c3c88451052236344dc8d491ac633ec22e83230dea2eac10f8c0d18ee0a6c6638ce10f8a2afc1f98225181e2acc43e859b088a2f4c5ea899b035a18c41be8b8a8647256c1488d8d0aba0eb41d08322874b363465f895b198e33843e28abf07e60894396860886fb057c1d242b387020f0a148c3190e561b1a0e0c1ed12ae1174065869b13d613ac0a0895b09fe1a3c349867505660a444f584eb12ae07b422e81410566032c4ad84ff0d1e1a4c100825112b60b7433a845d0382121c0314291899e2d8c0c587f905fe285c12387fb0c3e055c0e08109004a2b743944251945205ac038817d0f8d0706224858f04a20b5c20f8821146e0a44369875d0eb60704238429184a20b5c221841f104228dc36981c1174a13841d282678ff6285a100c3a30c2616fc34e891283831fdc3f6864b04ce1a42065c50113d613ac4ab81ed08ba112c0a08951056636345b98aef16ba2e6c221895b197e352400580f516f612bc1d387370cfe1a3c3498d630cea258c641845108ae192406584430cea09141bf83c304361ccc48784cf03161ec401287010e26208441182011749032e63787410ece147c25e86a904a609544ad89570a6632fc5e089eb19f607b433a8bab176a1b9c5e48b3b172e1e441be864f135a065408480af12b60b7452a81c101960a4425146a9899e062c28587f70fda107c3488893114604a40ff826a897b258c324895b12ae14cc07a867f178214646b18cfb0cea157445683a1072a0c8c56d84cf09422d8c0c5850b0a7a1fe42528a170dce2f2401282950d5209444cd86b286fb363465f895b17ca094436e8c771916306c6638ce10f8a2afc1f982251566166c254846909790c8e4ad85331ac633ec16e8a290c8a25c45f282f3015202b405f83bd0d32128c1b68bab052a0df45da8aad17921aa2159c95b063213dc1e582b30e56258c00081851042121c0c586a103e225c410a80bf0509050633a84930fe200a45b1813712a203bc223838102821cc447f8af514b607820a0c9510702255c19186c711fe09540a086948e671ccc207895a8e67091451a86d10d3d1cc652c8c568a8b110c2a289be8e5f151451b472b92020aca385c77718ad1b9e5e08bc912ae2b2c1e980350dc32eac60646dd8d5e00d459544c392b632fc26146db8f3622221f8c3f112a11b3e12282d90fbd0fc62a583f08d8f0c644ef46b9822e045409b46b58a96013a354ccd3197e31bc303851f0f1e35246418b3b172e337c6798abf07e60894559859b1836322c63b8b2b17ca00940a843cf879e165201bc45708a200da316c54915d5186608a84de8bcf20444de4037891a121c42a8883006e2baa2e2cc051ac614b22afc8150abd16c624382e28adf038c07380eb81d615fa273c8551075108637886b48833171400388f085032b6c28c83be84bb0c945f7422197921aba08fccdf0f2233cc3778abf023d087e5f2895312a226e41858c1312061aba103c41912b503264a883810191062e33a818a82df0e8c1b54149849a25ea09bc6750291035e4ae84208157226c63a408592aa17fc042408d801e202c076402d85fe00b44d38460805f111401a8626800300bc4ab808d0972000419783190156035c4ad862d0226255206bc81f0da6033400384e6815702ac367895a81571bc44ab8001065e18b444d8319064a02340b884b90d6e207c36986a911b623244698c3f112a04dc0558001064a) (q (ReplayFast.packedGroup 6 0x3be4ab8cbf0c92256c004845712a2061c6418b7300162d745368adb03de174439b840f18de14640538aef0a7a2da43a087670a3e33ec6b18d8d0a660fec2bc840512a215e4577895b081e061c6418cfb16e6358c299865d197e19240058b5d14da2b6c0f785d10e6e31bc28c853d16d21d043b3851f035225440b885ff1b1a19d42f388990a9603bc488842719a61b9c3c78b3b172e337c6798abf07e6294c559859b1836322c63b81a7170a17cc4dd85f912ca2692202cbe5077a2cec5cb8791080a254428c8b5d15b607bc29e81a9006a2eac2b4440598ee322c60d8cc719c233cc4088abf07e6294c55983a50b350fee33a83f08753226408943a588d203da053c4ef05fa029c2674239848a292203ec4ab00f9061e17c824d0589002625c800912ad02f637a8a70814f1fe416540098bfe20441d4845113ba115c053818712b6005433a88fd080e02f433a88d5074a223c5018895157229dc1cb885504e22bac36684050a860004004826b090e0b8c11c8c22817b199c1d780bc852f12340ac82e2817b11444ee84570cea000414b88cf11b602f424380a10906293c2c08af707f61562203c45108ae19d429284ef0bc2142c1d2818b10aa280c5758ab90a861074138826b146e0d6c36484cd0f522a421d4c451030e19d44a888990a9623f40ce852f106d09762be86ae8377121c46640a78cea061c1f4895b002a11743a587390e8e1d0c3a483a3049a19a422b85870852029c1b58b43047e205c0ce81470d6e17f44ed8407123e281c12e83a90b61061e4ad80150cea0c6455384f7030606140c383af0cce06ec46180010522254405088ae885f247c5a1891c885319d44a884431132152c213810506d210a435e887111fa20ba214c67511ae2e02208cd63042230f40a84407849a08440a4840681d7038c075435f915a280447387c685bf19d41af425d90e6038c36b80150cea11743a584b90746093420882df04ba2d0c1d781fd0d6e2a0212ec0e7086a0972208c3a3049a0daa1d2c19d02ce123448e439781d21aaa1bec45d0222055a1afc8af0d690d6607180e712390d46564826a868f17ec5fc41179782045a190c53d1466304a159caef0202146458480f50cfe05044dc895116ba14f4373419f8cfe06241de819e853717bc1b7429788ae114400088fd119e2a041358a4f032609fe0ac85f4848f09ec490827084431b4c457421f83ce00840e341419826050200ac0150bfd085e2fd82790821084e609814102a10846126816e8413306c32842078cea248c47c839684031fb43ad872683a3254422186750dea0db44ca889b0ff20b74094872e839f256c3b8820683231fb4276414197822f2437083d2806b2cac01a86ae826b2f040a08956823331dc10041179826088208ac1170c31041608c81150b3103be47e8a7481970c841084037849a0d0a00acb7303da117434985010d1e27ac27584ff09fa2bbc4ab8bc101ea2dec257867f002a00dc3298be503120ef40658cbf01de26e42258d49020a005401b864d09fe1a3c34986750a96013c08c80f8820b2d7c5cd8c1317921abc0eb851f197e358c67d86751246030c6378c770402041412683a313b60a5c0814105902223f42d68d3b1906114422b86491916306c2618d8d11b6000449f826b0a862bac0e7885482072d0c15140c3870e1ccc61e8451008a044c38f872109b901164ad82d9008a02fc06080a90186013408281350ff6084a07cc8990a9619d449188fd10222e0c0e787da81df00dc326867507e1032e01b8675009219d4242403796e606444dc89570a32140457786930d1e27ac27584ff002a07b422e844b03a22d7c5e080cb15b6069c07a8b7b095e19fc5cd8c1317921a0c1e9800b074e1cdc1fc81d701de32fc28f895b0a6616b46a48d3b19f600dc00188110e6631bc5d58c7704021e4437787a116e626e456d81a718de31dc33a8b630896352469d88fd01f218ac5ea85c90c220824575403783da255c22e844b1a9200542d68d3b19f62dcc0c889b90a32140457786930d1e27ac27584ff03a22d7c5e080cb15b6069c07a8b7b095e19fc5cd8c1317921a0c1e9800b074e1cdc1fc81d701de32fc28f895b0a662f943138c7904021e4437787a10cea11240818d6303162d8c07c8ae1042e23f4122838715c222ec0008a81006d085e32a83a4841321b44b288ca81f323f465f895b0b5a358c5c88cc719c21f1455f8a9b1a9a356c3198553035630142968d591a9634f4559859b091e245c53e887d0f7609341ac8929052e232c1a840ef8cea124c5b140cb83221a3c4f584eb09fe13f44ab80150196256c12881ed12ae11742258015102223f44f584eb0d261a3c27f84fd03a2140457780f516e62dec257867f16be2e6c065895b13b619246418533197e34ec6b18cfb17ca087c07c83bd03ae30ec28f8b970f221bbc07781ed12ae11742258d49002a16b469d8cfb0d261a3c4f584eb09fe13f42808aef01ea2dcc5bd84af0cfe06440e88b5f1736032c65f80f917ca0ef410f81d70a3e256c29989db0c92320c61d8b970f221bbc3d086750892204447e845708a2358c3d1800118de31dc6458c1b198e33843e28abf153635346ad86330aa606ac602852d1ab2352c69e8ab30b3612a448b86d704d62a040c985570f3a14ba077cd8d05d203bc4b042018c5e10e2077ccd312f9) (ReplayFast.packedGroup 6 0x9a0ffc7e1128a19020d6c649172d065e19d8c7483270e6c188859282d32ffc0f7415986d62d0c2ae8817033904de3028ab28217256c65f8533169903e635f8aa281e70a6c1b640ef87360c9428740d59572215420e891d02162cb45c640c38ce622642a580a6817f0f741e040b391360af2058c8a70f8d029e575820f0a5d01f622e88ad029d019623d8270809712e400a85ff00fa1fc435c895700ca012a03ec4b912b600242ff856d057a226c03e83250ada1cac4ab407d91fa255c00488110cea27ec0ce801512021a3422889dd052e09c2004c4b9001101ee48b8b14801300244ab402990aa002a004c0090926005433a80290bfe00243f886b9002a019402540298bfe23fc50c84570052012433687310326102a014c5ff00121fc4249802909ca178c1a8404b95e6254448686c10fe2124c33a80071022146c02485b30cce0c4c11d825100950196249867506322d0447f85ff03b601944a8859305220f9400340658fe2110c0328b81132e1aec233820a8017205425640098972255c053807b00fa26e45b9800b08a2277422b8675002a00242ff895b1ac636342998cbf0bc22bbc07a8b7b171e174439b8cfb13b609445f28667075e02c40b885ff01f216242c785150baa05645c140b196be2e6c6098b69077a05a41fc8cd30162054420883870089029e03d807d16e611444ee8457002a11744ab817112b609445f289b90bc22bbc07a8b7b171e17445d58a61077a32fc32489631906002c39b813718de11f43b3851f176a02fc5af8b9b0afa2f040d6407b92ae002422b807b102223f4228811314062ae41cb885515d6150c06b8cd319f634ec56d840d00fa26e45b98b7b171e17440538b5f0352304c5b4800b0e6e277428c8d630c9236344ad8533197e02c40018be5077a0fe40598adb081a01f44dc8b7316f62e3c2e880a716be06a46098b6900161cdc4ee895b197e00246c68d6300f6115c40888fd08a2044c5018ab9072e2154575854301ae334c058800317ca0ef41fc8cfb04e21b3420e84cd0a6613bc17e80c30542054412c82290a562df2059caef0f26075c28f878f0dde258455f8cf319be2e5c08c8c3b18de2b8464140b199f626e42998187081e31bc3a0814102a101ee4ab801512b619d4004896319062b6c206807d13722dcc5bd8b8f0ba2029c5af81a918262da4005873708a2277422b85191ac619246c68533197e01ec00185bb17ca0ef467d83f90ece147c07780790702117427780b1016603543518b630d3204241b681570582099a077caef0f2630ec5cb8791005631bc63b8c8b1836331c67081fe80f700544ad8675001217fc4b18c8315b6103403e89b916e62dec5c785d1014e2d7c0d48c1316d2002c39b845113ba115c28c8d630c9236342998cbf08ba33ec2078c6f0e821d9c28f807b197e192400a895b0cea00242ff896319062dcc0058adb081a01f44dc8b7b171e174439b80a716be06a46098b69081e31bc3a087670a3e33ec03c845108ae358c6c6853309de0bf40c5850b058a0b2c12a87f9032e13bc5b182ff01de11bc079419797ca0ebc1de8b3b172e1e445d5857d0d5e31dc6458c1b198e33846798855157e0fcc5298ab30b361b5c06b81970aad01ee577814116762e5c3c8827f197e002c20689b916f62e3c2e887370352304c5b487410ece147c0a08b3b172e1e4457785ff1b1a19d40f38bab097e31dc6458c1b198e338467988fd10220a5c55f885507e6294c559859b01ae11341ff88ad00f509fe5f283af0f2631dc6458c1b198e33840ff402b8702256c10d880f06660cdc53284e30f9a00ac5a3803f0d3107fe6798abf07e6294c559859b02d3245c49b80d7032e293a079c9ad02121592077c4ef16c6136417f844708de2c7a053c957002a256c33a80090bfe11441d48963190601f403c845719f62dcc0058adb081a26e45bd8b8f0ba21cdc0b889dd0a32358c3248d8d0a6632fc05380030b762f943338579124603bc33a845d09de035435184cf16c604243fc826702ad03be577840106422da41de83f90ece147c47e881107f631bc59d8b970f22035c6698cdf19e62afc1f98a531566166c60d8c8b022e31da053c01508a2115c0b889dd014e02fa06bc811074902fe44c82070a96204447e85ff0cea0a5c0318585090e009e41d86bd0d6e091c013407d88a227744ad85ff002a19d44a880ef05ba0fd407989570cea0054004845712a203bc09b8c6f12b60b7403b8b7300162d7453683f515de04042e887371736276c6418cfb13ba358c3248d8d0a6632fc03e80030b7602fc5f28579052611f45d582a90ece2ed453081690a3e0ef42be8b3b006a2e5c63b87911916306c6638ce119e62afc1f98a531566166c36b84690952245c20f826b01ae148203ec675002a17fc4a880ef026e256c16e83f5088611444ee89710dea23f444c829700fa11fa079c8fd1132152c13f8b8281df03cc4ab8951002a11441d4867501de16ec2bc89dd12c6110c22b845d09de02c405984cf0316142c4728699083e28dc135835f0da619f40ff40f38cea17fc00a89dd01de000c333892308a225441d4817111fa204444c854b084e0fec20289510886039c23d85ed0bd603cc20387ed09a1101e2648496880b0e5c13885850d7a20ea1fdc54b1132110c4ad821b101e0ccc53287b105fe148c4fb871b1075))) (q (q (ReplayFast.packedGroup 6 0x4d454d80ef1b1a358c1b88a2d102e2acc1668a50826b334c43e8b55156613ec6b183971459032e2a588fd0cea22641ed8129144d00f63fc82d90de224ca015c0cb097200ac0ad80cb007a04d401584b91246249433a880f102e23f41fd415b8a9623f440883a90faa287a015cadb081a162c0658245026a256c5248aef050205a42e887370a322b846418533197e358c6a48cfb17ca334c4a88b5f13722c2429e8b69077a0fe40ad80cb026a256c4a8802b081d056e69d85ad1782045c0eb8c3b035a147c66f878f19e61bbc55f87a1153635346ad86330aa60f5c602852d1ab2352c69e8ab314a209b43138b72826b1a5c01e83ae820713b40fe403d819600242ff867509721f24333895703da040c4ad81350012032c2ff84b90f9219d4333803d16820b5c4b181910d2619d440888fd0bce152c44c8911040e12c42118bcd09e220ec38d84ce807b032c00485ff09721f2433a866712ae040c4ad8533197e2f9456d840d16e62dec0b4867f077a06240f68bc10a3233ec669895116be26e40d4811703ae147c3c7803d047a337c6798abf07e6056c1228a4882b72bbc3138c7901a504d640888fd008e04d43208043075104d61af80eb05b2255c25c824512a20e1c13482cf121e201c50285090e0a0a8a021c71b143d00f64ad821b0086098c134860f102200f2081c5ff097219d424988ff0fe224d434b813515161a7c5ca822f12a20dfc38c870709e21a5420f842302b6057c2c882f90206172a0c8c6f10e021512081c7f1092619d45458b95023a1c745a3827d1671032e0048cfb15b62f9463780cb1a76204447e84b906be03ac2da8191124a358c081841d03a2088422188990d4e1f6c1d482a30b7a21b443784730be22592110c95b0a6632fc64185ad1a921034669895116be26e40f7867f03120ef43b38b3b0a3e2e5c3c78cdf0dde33cc3d08abf153635346ad86330aa60f5c602852d1ab2352c69e8ab314a2019c63b811703522dca0c8c4b90196204463785ff19f619d45f287c90cce1a4c09a822111321f6c1038191054508864ad8adb081a2dcc5bd8169031219fc1de860712ae23f42ff8047097219d442985ad1a763524669895116be26e40d4811718ee18bc2d4833d0dde1e84134806706a2294455f8ab3153634f46a68d4b1ab6356431f855307ae30146b1852c83a312e433a892f009104d625c88fd102217fc3f886c10626106434f851b0ae9032e5e0895718de00242ff8cfb15b6103433a8be519a60a6c25c85190d2e2dcc4ad8cbf1ac62dec29981690cfe06241de86070a3e1e3c110830d04420a6c34b895b0a66334c65f8be515b610345b98b7b02d20624637867f077a181c28f878f1ac60d7c25c84431782255c0048cfb074a320c3248b3b172e337c6798abf07e6032c4ad853319a6192465f8b9719be33cc55f82fd124624946b18c6f07020a4403c8d8d03a2294c37a8ab3175629445da8067179231dc5958bd5052e1724212842309ea1ff444c859f12dd032e5ae80cb035236345298ab314a2019c09a8c76861b2bbc2008321179200d463b811919be33cc55f83f301a6258c0338a2f14a22acc5298d8d0632230c000872b06da226c094826b090e27dc30e8b3d0d9a097c1b540d39ac6256c67d829112c6363403380d284430a6c34b895b0a66334c65f8be515b610345b98b7b02d20624637867f077a181c28f878f1ac60d7c28c84b91782255c6a485ff19f619d43e4830d0d260c8c4b18c830c922cec5cb8cdf19e62afc1f987a107c217fc4b184b9061a1a4c33a84490f920b5c34b895b00120bf427985030442062c26786f50b1a107c3fb87ed084600041ee43e195de10041908bc9006a31dc0338a51156613ec5298d4d1b1a1694148840317562d743718551005e21f21eec75d0d2109a617c861f04c6302a065c443001219d418c88d90e56032c13484988537255c6378cfb15b610345f28cd312a22d7c4dc81ef0cfe06241de86071ac6258c641864916761b7c14d83af12b632fc2998291172e1e3c6c68cdf19e62afc1f98a531566294460d8c8b18ee045c0d48b72853719245f28adb081a07bc0c48c6f0cfe0ef43038c8316761b7c6b1895719a62dcc0d4811718ee0cf46458c1b06a22afc1f9829b0bfe12e433a866711fe1fc449a8a19045e0784135429b92b629441488ab305350ebe33a8048856f0fb415b4221932a157425086a1115a13d4243822108b10e961d1824d0ab907461628b3f06d9040e1d1824d0cd2040a065c2fd08860c6433a8a710196135c000848703a20f8413542cd892612e433a835f0fe2271426b8721121a2ef442a82cc8197032c0a48b7c872f15b46c6417982f204ba1afc4b901ce0e5a1a8ccd306a1093e17c824f16690d463d9833b19bd0cf666987970f1e337c2998cbd02310cee31c833d0ca1047e0eb823d0a3e047a19acbcd18a909965e98bd5052e18c462341b185c206c212bc2fd15b108f66418c3b0359010e11e804304ca0b6410d837f04ad0cce25c82b086131d4c435886103a629da177c7af18d9036e06d86ac84db31e46458a72802f005c13642c194d621f214dcd8d14a50a4e14981a6852f2f541778bd285272c2c184427f852a099a0ffc95b05ba1f8414981fe84cf2954054816484b30c44407423b866a0ccc4c740f7902203da013c8111132018c40c814510aa) (ReplayFast.packedGroup 6 0x2f3422c407792a200ac3608045102223f44ab801707de0e6c2ff8419108e217442b883303fa150c44d837305ce0ca4193834f00e6093c13984570492201c22c404592a2064c00bc02b002e011451a82e1048a02b405488e500ee256c57082cf100e0024046c8110c821c3c37e842280ef00ac00b8045146a02b405488e515e50116015801712a20e1c03b8c3d008a28d203bc017005601dc2628a3480ef01dc33a804880ef005c0158951048a01dc40886c10a3623f455c8cfb1a7616b45af8a6d1372025c6a485ff17ca334c18587c9083217445308911122a06c41de860d15de0d544b485c7011a00ac00b824513b1023623187fd011e363419f8d6316e62e6c08b811f197a1e0c06085bd0cd501de00b802b12a20e1c1e1401780ee256c00b802b011a178457780f50b5a19246418533197e358c6378d4917ca334c5b98b7b095e033c03b895b0a66334c65f808d0c92320c5f28c6f12ae00ac2f08aef01ea162c00b8b7316f612bc1d3873708fa1d9c28f878f102207fc15482af01820c046b18cfb014636345d58bb514c20ef40b48cdf19e62afc1f98a53156629440338c7716562f045e440cf9a7633ec00480cf02e223f4408854b15d6226410385230886256c16e87e10c821b14142886f10da2efc0ff82af018219cc2ff80e1079a2b0c3af84d30be2102461740cf9b1a067a064c8fd0bfe0ec429784251076248c384835481831b343ac835a8147256c16e831907962a9c3958185059e31cc4048215051e260a046c9db005501de00b88990d82314a023c67309261fc44f7894080831b3412f401798de00ac5f28cd312a22d7c4dc8a6d0b16358c2d68041002e256c09a8aef0202174439b847d008e2e6c5b940479a9234ec67d895b0a6632fc4ed8c830c921d9c28f878f0dde1e846378c1316d20ef40b48cdf19e62afc54d8d4d1ab618cc2a983d7180a14b46ac8d4b1a7a2acc528806718ee2eac12e4017802e19d4024404199f62d7c536858b12a226e4637895700562f946698963190619245d580a50e6e11f43b38047002e0102023c95b197e14cc09a851f0f1e2bbc0808bb514c20ef40b48cdf19e62afc1f980d318ee09745cd8b72808319d402440178b5a352400b8d3b19f601044ad853319a6011c65f8be516be29b418589510cfe0ef40b48cdf19e62afc54d8d4d1ab631bc2c585d10e6e11f43248c830ece147c3c786ef0f4200ac16e83f515de26e45b98b9b022e31dc0338a51156634f46a58d590c7e154c0d58c051ac614b2028c32f0119011e4ed802a802f01044ad802b05ba0fd45778533197e2f946378b5f14da162c18585d10e6e11f467d8951137235244ab8cd3002e03746418d8d0c921d9c33f8d630a3e0ef43c7816919be33cc55f83f3044a2acc528806718ee045c5cd8b72808312e403b86c11022010428d8d3b17ca31bc5af8a6d0b1617fc18585d10e6e11f433f83bd0c0e23f420c89151222255c02385ad19f625444dc8d4900561f24306835508c625a43fe8d63011e363430a811716e62e6c57781f30112028c17e8675092627bc028829f14aa09f41da408f8d82204401580110096023c2118b2d03f901de4ed802a808312e401585ff11fa037c03b8c570082358c3248be518de2d7c536858b0616174439b847d0cfe0ef43038c8316761b7c6c68cfb12a226e46a48cd30f922dcc067811718ee0cf40338351157e0fcc1128ab319de336c66380c1197901060648ce9136e0ad454287810082152458140c180ee315c2ff88fd1022106448a89110f0e0d54231802b05ba01dc3858951070217fc0048af5018222ac21181e1146d037e4ed802a819f25441c08b5f019d03764ad829112a1033e5cd8aef019e0fd203bc9510056001c00885930409014604480df00a2028c17e80dc802f256c4a880c905ba01dc00b861e82d331bc641864913c5057e1cc82f9049a0eac16840cf95ea033a0adc645140228120a7cc7700cd04d6051860081df117422540db8e121c440fe40ab815622b462140ab8d8224345a1815913261bb2019c10118262e6c5b9402b8056256c34b802b12b623fc3f880330d820ce2019c02b12b623fc24985ff0cea24d432f804903c100ae06d802b090e018a00ec033003900ae06d802b0cea03bc06d835f005609640c9839b0aba02ac37a8129145e09ac20f88fd0d6e152c20d84e681df032c47e854b01de1fd435a81ed02c6052c4ab40ef913215e42bd8a2681b700ac4ab810f07de25444dc8533073633ec33a8adb17ca036c0c981a118de04d4015839b01b625440d08c6f0326255c47e835f021e26e429984b90bfe33ec33a8adb17ca1bd412680ef1b1a236405982bd13f60e141bd841d034a1e7c0a387f90d8a1af4511861c826b0eb41b7856d070a3634077879f045903be69d8cd30c922d7c0f7840d031219fc1de860719062cec36f878f0dde358c5b98049035232fc08b8b9718ee337c0338cf314a219c206dc95112ae2f9456d840d16be07bc33f83bd0056043c1f78189178226e42998519073633ec669833316e6041c0a7892704d206a406d8c83022e2bbc32487671876189c36f8c790caa1e3c1a88abf07e603bc015895707de0ccc134810f073633ec669824504aa094c43e8b55156613ec09a8193005504d66b18a2d1b1a0c9415e880b082a048c3e340ef81de064c01540ef9a76)) (q (ReplayFast.packedGroup 6 0x108c6b1880711561ff436a82d305b6287c15185d90afe215444a888f088e0014575862914f203340b087e500fe2bba020c2c5094a287c151857f00822d0a047c241030d00b600b895112ae09440048675097217fc0138025138e0c6c18e82ad02e2023c329809712a2079c37a82550f8e26b40438add038e0bfc0e68b630a2a145c0168b630a2e14543ae875908621872016c423100e22ac36a82d304de00b4099829f088e1d4c0b088a308621a5204bc2c5058e243c2ae880705e60bec16d8459116e1b64215859514fe072419b8138811f2d7c00b895112ae094456d81ef004a2eac5da8027097200242078bc117920d7c15685190c92320c536858b0ba21cdc6378a610e821d9c4e38cfb0a6617fc669808f002e255c0128027081e19d40b8831d0bfe1bd43e38add05fe2bdc3b28096811f0b1448784a5100e0bf422c8a1f15de0acc58486cd0d162cec1388aa30dbe30b43c78c7700ce0d4455f83f301a623fc13c403d92a2009c00b832f065a0edc55d803d0fa2255a01ec017004e0cbc1968abb011e0c6402583b712a212e44ab81e702e20d7c0e380eb039a072420e803d100e22ac36187c7010e16bc13786b0807b108c37a845f01be0a8c1418895111e1c0c01e40df858a0bec17983ad12cd037637a8422819b1464641864916be29b42c58adb03de174439b8c6f16d21d043b38951137216b469d8d49175615a45b98acb097e1852040c8550c5a1072022cb670845009e04085ff004e2b144ad4027804e091400b82d90866000c2074027808a020447e8027019603340504045802e011406e825112ad0376040895b10350116040889911fa17fc2a58673004e204457886b701ba0844022895681bb04a406583eb090e062c0bc8622819f0b6421980028193226c1b9408192a20bb440888fd12a2009c00b895704220114057816b04a205fc0be895b0f8e1b0450c82c70ff2020459686f3189a115429487771741020616387f9004e23f4408895b0d822ae40ad84910bae063409e4045902223f425c802706be03ac0228b2d033a0a8c2de86f903163132022c02706be03ac022867502e2204447e85ff002e12e404080c9100e1ff43fb8a7104aa094c4d686d5155e03b453d854d09962bac2f48871158607ec27640c98336069450180d4815b1bd416240a984a60d8a047c241002502062b9835f022603ac36d403d94361372013c02712b6243401e8017004a020432e86590c86255c408808f12a2152c44c896b0b410206013895b121a17fc40884190102005c4ab803d004a023a040c9510ce6152c34083db108a156c0404027804e005c4ab803d0cba190c12883f0804f005c4ab84f711fa17fc01e8025067e2954128897112a228bc37a86730a962d44013403d897201dc01e80170cea009425289df12a22264221880f09ae125424386b7119901de4ad87eb126a17ec52c403d92ae005c27b88fd0bfe0ab40f38675004a1bd412280a912a20fc42a588990886197410384270402179c48889150b3a052c004807705961fe401e81bb09ad02a6122825304aa26b437a8b590f8e16bc17f81db15ee2d9c04bc82b105a051a047c7d11602277a040c8ff14322c141354077900e0bf443b8463084501d64ad821510120a3c1464045802e079c0778008806723fc56484930cbd00ae0fa80fc802f00cc2a58673102223f400b85ff008a0f6c03b802b002e00cc40d82dd0fc201d4339854b008a0f6c40888fd032e190457586b7108e212c42688410ab609ac0408687141e0382040c827028a018a03bc95b14321a04426855b091609aa03ac9db0055011601988990a96204447e80170736255c0158045124a248c2d38af30c822bac4ad86c50d6e21343f0813505ba0a2c2ad82a70ff60aac260814b0b0e07b40f181f508ba31542db88ab07560dca022c5ff008a12e415e85df0256052a022c8110bce211c0c987da806712e403b895b006600ac4a8801705ba0fd4022881111fa255c1f785ff00ea0ca4193834f0756099c0f888ab15ce2d441b387c7010e0a743fd82af062a03042a6857f15d614bc31a8bce80eb00cc67d80451a7601dc4ad853319a632fc4a880170736068401589db0c92320c5f28c6f16be29b42c582dd07ea2bbc08085d10e6e11f43b3851f0f1e1bbc6b18923124a26e440883730ad6226c0ce8bab176a29841de816919be33cc55f8a9b00ea00ac4ab80170dea204447e804b12020654195810d0a9a212c420808f174a19bc3af80c880eb36342aa8ab314a2019c63b825d17362dca019c02b00ee256c16e801702be025c05484b90bfe1f24015801712a201dc4ad815f02e2255c2f08aef073606846378d6316be29b418585d10a6632fc0228d3b1372204447e810f17ca334c1b9856b11360e141bd86f5177e067467d8a61077a05a466f8cf3157e2a6c019884b108221bc5d284630cee0202019c95b0a6632fc5f28b5f14da162c18585d10e6e11f464186490ece147c3c78d3b19f61bbc0198aeb03fa15343628cfb12a2256c16e8b5f17ca2dcc3cf890317360a2c357807518ee1f1c033832b14a2363433240a9864a0eac2f388ab10ba215c22c4097802e255c19980ee810323f44ab8017021e0fbc1cd85ff10a603bc083814b124e10b4177808b01021f941138869100e2d44502850d02e6119203bc0770cea0122047c84b1082) (ReplayFast.packedGroup 6 0x8741384039877e2e3a00bcc6f029d00560018039002a01044ed801680830c642ff8ac6802f005400180170bfe2b1a018c5610d95005e0018031002a00e44ab832d065e0c9448980090082205c48686c115721b5c40086f5002e1d3421188a90ebe1d6c20e8417092212741da85070fde096c06d404192e2196a013c75f010100560138015049a2762013c95b05ba00e4198831b004e09540e0401592b600e400a804100120eac4b8404180622bbc07a858b008226e40018b7316f62e3c2e887370c92005469d86d7190616b44ad82dd197e00e401d80491ac622b45af8b31173631bc6098b690e821d9c28f8047002a00e44ad832d065e07c2023cd8d19f628a41638be507560ef46a4811702d231dc03384c2802b000c018880112b600e44ab80170012012c22b80150972035c49b88fd06ee01aa00bc8010dea15cc36b88170076108c11a88a90eb61d6402386f508461d6c2b9825304aa205c19789010b72244c187808b0a0e21dc00b85110101011e2ff88fd122e15fc174849d018e248c283842504b627b428e404192b60b7401c804700820c6c18e8913058d01060018040809328bc44c854b0dae205c01d804912b60cb419781f08093035c3ed883f07c5011e01c8255004e000c020c9510952032a01cc0390082084436080030ee6243440086d70ee2245c408804705e203542b98b2d1899010610880030dae01240018917007200c437a8041000600c440086f50dae23f44ad803912ae012c25c89010076242c21185930f3623d43ac8bbf120e07b40cc81948083179c49180470972000c40085730dae245c0268009002a0e6c49b8040809b15cc0b8881111fa108c11a875b084a0204459814d018e1a3c4634049940200ec2b58008808f000c36b85a70c8e002401d404181922e0a01ec9250d26199a01dc80108b100e600180390ee6080c466403992a219cc2a583db1132000c01d8957014600e201dc12901ad00e64ad89510ce6152c1ed8003007a2544339854b07b6226400188fd00962bc435b85fd0bd2248401d86f5049a20042b98039084500ee07f836b074600ea01ec0d7102209dc13f81fe80770f4440086d7141a1d3a01cc44f0e1a12aa019c8010ea900c600185e10cb500b621182190ead00a63af842501021234171402784761a62008c01112fd009637a8994802f2414484864a802325442208948801704fc2cc400596e60d5c3138bd317aa0a5c5f886310b69000e00b8027000600140058311064e0ca440b86410d82256c63987c700e2255a005c957004e000c18880050a9619cc47e839b102e005c320889906be110c57586bd147a002c00b8027102e000c18880050736255c3208a3d0d6e23f40b180a105bd002e21384a70bee09c2002c02700060c9418883270736205c00b8951000a002c4ad86c112ae2dd4008864300910046139825500e62d0c5b6400b802e00144a8825112ad001603b8017004e000c25c80050ca6255c0f380ef07de05b41af808f0cea0c44194834f005a03ec3fc82af143e03042bf4005804e000c188801702da0ca425c83250bfe23f440b88ed12ae079c077835f011e19d42ff88fd10ae217401680eb08b21fe45b38807143e02b45c640038052000c4ad8017000a009c40b8adf0022009457988ff0d82254425c895702d605f44ed8171015e05fc3e382c705d62ae40048165100e00c43bb80330cde19dc31b8335029a002c51b80aa8067000c4ad802515e60124001895b002e001456f80270022009447f88170d8200a45798c3f12a2255c0b5817d02fe1f1c4ed80af058e0bac0b282fb02e20b945af8a6d0b162bbc08085d10e6e31bc33f87411372363467d8cbd19a60d545b98d63075a2e6c15c82128063256c5798c570c860122014c017000a000c4ad802515e6254405780a9013e2dd44ab402580060094517895b11fe17fc0198777008d009600b8005004e0c6c4e380af12a2255c5ba803b04aa00c4550814306dd001600280030972256c2498675126a1fc45b18657076a047452c817b00510016001895b0d2e000c4ad895115ea12e401389c7092619d447f85ff102e005c49a87f1172a1dac5458679036a06bc04287d90c3a29640028b57031e1f941198b5b0ac6255c1e385c2800717fc0138817002e000c01288fd001200e4514893d0dea2d440614039811e152c47e84b9075219041af889915d6081c22182a301d61074436886f0df210242114025804e005c18d831d004a255c03887c718e50096013831d138e005c01280030ce617fc40b800912ae0ab4517802d0d421fe417f8487099e2b743e382c5121e201c22c86cd0da616f413588af0a7500b625c81710bfe0b1c12b88ab005a1f1c43b875b0eba1d6456e843105fe1872016c2c711560372001c01700fe005c01688fd12a2255c12881e70972009c40b835f008206dc0de8003100e0adc04b8b5f14da162c00b895112ae094456d81ef0ba21cdc6378519008202d4577853d16d21d0405b81b7011e00b467d803d1b1a12e4299802719a60d9c01c8d63009a1dac65f82b302a1025e2198b3d143e0a8c2bf88551406001439287e5034629fa03fc40f048a033a020c02d002e25444ab825106be002425c804116be005c4a8895704a22b6c0f78bab176a023c1af802d01d610740b888fd001233ec01e8d8d0972009c40b86f506ce)))) (q (q (ReplayFast.packedGroup 6 0x7dc4c389e10c3501a6034807712a225540368956827b1bd43798a37165a04e6500846b08a501b6553869712b501a600f895712aa01dc4a989cd0976254446c88990fb6110c342854b0b3208dc52580670c82233c46e88c312b201a402f806d00ca055443787f70df2029c204857280ef255c00f88dd11b6230c4ac8955027213dc03b4139827a25540338957028e056a03bc38112b60c5c35d87f1092601dc2de813909b615340ba415b96922004254895912a6292c4e681e702f21a2403680b9016e05542dc86d7005a082c37a86f3024e28040ad8452828f255c4a9895900be273209ec95512ae04f43248c83169214645778d6300ce14cc6698d3b12b22f9c6378adb081a254c5b981851372292c4e680d5080201b45d585d102ba298412e8767077a31dc00b8cfb167616a419d8351157e051c66d8cc7199232fc43e869716be29aa09ec06712b2077417c813c8273256c18b84930fe21aec09c407792b61fc424984bb13d2269c03b84d481fb123407e409d910e09c435e822280bf02e405b805e81232c2412e407d85b607341c4401f92aa02744a98025003e00f4001404594ee1e6c59689a8807b108446640258952000a00fc955013a00f44a9800300fa002436b801f0ade0c64323803a803f00f403e8955013a254c00189170dae12e400486751022009418c83810b26191c105890b13520c241ff87ff083a081c00f402580fa00f404e895512a6000c2ff88fd14fa1dec40884b9001203940228a0d004a28dc3fc854306aa2bac46585230ffe0242022c955007a02744a9800300fa002425c85ff11fa29f433a87b70089039636b867506be20040aa803b084622b437a80e502b209c203ec95712aa01f407380e3064a254c1f380670cc215243eb8aa880fb255c01e809d12aa254c343810f000619d425c835f1002055401882b100fa108a097c87d02d5040e4ad87f1039d02764ac895512a6255c04e8a4b139a1a2425d856f09ee062204ec95712a625644aa810309ee255401e895312b225dc4ab8a4b0d12273425d8155020601b46a4864919062f9c6378adb081a2dcc06b85d1011e11f43b38aef022614642b88b69077a2cec36f80b9016e16e469d88fd102216b46b18bab17822f24345809318ee005c19d8cfb013a254c56d840d16e6035c57781130a3215c45e4868b0126005c66380c5197e1fc4097409d813a12a40168b2d189a067437d86f9030d062e4a880e701c6293c44c847a8313256c24987f1000e01dc26b41878b7a13720aac759083a16f4498402d8dae20040f3802d174a042421d409d82ca2afc6698533013903164a989b915b610345b980d715de044c28c857117921a2c0498017190631bc6638cc9197e0554002406d817202dc2dc895303ce0e6c0a58afd0046273c036805b079201740ec81d5024e048406288a7155d040e4ac81e712b6124c3f8800711fe08342de8a390ed1019e4ad849300cd03960728b770972287c34786930fee1bfc3f686f9020506164a98adb081a2dcc06b8bab176905ee5d5857c8293334c2998344826b259c2db8134827b093417a813d03d6093405f85b70726259c09ac2db039a2c7201ec9530746255c126895502f2052401e813512522d0c40b832d18822aec0ce835f0586287c2bf403d92a605e41d1824d12b219d41af85ff12c60dac3e4803d1686205c1d982070ade06745c185bd087e287c3d887ed0d8a040a05fc3c5017d05e625d84b9139905ce25c800913cd05ae37284b282cb14cc31e41618a661e420afc5390349051e2d68d49169e356c3c88ab50dde028c0a3406792b6001c033415b86fa11620aac10116bd054614b8526829f14645778adb176a03544a9414793e634f40a3413d865a0cbc55d813c80cb254444c84430aee271424a88550d7a01942b1412f9022254444c84430aee13644e2849510aa1af42de854708f622fc097414d8bee04fa0a3cd490b5a270a0a2cadb15de044c345402b874200aa038c95b00e20a5409d413f8a261144566413d849a0b1209dc2d9059d04e649c8270826b0e8c18c836a813b336c04e4133849a1e32098c0a5011d04a636282ff0f2a0a1a08fc0b506060b1208dc3030d460b12089cadb0d4903fe1368cc6814334f405080ff01160f5c523808482031b0444c8c52819334ec06440c39a7e02842d680a3018502b655a8d3d014203fc08080ac821b331c07a41078262137a080c5ad1ab503fe2d6809e81fb14445b140fb848a0d8207ac53301b502ae55f83f30146307c0458d5b01560f5a018c801006103ae6418c6f1676005c07540ef92b205f459040ed84c20552075cc77067a0d44064409d969e356c3198791156a1bbc69e80a31a96027206bc0d703dd03861ca837481bf192431c400b825a002a06ec2ff03b5031e6b180c681b71e4431e80c881af28cc09d40d5820228cc01c40d38f4e030a056c08b0159033e228803a819b02141eb40979a7a025a065cc830c921d9a064c6ef157e031e3d08b4f0187022c6ad80ad87ae02ae3198084815333bc1fe40a389f61e92050c4fb1a9d027e54d87a4812f2a6c6a7408f8b161cda045cd8d0f5902166c686ea81030bfc1ea400d801a26ca03bc9d7035d01ce1bf839e80570fb4015403d807a2562038c29912b5019e32b895a809b07a44ac404b808e159a024c569008f07bc29e40418236) (q (ReplayFast.packedGroup 6 0x35242d6802a80b3352402d404f82aa00ca026c3810006173400486d7121e00ea015cd6319f6258c0644027816a0b12011c8f7112a01ba002c0050046255400189528023000c4a94005809e255c0028951004600444a9868d00fa256c0158955001203dc3d480c111fa17fc33a86d70842204417e84b910020d7c01d88ad00ee15bc013815b017a1d52015c953005607cc04482fd049a14ac02c899502361fec53f822907be0a92002cbc118de2b6c206804f16be07bc2e8808f15de14640238b690e82008c25c8b0912a233ec008895316e626e40d3814118ee181c31785a9000a35242d6891700fa256c65f8533023205844aa800901ee179c6b187bf0f6e14143298be50c4e2e44663816501b62afc69d83f302660132002cc6f15de013c5af8adb0a3225444a989b917822dcc0d38c7703de10342e8804716d22c240a0862f011e1d0430385a9004612e467d80110736255432d835f1ac6064c2998d3b00f2320c00b842101be05843778bab000a254c1cd8957147a087c0f3812702420d4c4e588a7010e1f1a002cbe5000a03140b28abf015a1b9465f8935068d01e647e824d0cd220445a18a1f123901de03c85930aba0c743e386a30106037403b407d922e204447d87710a41013e0118953009e000c4aa404f8022008c25c8a2f084211e408089531002226433d844312ae025440889170dae02042af85790a820444628804f02c601f204ac063004502064ad880104d611a424f853f010223a43e585c1055e04a414487f90929018e4aa8063090e00f203ec0ed02ad008e011895480eb110c0a6404d825e0132036c89b121d01760b6856a80b72afc1f9804d983e034a016c5ad0155008e02d802312b2254c4ab81e7038a1a244b18b21097602e405b84a901fa1a6402689510886226402e89170316107401686f50de604e451b405d8592250c1a080b080b7192402d86691906358c3fc89590fe2256c12b851915de14cc65f8cd3004616b467d8be7002231bc56d840d12a62dcc06a81130ba215c40478b6908fa0ef43b381690a3e05844c2895700ba27344a88b5d00da02e405b86990592043c1158341164501b66a480ab15f2005c01a8bab009101764ac8953164202dc05c87f112b61fe403e81df07021a645ac8aaf15762cf41ba82f3079e01d202dc64919a6008c2d68cfb17ce25640088c6f15b610344a98b7301ae06fc2e88aef0226023c28c857108fa2da41de860712ae079c59081c5097602e405b8689143e03f434c896319062cec36f8d63009a25445ae84430a9622640808495084e256c65f86bd0a6605a462f82710f1e26143c98369002e052c57c8d49015501365ac83d88097256c26387ea8047008c408856f12ae016c254804b11fa25644a981e71642071425d868901fa01344a9804b12f101362108155005a1bd43798a370f8628045fa835d0df2287a011c957009a012c4ac895303ce2c8401181c480b7358c4ab804d009625644a989791642292c0bc802310220272011c0b912a625e40f38afd0736052c1b9802300da026c04a805b071a0e3c02e406d8736049c09083750a9e2aba022c649190614645778be718de2b6c206895316e603544dc81130ba22eac01c815d14c2050463b80450ece2cec2d4404b8ade012a033c95902da273201cc03918262f9c357879300da2d72032c16d003d012e00880670166108432d86491906255c026851915de358c40b8cfb11fa34ec5f3895918de2b6c206895316e6292c4e6817901aa044c344816d0ba215c407e81551a92023c5b4804b0b5a245c36b847d077a1d9c59d86df00ca19245f3895913721abc00b863901ea331c0728cbe80cb254403286410a96226437c8a4d020a00ca072c49303962c9a059c06712ae358c40b8959016612ec0b6809c8167255c4e68952813b1924641804d0a322bbc67d801111fa2f9c6378adb081a254c5b98a4b01aa044c34485d10ae203f40478b6908fa0ef43b38b3b0dbe011402586af006a26e44a8404b81aa15c4036895116ba1a9c62f804a80db26e40bd4067849a255c40b88fd0cd2007c25d8953143e292c1d18689085d011669d8d490b5a03aa00fc2f9049a0b12008c04500222554033801f0bfe230c4ab8aa704f2256a022c9550ade004603389550022011433a895709722a9c028c95b0206124c3f8811c808b000c4a9402581b203a45b2401192aa007c033895700da230c49289ff11b2248c02884b901e219d44a9809d0022254c0f9865b017e273c15e839b0ada00940fc814b0792094c01e82f714fe048c35182ca80230024022819d002219d406c848d02cd0046008899514021fe40bb83fe813b255403380e506be20041f3810f01661a1c04e851308a2176a078c325065e0cb407286a312a6108433a800916f201de37a87c716ce09d4041842305fe054c36a8ba709ad0146033801f12aa01b44a984e9049a12e449188d9124a230c33a83a312f6051c1b583b3065a2df40b9835f02b61a3c13887ed09da03c436280768023094c37a895303e610740d289a90846275c45688f50daa25bc3518051021206642a6801081cb1b5c33a880102aa254c004803308b2039437a88171401056e1af8972828f0e8c0ac407787461f02036c95500ce000c4a9406986be00c2033c01f12aa255c03488c311ba2364036895909ee019a036c54915d6) (ReplayFast.packedGroup 6 0x2aea00bc39b06220ee2008c717060a17745f140058036255400b80050306009400889170cea039c07188fd04f6293a011c90f0a6a0db200bc9550036009400889530ade064c0184011804a255400d86750046001400b83b712ae24044a98a010021008e25c80508023004401286d70036255401d80690d0e002200bc0250036254c4aa80f70ef600f400b80090046009c37a802a804f004400d804d12a9008e00d895512a6005c0048011004a03dc48b85e7124a008c40888fd0dae19d400281830052009c37a87b70ea9009e00d895312aa005c0048811004d00ae00880250dae255400d86750972013a013c011004a1b5c4aa801b0cea12e40aa8033007601b40164017806e00140228061004a006c03e8cbf002219246418c6f15b610344a98b7301ae17440478955102203dc3bd803d175629843a087670a3e2ed40c98d3b073626e46b189170bce33ec4ab81590cc6272c293802700562f945af83bd035205a412e8161002e1bbc6638165157e02840b5887d14d62bbc1af802d02bd00de012801b006e2552022c0250036254c4aa856b006f0d7c400806a8063018c4a8402d92aa23f4012801b097212a451b854316da083c37c815a8057254c1cd810f025621e40a5897f1785009e4a981b902fe194c02a8b76804b255400d800312a5006e0028959003606044ab401b803600944aa80050306204403d402592aa006c012869712a100964ac800512ae05fc0be802512b21f1c05a8390804b31bc0088c8317ce2b6c206895316e6035c2e88bab14c20ef459d89b9176a006c0808b5f0352097463b801706a21924047847d0ece1b7c19e8aef0a3229ac43e8cfb026e2afc1f98d63005a02846a485a71a75006e4ac800512ae05fc0be801b0f8e0bf4013401b92aa006c28c8aef197e2f9c4ac8011000a2b6c4ab817d02fe2eac3e38025000a2554008801b12ae25640be817f0f8e26ac0c188fd00560e042ae83bb00a6272c4568abb07fe0e744cc86d7105221c4067824680570044002895512ae32fc3248c8317ce31bc56d840d12b22eac098847d0ece147c0a780a516d20ef40b48d6302fa05fc3e389ab12b634ec5e08cfb12a600ac4ac89cb00ba070c093814a805735242d680c501e900964a88b5d1612012401a8017198e004465f895515b610345d580a516ba07bc53089510a322bbc0238b090dce05a44ad81650c92320c637813108fa1d9c28f81610d0a110c2548005030623f4312889912a62dcc23f848d1ac612ac67d80250aba22b41cd8031027a28dc235831e804b2afc1f98899197e256c69d8b8301422c2c160816a80372564002801b05fa255c0be817f0f8e009a00fc95112a626e45b9851915de2d7c5f38adb175629aa00dccd3197e004456d851900362d7c577895112a626e45f38b730f26005c6638cdb12b614cc5d58a6b10fa1b8c054840d03de1744584857116d20ef40b489850c92320c637808f08fa1d9c28f878f02920fcc6b180c319f6016a00dc95900360bf4002895702fe05f43e380268037256c2998cd3002232fc5f38adb081a00144ab8bab014a2bbc28c895301aa29841de8169130a19246418c6f026211f43b3851f0f1e2dcc2008955003e2d740248035002e331c0a483f30d0a110c0c1854b113223f4312842711c211fc6b181e5083a33ec57c80c300b621f45358bfd00362c2c62f842d17061af450b87f90e45007e4a989571ac600445778adb0a322dcc2008bab01aa2ed45f389b904ba005c4ad853319a632fc20680a514c20ef40b489850c92320c637813108fa1d9c28f878f19f62be400f85ad0326016200fc00512b2204467d895511fa22642a589ab0d0a00440c180a7008a01d40a54011804a2554008869712a10046008802512aa007c49a867509261fc400281830972047448682168023007c4aa8010803f2564002895702fa05fc125801f12a60e8c4ac802b006d007e4ac8957004a1b044aa8005030223fc0bf817d049626ac4a983a30dee187c24987f103062d0c56382f9003e12ec55d893904522e0c434888d05410096012824d000a254c0b783b680af334c2998984805702e402b8abd060e14da012c95312aa00ac33a88fd000a060c4b184b9004a0e8c03c895480570e8c56d840d175604c4052895511fa093465f895b18de25645f3811f08fa2d0c577851901aa29845da83bd0c0e147c0328811010226e44b1815906b216f40158065102200140c1895511fa245c474877912b209344ad811f09520e8c5a189631a76358c04089b90b5a352465f8adb081a2eac0988c6f17ce11f4052851915de035453083bd0c0e147c5da8cfb16e6044c2be86af18ee046407a8cc7172229ac5af84430a961a143ed80a7027e162439f8989107e020c4ab402b99a614cc17c8a710f1e104c01584dd130a110c08c8b5f0121020e4ac824d135605fc04183430172015c55e8537024a126a041c917049a0d640ce85bd05f21efc3db87bb082614341b28860810301942d68d49197e2b6c2068bab026231bc5f3847d014a2564126895b023e146457780d514c20ef4303851f12aa0e8c67d88fd000a060c4a88b5d0a961a14584804916e6358c4b18159124234ec62f86af14d631dc08c84f9021901964ac806512f101561cd87c70b4601541b7407795b62bbc28c855080df2dcc4a985190289016e669810a8057))) (q (q (ReplayFast.packedGroup 6 0xe001800d15c20012001c00d000600144078b33063a2aec2074003801635245e08957001e20444aa88fd0b5a34ec6418001122e001c65f800d15b610345d58131014a001467d824500262bbc28c802514c2252c5b9806f07a600b400188ad00b62d0c4a88b5d177e21e400b400395b610345d58131014a255c0098aef0a3200945308bc11296003c4aa800b1a7633ec03783d3005a2dcc6a488110b5a000436b8c83122e001c65f800d10c211d41ff81d30032003c0058001122e11d456d840d175602940098aef0a3200945308bc1129633ec4a9806f07a635244dc8adb081a2eac09880a515de14640128a61005a2dcc0898001001a001416c824512aa16b469d8c83000e32fc2078b25004200e411e8c3b0006004400f401992a22d7400bc293047a30ec001804517ce179c3298b768007320c02887e302ca00c40014013801a001405a840e8017002c1a5800d00360012005c0131022255447e8005048a0bb44a8854b06da28043e1880300e62efc000891708ea204436b895512a2152c34288fd000a200437e804100162e24246849d0c0611a423685ce80270014122894312a5003e007800d000a0f2c0038001048a01c2007c00d000a03ec05c80b70b72000448b8955001e091425d89531286280423a801190221a1407e8042801f003400280fb017202dc2dc8951048a2c32003c00d004e000448b87710dae0bc40078ac912aa23fc34284930a9620442e78011113a000448b87710dae0bc44aa8685000a091424987c306de17bc0038854801f00340078ae10009003e00089510026245c4aa8005070e0914007895700f6060c3b888ff0a42124c36b8801121e0bc44a98a63139a26440bc868907fe015442a4013800a003412285d306c1000e3778002801b000432d895480071e840094001800a0004570800d12b6254434b89548003255400089590006254a009c03d157e00cc1eb4001801a2d7401f8951000a01fc000800d000a00fc4aa89510176103a000ccbf12aa255c56d80050d9e2c245d581ef1782252c5f38035081a029453083bd047a015c0158c831876014c67d8abf07e6146403b8aef0a66334c0008ab519b60144017844516e206cc22d80170026352403040018002001401b8d49003600a41a48d3b1aaa0062022cadb005e0544222403f801a25444aa869712b500a6002837f048a272a00cc097005100364aa803f000a00344ad8019081e02e405b869905d900fe4ac800312a500a6051805e8033255401485ad1a762eac5e08adb000a00344ad823915de1464012894b081a02945308ae119f614cc65f800119a601fc5f3802b077a318c37780191a921e8401e83d7010a01145a78abf130a08f4049806e805325640018952801b00344aa8005007e00a4006403f92b208e433a85ff126a012a014c2bb000900364aa800d12b2000c4a9400d92a6255c0f38955000623fc2498005070e091461e836f00522ccc18e8abb18d21b444fa89cd007e003423081830286165c1c540298052001412282d9164a14cc00c8d49070e003c4a98c3d17562b6c5778519004a2f044a5840d02620294530895500062f9c1de823f005a320c47f8cd300de024c61d8061130a011c024801e8053001400c8d49048a254c02d823f137233ec4aa869712aa23fc3f886c1067200a201bcc1f0f4e00f41eb80850b5a0112013c005048a009c20780b900b900ce01b80848053000450c86490fe22b6c4aa8aef0a322d7c026840d175602940128a6100062f9c1de8c83187605740eb895912ae079c47f8cd3000a34ec2b785ad00521b0450f85ab00661bbc3d0803d07ae02140228b4f157e2614023804f04ca1c14626405d80ba0012030ccfb157e00141228001004e103c02980b907e61a6469d85ad018d017e01e80450199017634c8ac080b700141c3890e8093320c61d8685047a011c65f844517c603e201bcb4f0089004e02e8005048a0db41b5838305a9001e00282450a2610f45f184d50fe62c92000c00112a6000c4aa400192b2254c000805f00250006030800712a6000465f89570b5a00144ac8245004e103c05c85b900ba04ec17982fb180e14cc56d840d15de146401285d117ce33ec669818107d213dc02d8a4b078234ec4aa8bab16ba0264530802b1612012455683bd18c600d4377823d00ae2afc04f856d1a922d3c022803707ae17146ac89b5156a336c0288445178201da030c00712a6256c000c00100c20cb41978c4112ad0186002824510221f0c47d8ac10d7e31742de895512b21a142498957030205e4310843715fd0176002824506f20382003c00512a2256400385d3081d001e4ad800712a200140d0820480b725640c08c03017e04d2029ccd30a66014a02cc0d91505015608a874f025a041a029c6490065011e64187e3008d010e0028641008615fa005c8e10a5e002c3054051990603fa027cbc116be2f9c2228bab00ed01361fb8025022e069c5f3800316e1011e3248208806314cc01840459ab62f7201ecd63011500de6b186e880671b7c3c740318c761e42007c81706d90036007800c805b0fe4065402b82ba032a014c493097612dc2ee8a0b13ea0afa00bc955000a256400b88fd0a960e6c1dc881103ce1a14122836f00ce2d0c401818310f214bc21e84890bee052a013c0b706c1009606a895280370914118840f0486) (ReplayFast.packedGroup 3 0xdaa006c951000a0e1c12289ca8013006c00c8013000a0dfc000800f1002091436b8953001200344878016803300644a8401b92b600141228a48803300141c380010022003c0b88801122e091436b85e71246254c004805b001a21dc079874f10e617942764017804610743a740138002003c400800512a60024046400d8002200400640118022196c000401192a6001412288b100020014007824500121b5c008805b007500460048005048a0b645748b4112a2003c002808c801f003c32d8000801f2b84002400d8002039c02c400b92a6255c00a80af01de26340bf87c703ce070c06882c6800f255c087834d0039)) (q (ReplayFast.packedGroup 1 0xc4ac40018002000c4ac40018022001403e8000800b00240068001002212a4004895b0cea001412280f70ef2103c457802108ee07b44a9839b000e) (ReplayFast.packedGroup 0 0x12aa254c000800b002a2562000c0010972))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00400a00000404000a000000004000800088400000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00400a00000404000a000000004000800088400000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00400a00000404000a000000004000800088400000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 82, 87, 91, 107, 122, 157, 159, 174, 182, 205, 207, 218, 229, 231, 234, 243] 0x804a00400a00000404000a000000004000800088400000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
