import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x19a324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xda1942682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c22844f899) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161ef)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1da2b45288d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10e1e9)) (.fork (leaf 0x11518f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2d459895) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744888d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda19431845) (leaf 0x120890))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61b43582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1da39452865)) (.fork (leaf 0x2022043f879) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1111f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219422825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6604c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d636c668cb)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2444688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b859)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d452895) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744680d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1a232462889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12581a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19631c61883)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d8d3)) (.fork (leaf 0xe618c29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043e861) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16e2644b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742681d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x10f1d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d89f)) (.fork (leaf 0x103163) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21742a84d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239c53867)) (.fork (leaf 0x19226444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ca33462845)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e891) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba1540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043f841) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1a432825) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239454869)) (.fork (leaf 0x11018f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c434851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744688b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c638a7)) (.fork (leaf 0x15623445883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4e821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1101ef)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d452895) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c821) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043c871) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da394668c5)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c69857)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e434859) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15626c45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4c821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xda19426845)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846c8d1)) (.fork (leaf 0x104a07) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x15226444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63857)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023f460881)) (.fork (leaf 0x1422744c821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1b432863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043f861) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45588d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x10d18f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6704e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1722d4598a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744688b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d1c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16626c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f89d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10f1c5)) (.fork (leaf 0x1ca19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10d1ef)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45683d)) (.fork (leaf 0xe619c31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21a433829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2744680d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1b232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d459893) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043e841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee2dc53897)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10e1dd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1111d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f891) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xee19c31827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4778d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10c163) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc31853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1d432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224447889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459833) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec39833) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043e879) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11218f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52895) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e899) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1111c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0x120810))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61b43584b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3b472865)) (.fork (leaf 0x2022043f87d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de39c53867)) (.fork (leaf 0x13623c45883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x103145) (leaf 0x1121ef)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16228448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10218428821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x10e18d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x106a0b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762b45582b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3946a8c5)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169c1db44e583662d0a271cacf15222c7a270cb4f15962b9c25944dd904e1e6c43a44d590a221645ad44b395862d3a258c4450b1912be3768b3e895725744b082be89531bc459f44a185b20ae224dc5b30b01126648189070575125e2c0849586e60dc415c448f8b321f8a23dcb3f083a01ec072447786760d0415e446d9fd63fea190c3211c59119e1908e2a88cb0c8471444638642389a21fc3211c490bae1758d40887b0bac69f443b85d634f221cc2eb1a7510a61758d3885f30be4699442785f234c2212c2f91a5d107e17c8d2c88330be469543098612345220ac3091a2510461848d10881b0c246874405861234321fac00b1a090fae18a8cb487d30c5465943e5862a32c21efc315195d0f6e17e8c92861b0c3464143d7861a3202187c30f18e90c6e1878c7285e7319418d82f318ad0f3e18d8c5287632cf445343af967a19221d6cb3d0c8d0eae59c863c853b2cdc14e4123966e048a046cb3b0119020659b808087271b1c41f438d86da0ae21c1cb4b0a5a0de6158832c86eb1c943938b5a86cf223c51a89fa86a701345a14329858619d4486866c864f38fc72082b385662d2a190ce210002388a18fc81b103a207c41082bf11ee23ec5ad4317835e2d0a188cc8b191a0c2e3408b44861334241628d0a85f3349c694813f968604fa178cd17170a3462177cd431a8a0bb60bd8b4285d734d41648d3682ab33dc67a8ccf17023342005c00b19ca33ca005c31f02aa0c5465b831319520c4464c830d19120bbc17682f105f20c24175800b1ff23fdc60c400b8016309a175c2eb18690c261848c3e85f30be462642f185e23172176c2ed18d90bbe1858c7a82ab0c5418982fd061a0c3c6658ccd197632d46528ca7193a32546418c75062e0bcc1778c5518ae3144622815518850c5e632831718c10c7e18a831305fa33846718ccf19a20c746638cb5194e324c6458b7719190c766688ccf19722df465d431b863631041608c4286370bbc62243178e022d0218accab058e32b2189c2fd0622325a17ec313062a0bf417982ef18ce31a46308c5518ae3144622815318850c561878c7686270c34642431186220c3c1858c7886230c34643430f98de000c638430d98fa0b0c63f430b85da0bf463542ed85e20bb462d42f185f20bc462542f986120be461e430986120c2c7fb8ff5182d0c2e0058c2486130bac61942fd85da0bcc62c42ed85e20bb462442f185f20bc461d42f985f20bf47fa8ff318290bf60058c2285f30bac61842f385da0bbc62342ed85e20bb461c42f185e20bcc7f98ff118250bce0058c2085e30bac61742ef85da30dc17782f11fde3fb460742f180163072177c2eb18550bb617682ef1fe23fbc60842ef8016307a176cc2d05d72cec614400b966e306a004c009179e002a16ec009179a002a16dc0091796002a16bc0091792002a165c009177a002a003c009173e002a002c00516d6001a164c00516d2001a163c00516ce001a001c00516ca001a000c00116c6000a162c00116c2000a161c00116be000a160c00116ba000a15fcb3d16722d5a15ecb3b166e2d5215dcb39167a2d4a15ccb3716762d4215bc00b166a002215ac00b16660022150cb2700150a6e591800a850f2c8400542839626002a140cb0d001509fe557800a84fb2aac005427b954e002a13ccaa5001509de551800a84eb2794005427393c6002a137c9db001509b6460800684d722fc003425d917a001a118c8b9000d087645b800684371dcc00342138ee2001a108c76f000d08363b5800684131d9c00342078e82000a100c6a5000d07fe34f800683eb1a7400341f18d36001a0f7c697000d079634a800683af19ac00141d58cce000a0e9c661000d06b632f80068353197400341918cb6001a0c7c659000d061632b800682fb195400341718ca6001a0b5c6230005056e310800282b3187c00141578c3a000a0aac61b0005054e30c800282a3001c30b8004829f001c30a8004829b001c30980048297001c30880048293001c3078004828f001c3068004828b000c30580008287000c30380008283000c30280008277000c3018000825f000c3008000825300242fa800a824f00242f9800a824b00242f8800a822b00242f7800a8227179400441118b860022087c5c1001104362a48008821710fc004410988760022083c2cb00090416164800481e30b1c00240e1858a001206dc2c10009036615d800481af0ae400240d585020002069c27d0001034613c8000819b056c00240cb82b20012064c157000903160a98004817b054400240b3829e0012052c14d0009028e08a80008143043c000409f8216000204ec1090001026e08280008133029400240978146001204ac0a1000901ce04f800480e30274002406f81360012036c099000901ae04b800480d301cc000406780e20002031c06f00010186036800080bf01ac000405d80c6001202dc0610009016602f800480af0174002405580b60012029c0590009014602b8004808f0154002404580a60012017c051000900b60178000805700b4000402980560002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4840ae4585969e162c5cc858483eb07d45a040a7858e029a2c4c589169d16062c08b4e8f1f162c5a7478d8fce2d123c4c7e516891e1e3f58b448eff001c43a4775800221fa3b9c2d71561179e16e85e681d303a459f46e98dd22cfa373c6e7167d1dc63758b3e8d4f0b1c353408d8bf60232142c0010509199600186648edf0b1408b4441859611023b6c2c90ee91dae161807481c7038c59f40ed81da2cfa072c0e5167d039e0738b3e81d703ac59f4031858200c20dac1b516850b3600282cc8ed30b240ae454f85ae153a0d8c1b11685019600180648e870b143a14271800e09c2197c32f16951d9e16e8b1e866f0cdc5a5432d865a2d2a3b2cac3169d1d8e0048b288ebb2aec5a747538fc62d123a6cac5169d1d265608b4e8e8f2af45a745838b062d3a387c70f168119b6161866c8e271c4c5a047098e122d02388c71116811c2e3858b408e1b1c345a044d3801217b2266c4cd09a62d623a2c81d0a95104660188e887cb2a2c33189f6861f10441f28cff1a0205545a08ce519d23354187874199721b2c65d43e599ca0f92307cee30c1e3b9239fc2e305d20ae239ec5b9027a0c7239dc9971806267239cc44f05711cde00485d70bd91b6636c8c6287cb0f9467646a98d523efa39ac6a91f790c461888c8e8d3b1a7464f4733968a19f4398cb45103e1f9a29bca7514f2154a294c5370a522d621a1ce9306863a52397cdc91046372a393cb45103a1d443f5472593a22d02382c8eb0c76010c59f47019c0e1b7c70246f59bae37245cd8dca8de700041ab86988de30ac425f41b7836e2d0a377cacf15962d6a27cc69109f11bb629a81650a011b8e466862f11c91b863bc8781057518fe58b863e8dbf21c45a046dd84a20902368c251048218960f481e705710fd6348870887d306440e988e286670ccc5a543db8f061e1415d431d8a76199a18ac2c10c490c4e5a287eb17d61f9a184c75f103a204217ec90d12120aea17cc3c507822d62178ce9306a23a52175c99b180e265a005c2f10dba0bac17c830d1a4a0c241f483db00160bf418983151a0a341c18e83f5197632e467b8cf51916323405f86d1167d0fd66498ca707ea32ec67b8c9d0dea2d021faccb5194632cc6648cdd19ca33ba1edc3db19860fd40aa8cd887d30fd40aa83e919ba33c40058d068dbb0bbc6a742f19ac2357c36e82f11aa11b761868d21084e10f420ac2ef1a990c3620a86dd07ca33c418683e919bd1b7668183e519ca33b21f2c30d19b6336418e830f85e632fa186c2f307b63312179c3e50dba1b7c186830f0db20bca36fc31119211b7634e8ca08db32d2c5a18c61009e317a36bce13000e3852369ce4d000a393a35bce5b11a63972359cf1d086a3c7a355cf91151a3e3a354cfbb0cc63ee2352cfdb05ba3f721f5cfe300123f921f4c3db19920fac34e831319490f6e1f486a506220f6a352c69d19450c466458c8d062201fc59f46a3968a2b4c3ab87e28d4304d40de81b68d3f145c55d469d993617ec64e41b399ea33dc39c8733057d06be46589b50c5a2392052cb43035e02940d9469b969e2b4c3d68ac28d330aac17182848d2f198c559858a8d2b2d143ab8b4515a6216c3f446938fd22d12344ca7d14d91a067b784d11ee119de4fd8bff13f919ce3f08b448cd7022415e438d86d20e322c3c587169d19a65a78af51575199e15884b48cc72b945a246618e2e0afa32fc6ef167d131e26384c90579197605480ad0571196e230845f05711966283851116b1195e5a58435066d195647a88ff057d07be5a0870d03de1c22329c24104962e7441f46498b2e112c2c646478e6a1cdc5ad4645946e28cc5188a35057e1cbc3988b5a8c7b3dbc51c8f708c7325c44bb82be8c47058427546218552131c30fc4bf171212e22e1c3590b85187649086cd132d186e3ce879916b5186605282bc8a2f248428b4617918a0aea30ac91f118a2662309c6af1345184635a89211331183e4b58967057d18365c381b48c17231c472433186622d2a304cd7d1b25179622285e48aa72ba42a94607968606e45c484e48c0b14ec19941f583ca07d438746039f460b5c7d24601972a09022a8c2630aa117fe77183c91dc917f61ac85868bf71a4c5a045f99d6e3b2a2fbcf2b05963cb22f8cfc50be117d622a85808be72edc2c442db85b63f3a2f8c2db1f9917be5198a3116b510d621a8b4a8bd72bc45738b5a8bd3232447245e58b2e162a2f1c25d04da238a0f5c1eb168a174640e88168b932bc44368b288b8b1aa433645c38b2e16122e0c5dd0aed16b65a585350665168e35d899c8b332d0c272857f0a862a0c4648a708b270e6c5d2839c8aff2d0c29a84e48af73dbc2658f7085b73f2416d8fca8af3231448f888110fd15562aa8b408aef26d435789d50acd15ae3e487c70575159e464899a8a9b24742a645558e122f7c385455395e62d6a2a4c549167d024635a86e880330064048455183c208fa2a6c91b057506e60dc8b428a97205c5fd880e8a931ba45ef86e68a8f2cfc42685048a8b12ec5d584bc8a3b1f0457b880c8a2f247c15d4335866a2d2a28ac2db0b89143e2c28b4e8a0b2cfc4da86bb0dd1128616a82cf05710b7e16f84a089f32be440644f7858a1ee43a5874289e704f425a44f195aa2af2277c2c50e961de43a144eb84922e6412144e9878e0f0c15e44e7878a) (ReplayFast.packedGroup 6 0x1d5452689f4926b16bc2dd875c925f1d7c40a492d896a0ecc09f85fb0a95249e0f088aa924b17ec384492394ee29c248ecb3f007603ec073491b85022d6a483c19717060672482c29707860e7a07ec0ff01fa2d62375c62d062918c659f8645115218c437548ff8bf61c2247dc77b0eee0aea47cc62f0629238622484470571236609c876e91ab057c3b748c3859213a2460c6c7167e211c38a8679136a12ba2e8c75f0ba122fe4ff89fd111e1d5415f48bd93fa09744fb48bb934e26cc2f748b98eaa1e2245bc8890ee922d642288b38efa20fa458c687103e22be40b8bed102522b633185970e9122ae05888708b7b16cc2de875c839b071c0e684e8822f077408b48a9946a28dc15f48a788aa1ce656987468abf157c39c48a580fe22861858b3e8c1b2d0c30684e48e73198c3a34269889a1ce2130c26104d22d6244dc28b0509058e01a80af02c600c22f2c5e5169d2266090819a813b027c04e8580912f21a441f488d851e0a1243fc1bd038213a243ec1370edd21ee22e845b0571064e0c98b8b032921e60ce8877837a070415e487588a621ce2cb858c90e3098c1288161049521b601f81c1033121ae5a78ad10e8d218635f866c90b723444cb484f8bfe3bc241ec4c50b4a12fa271c9b305ba2164271483b967e03b45ba80e690732cfc07a883780fa03a234ecf730d391fa67a58f648fbb3d2c7af44639e7a3c4c23147d79dd23bf23eacebf1db11f4675f8ed28f9f3a6475747cd864e3a0a3e5ce6f1d051b5e7378e888d6f1b5c35b47c99b9e37923e3cdcf1bd51f0e20c8db88f7b36946dc47019b4a36fa202c4051b250bbe1778d6e8da735546b746ab85de35a221fcd551ad1107e20f87dd1dfd107e20f87d71dd5107e20f87d51da9107e20f87d11d81107e1eb87cf1d610f5e1eb87011d350f5e19386d31d090c9e19383d7083e10fc71b4327864e39c21ebc6a907ae1f346fe46a98d521f2c6f346a988521f246e8442988321f1c6dd441988321f0c6d34419880a1ef46ca4405880a10a46bf440585de10646b542ef880a0bbc6ab4075858602a403d81df00e91376428800709b91a9642c82dd13762a445708b1e8ca32764328464d96162c222f0cb0b115d16fe58c864c886f2c5c5284103886e040a049c5bf0125020e2f0808285e70bcc3f4431b85e633a418d86ab19f9101617984050d4a33aa301c6030d511f863f086a88fcb180c3f248358fc21f92417cf6d1efd20ae7b58f7e90533db47be48279ed63df2412cf451eb1202e7a28f5690133c2423348059dc23bda401cee11de9200676f8ef48fff3adc76647fd9d1e3a923fdce911d4d1fe621d8e7a864337c419047f79be60c823facdc71bb51fce6e28dda8fe3371c6ee47ef9b3636c2005c00b1b151fae0058d888fd333a420242f38fd20bcc66047e9997a335a1f5cfd307d510f67e883ea884f3f4c7eb44159fa23f5a186c30d1ae50f3e1868d7080170c340058d74861f0f3c6ac430d8fd2105421e8427061e0c3469147e9879e35723f3c3cf1ab50fae7ea83ea85b73f1c16d46a99f6e1aa23f2cfb50d511cd67d987348fc73ec439a46039f1a180a3f0cf8b0c051b667c486d88fbf3e1c36c469d9f0a1a72359cf830d39119e78d846688cb3c6423245f79e2e17dc3598f248bef17dc79947dd9dce1f5e76887d59d7a1f4675687cf9d2e1c0674086d3864e39b221dce3d087510e671d8438884b38e421246b79c6a107a193c43f0d6e1b4c71983271c851b4e3698e508d6f1adc72f43219c060c82206ce0108190f7e6ff83de8daf37ec1eb443f8f9a10fc36b8df90e02382236bc6d71c2d1f366f187cb9b9a1f266db87c79b461f0e6c887bd9af610a66b3841985de354a202ccfb06350bbe35582ef0852106468d8cf908090bbe1778d468d57339c352ccbd19a50c46628831088db313c18843eb88da0fac3528fe087d70fac7f4446d88da1aac3528fde8d570fac7f346038c063e843558f968c07180c7d546d98db23e7c3558f948db3180c7d4469d8d3a3e743558f928d3b180c7d3446788ce1acc79444678bee3cda232c4650d663c9a232c5f71e69118e23186b31e45118e2fb8f30887710ec23183271c95118e3698e5888771adc7334439887210ec1938e4888771b4c72b44398d6e3992212c42508720c9c72344398da63952212c6b71cc5107e20f8425064e3912212c6d31ca5107e35b8e6086430c8420f87011c21107e36b8e1e881b119c20687011c1d103636b8e1c87bf11941ef87011c190f7e36b8e1a87af118c1eb87011c150f5e36b8e18879f0f3c21d830f1a3e10921e7c2ef1a950c6e18d8439083e103468e431b85de3522188c3df0d3a0c441eb831b079e1b623acc75916891e963a787b90e85125e5a785af092d045e1628175026e045a3d1c16f0db91e8616e8b1e8de316bc378453d94de14f45a5469980021a622e1c2c50892047408b458b969e0d642cb85c31732162a3cec5c3169d191e161808b00e919165188a330c8e19122f1c2c300f60d6c03a45c9858a05cc09c81168af300042bc45c585861712004c0090b9107ae0f081ea8823097413684110bc517b61dc8bab0775175636687b3065110c62988009086217542f64799812a01ac1db479580da025c1db46eb967e1bac5ec84a88f2726645f289a08f2309045c7824482bb0b242648135037a))) (q (ReplayFast.packedGroup 6 0x65a5b3cb410e1a2f6c3884b65936a266a5b1c357055e226a5b0c10705792d7e04585e2809f013c5a54b5d82da065255dcb4f15ee2aea5abcce502a92d5644483e4872b0e545da839692eb2d0c09a81bd036911b62368f69105e2c944ba430f92f235945a18d5113ce0c3c6b68d80938f11b44e349bf88da25d23f0c46d0fc120264df880888c73ce44df84628d3b11b434e46b388da1aca2fbc9bf0bed1f9e4bc87e68d6f271435b432792f2271418883271d1110964e284248873271421c47f9938a1fe25a9c979061d0bbe188897905dd0c364bc830c8f9b0c444bc89c50f991f0e4bc83110f8510a64bc831108510f5e1888979138a0f5c75746ab862225e435546a992f20c44354440592f20c44202415592f20c440aa441992f20c4420c8dbe8fdf002c3f7483588da20d2301c46d0c051f9623687e48db311b436c47df88da1f7a412cf391049202e79c880a88cb26fc2324467937e3c2c2334b519e723d025a6cf391e8527064e0876696931b044908996968f065402a819a967b05cc0bb82b89677091c5bf824882ff05fc0c082b8967329d453c8b5a966f10d44e88b4b05620eca189cb450f4e207c189433d867a11045ac40eb81d62db40744b359222244c15d4b338a5e04e418b43d586aa13a42c943cd879a0f545ac4b31969e1f0457c875c965f33dc38e8cf4965b3aec2ff8a18965722a44fe4b2982f22c9e1318246964b3de47bd863d1eba3d8a591cf6f14d63dc219fc31112f23594202433d867a0cfc5ac4b2193562662313c6430c4e0c5258fcb4304c604f40db4b1d86863a1c7348e7296373a7474f83431cd21f2a58cc2db0fc617c458647bf901e2fcc40642f390d21efc17947af8f5e2d1258bca8313012c5640f868710212c4e216835507652c4621a832c961f14d42a188c9141729ec53847eb908a2d121e7c88b13ed002e4bc87eb0016279c6b1400b879e002a4bccd170eb23462236c97916850c461888a0b167e18ec23649bf9e1e3c344df89c393862cfa586cfd907d52c2e360868b0cd92c26036806b01d108c631786e30462239a582cb4f15ee12ca581c16f15f714b42804aeb967e02b4128803501c92b9e1588ae58a5a12d20d6c16d035901260248033006117965a785af0bc929ae5268a4b057d14fe29f852f14d52b6e0e18ad7882e10845ac4acd82f205ec5344899837a2262564c9b708161e4a302cb4b05621812482c9e9120a0af2562c7990f2a03b2561c5fb0d220eda560caf7158d2afe21a89d107792af629f852f14e12206440889f0ee92ace0268b4a9563102c2004aaf8eaa2ab644489f695570ac421683bc95531b0436282ba954f0aec3b084ee954b0e3c1c580e8835b00d40184185830a06b43854aa3936e102c4cf4a9d967e105c07f80e8952f1c3c0be870895230afc45f888f04da23b2547caf90b760ef24accb3f0e2e18cc4ac8a8597ae1dc24b3c68712cd2a0638c871b16b525664ac8b3e94db2d0438a86870e250c2e185867f0b25298652c8bd71171297e29785008b8b1a2c2e24a5b967e215c31b854891732d1440e88b894b32d1440e87550d251e8653f87a094af0a3c5204a5591ce08c44724a538c7605b40184a51968601345a1853b027a05dc18b4a41855a0a1251fc29113ee29ea51ec0390061199630d86649477131c2a24077810e01da517c5a10b1e1632390c7210e3e2d6a516c4b5097a0aa406582bc94572bdc49749b1936223b240cc69110310d1e1a382bc931b098c4c6488391061dd20e8cd7703a235e2514c13509921512513c59b0a2928965a2881f0cfa0c6a511c59d0bcd2886343854a94333b0c3c6ced71dd90c6e5a2878917ce1e32179c68b1019055617981550635285e13e8b5a942701f443b4a11808618dc0724a0d800613a2505c46d00860c423cbcd770f2e35e24f8c16113c9014e07480e50f2a014c15e49ef9ede29347b849eb81d2014c07249e980fa0f1c2c949e79aee07146bc43d99dc60f6477249e5857a21dc01d8906897312e45d484bc93c73d3c7b149e18b7616bc3a449df9b4236a231ccee30c723b924eeca8314d11d465a2875110a21a4a4edc2af0969276629f8b4293af0b9c17082b893ab07740ef82b8939f09440b08242938f3d742bd88271ece3de44ba49c59c5e225471849bf9e1a108c7874973898a25ca4ddc8931401093e12a824f16b1265640d899493632f54475492f903a24ba4d4c07f0cfe039207accf719ea03d407d82bc8a73099c29c84d2934b073c2a7499590422d6a4c7cedb1de101de03b876a931b05e411f4163809a058a4c3c19102e21c2a4c1c74f057526063708a6892fb3d4c4bdcf671ef10f861f082bc92f33e6429f8f9a92eb20d43ef82db0fc610542f8843c92e7130c5ac4971831e074c385496f903e0afa4b6c81f0d4d25ae1338b5892d30b9c170862492cf207c4094941967e18cc473894103a62f5c32f49658ce219b24b1c9f7042227fa122c23f171a09124afc887035118a6314831492bb29ec4adc893035323940d488ec92b318cc38b865e92ab29ec05749538a1a1bb24a8c63715162392346c68d0cd9149e2938500929b2cfc4de8637128f2cfc33f88570dd12516127825f09d525060e981a90ee107fe3a981ff0d2524f659f87150cf212ba057c8a9117d02ae05580af057124ee05580af10f524e613081b6926f) (q (ReplayFast.packedGroup 6 0x320e46489ab0f2532063dc87bb057531fe74986551d2931ee63d874298fb23245904ac18f5a2b0263dc13f0ec22d0c29d84b498f314ec5a544f38a7613ca63bc35d0eb926064c08b4e95db2bb4410881098eb37dc12d8df4861b0c346b28d6c98e73aac1ae8ea88a87150c5a54c718eae224c4fb4c6f8cc62b441cd4c6d8e461ca415f41d783ae081c15d45578cc6155c3b248a188162282635c691152d041e08380e107390a8e151828489e716c42794c69919618a2633c9f917fa27f2632cb4302ca0c5a361c6bf0d860aea631c1c3037e2d622b5c56b158d2fc65388bf114cd2efe18e853b05622efc25b4c618c4a308c3b74bc79aa21b4c6c08d8313ce358c21f46018c02090a57ec2fd178d1d8e57e876298bf2bdc3d68ad3158d31763658517132d316e36f8263102522ce43486ad116531661ed88690d5a20fa62bcb4110ce1c643894c2d966a30424c0c90b1301073e0e481cf09d12fee3c088f88177245c4e889968127023404980ba973710d44e884e90bd9260656888c28feb29f44c047f18fea1fc46e48dcb1b822e6c6da4b518bb6196c2c04b4d9846165c2c249c595a627da4bcc35d06aa1cea49cc8d114d10a6e14d891a91fb10d41d982ab1695230e5a7874717f61d32412cb4119ca1d040aa480b9d263a5447e45f783a6063c3884367815e22a43318beb15c627ec1b38895057e230c1cf446796860f141e0887f1271118e2338462884b119c40543df87be1092186c30d1b0d118e5a6882488772d347aa441f8bee3ba4781431188c627141888979083d10e621c89c5087639f2452c4391cf1217e21c8e768bef17dc5a844659e0e11923f5c0b51859150e2a18b428d631ac45a046cb8d962d0212dcb4510be096c59f46c98d922d02351c7eb114a1a8a3dbc7b70efa211444b4c2b829230aa617c015185d304e44f8c12987b2d3c3d7852697af1cfc15c826917ad295e2168435189e2d021afc2e106be295a599c9bd1879212e423884a82eb05d45994a6194c22d12148c44714ad0a2e145829114f623b251fc28f147d249e2ee892690c31ecc33a8860986f1ed45a24bed85c630da0a1c14502852d8e22d8bec85b30b6422b8b628d1b24643464bcd923e2e0246ccf6f1ee21a045e6444d889a0d5c14786988e6f116446c41ad815a06b2342c7ab0cde1a14336436d83be02d41b686468a6714cc13387368eef036408284b68e971ec43a587770e8531563d986830cde2182040c07f01011b4e3f386d298a71b7c43484ea98a30d5421682b10775313e4d786af133920de41b8b3e989b0d545554c4b8bde191442984ae9893234446782ba988f2bd43a64c4595062952621c89314f62392620c45708b20ae261fc7b50e8d30f633f8c38987718cc4754c3991262b8c49f4c3788ae290261acf0508c930ce0bb8c31809a00c2617c87b148130b605b82b8985722a43aa89f898531d3c3a14c27969e17742c34ae195c21d9a5d7c7ad175d30960a182ba9847114422982b890eb21cc43a8451057119ce5a286730ea52a9e05a876a8287050c09d87a9154d3086449895090132024405434b869630545ac404f809e2d0a14ec89505392c367a387e91ef61f9416d8b0d0be21f8c36c8f751eee18f47ae87dc983f3bb460ecb511e0217da60dca451ee12f4659f84af17a2197a60cc023004203d459f8b2f16812c967a38f4f1ed220bc41a82db161a17c43f18b250fbd305e4348b4095bb2b743b34c159d26303c74a4c13910a1dd2608c88b0ee90d2e74a8e9306962d2a1a7c34b069e2d62607c34f16951f5e3eb84629773233c1ed46179196185a2c4cb4f0b062ee42c44c09968605e45de4bef97ea0aec46789968d6b1ad433887ab17dd05b60b4816d057103ae0758b3e980f1d5c53e89f68ce72fcc3394c0381e20af2600cdb50e5e36f46e9497d8fbe2d344be4b839ef21f7a350c6a116851af635e8b8297ff00ec0e0819e97c326845f0899697f32b4c4ff4bf5922a246415d4bef92321a3c3364bed86ca0a2c1678a4096572b4c5954be98d8e2f6237acdd90dea36d46de4be786b216cc3244be3848e2dec11f4bd9922e274439d4ba796960ccc5d3833097af0aac1ab888c97ab2cfc42b8bca9643242c5904bcf857219740184bcd89ae2d625e5cb3f136a18dc3b84bc992162f1e4d7899883b709440cb41d983b2076c5ac4bc1969a3d4a5dec535062d2a264248a890ecd2eee2fd8baa97432e841cd4b71968614bc5b88b328d9f1b3c36682ba976f0a5c5ba48d982ea23625d9c9b713560e6a5d7caf9158d2eae1dc8ba7076d2d1e0cd8b470c312dd61cf8b750731036e06d834905792ea614b82bc974b0b2c5ad4ba390d22032450c9b7133101fe03f88a0972f144c5cb4b9f94d6000c15e4b9d8f822bdc56343d380060f4c15e4b97808206525c9c13909692e3e00182be971b228c3ba4b8795a62b1a5c2c6bb170726d44cc4b81918a22da42dc99710b6233c2b54b7f94f62a42556caad05752df64db89ab072d2dde36f881496df1b1c5a04547967e18dc2a3411f968a047c5b7484b967e212c01d80e696e3011c0db4b6f95a61d4a5b5c8451096065a498c93100fe0e6a135c89314f623b44ae826b057d1a36360868c8a4f2bdc3ae407381ca01cc07345038a06149a24dcb4f03c2126a558c355016210b455846618e2a19825b4c195018a) (ReplayFast.packedGroup 6 0x21a41c98211168a000c286817503822d0a0bac19d0eb205d43ac8b450f0e1e24425866315a6162411b421196d607045a1420f838206720bac81f041d01561bd87d901622d0436480bb1696026c2968737056202a4116823b00aa2e142bb89b506ba248448f899b157e01c41ed83c310660af410882c50a2e05d437542118cba1cfc34c865706a20a2a02ac8310fb22d2c04d852d0e6e011405880a9046e08b411e822104761b24071804300aa1cfc5a185c9027223f202acb41092629ec05d852d05622bec02a80bb0a5a0ac45888657005e084465080cb017a06da108cca506ba0d640618b4480ab265c30e8979123e0f6c2488a731066084401780550c0d084653d82b109d20e745d58c6f112a17ec68789ff11d2084450484110bee12fc15f82c7192d0dee3ec80b116821b2405d8b4b013614b439b82b1045a088411d80cf136e10743c9899b06ba248448f843514f62afc03883db07860dec41982bd0de61974162851713b213d4317832f009e011c47c81968c5f0d4402e88e70c5e065a4ecc4350cae01441c148fd830606da0bacb43009e05d2419c52d168604d464680cb036d20c604d823b047a1cdc5a582d30a262bea3eccb711689026e39b8b4b015a02a411b823d0136125c3ec8cef145a327a3ecc237015a08f439b80a91696026c24b8833168a1cdc11e8237015a1b2405880a916822d2c04d84950b1a198c24b865d000202ec15887b514f629c45348b4313b21e14418878307b6145c62e8c55158e10d447e8a1b00e217ec39e861f173e19b449684870fb227f2419ca2d14f629a441987850f06344a679ca7d0efa29a261fca8d032d1476434851d09d22b0a04dc2c5187e026c5a18cf30f0a2d145b8831d19f22b4c28b8b9c99f334345a74cf394d229ea61fc5c916852dc62dd85af0d351cde05680a9046e21ec5a78737015a02a443d8b4f16e224840618b4496e3000467c83db1a06232239bc65d1932027c39b8b42945b2b4c5a246e5992e12da211cc3f08460b1409c8175057606dc5b8804f062a010c37280e300fa2d145168ad31a2927163a789c4987f27642978a6690f3190c314486b8f7a1f1e3e383de90b70104685449398fa2d3c2d78492808b21e4022835d01862d12157ca8d14d1030e5a78ad3187d01160588879169e33cc5a086c9008a2b4442d4045816221e45a7823b045a01145a18cf3018602fc5a082370d92164c1ce839b0cc621ac68a889511922fa453d8cc3157a0abc06882890f2a0af464b8d1090d719745a78d0f0eb21cda42dcb4f12162d2c158886b1a2a2afc42d4d1599de327a39bc8c9169e0b1439b8d0310661e14689c5170e8d344609a84c090f308ec5a18cf30186030405f8b41016202b40548237047a088436485af10f6343443c8d0d10f62d0c65e83590eb216bc2c686631a1d21e632e8495055e16343318c7d0b260e7444a8289168a301c51f8be90eb21e5443c4d0f98fa164c1ce889514f627da686c87b0b5e0d642c04d0b823a342629081949a0f29f45374d0586ba242c1ce4d0394f629a25a8cb4f0b5e0d645a84d0186b22afa45ac8690f4e22d2022c04500b2181a67fc09700b6300a67ec43309a533ee379865c89272c841ac858089231244249839699e708b411d8cf3008a01643034cf399e613a267cc45908ae1972679cb430d4214ec5a54cf1819603240ce4ca199421302098c13102321dba677c5af0f822d3a37acfc10b763f0a0e7cdc30de907360e681cf05f112a62578bd309510fa61f481d3180a23aa676c167168521f608e887c99d736343d78d8e99d32d3c2cb83610b05339e5a7836b0b662f0a47ace9311ea3a525e1cb4f17861602671c0590579336e2928cda99c33bc46644cdf97823d9a66ecb4f08962d3c2d9879c99b7148451a89fe90ab2a0442a8bca8f931f2435b407581160d6c03a4cd98fa21f5a1ddc3bb16f20ef21d0c4e906b20e8266bc1210331335615d8bf50ee92d5e5ab87418e822d022fec5b30bf9334e4d58ccd85fa1e4a665c85f1d15332661a897c918f231c46682ba998f0ae4662c08b0765330e53d89fe97872f0c2c34cc18fd610b464e4cbf81fa1c325c9c87b05622e4a65ec87b0b912d7601a8b5c9977016c65346eb8d721baa5d4cba909d20af426382cc99730f7c6e98de8976b0d5c15c43b587662ed41da474d8e9a1d7265bcb2d18390f7e63a83de862331d418846b798ea1ada206cc7508191fde63a87f6864331d419047cd98ea1f321ebcc7507ad1d365fb874c996b0af42748293073932ce35789b5134532c6131823e94270e7c1cd8293142532be2c8859518c532b615886f1017a12d2655c89509162fe45a24ca98b2a179a5bdc5db16f5329e59f803b1075329621a8abf00e2300a107cc67117a086c15f420b841e082c18b4ca3827a1302650c135168501a60308069076501c61de80710765327e2d785bb0ec9327620383550801326e0268a5296ef145c1628bd689e32d3c48584f08d5b1ab4423883e93bf375c37a872f13bd090e121860116ed32665698b44992f136426d82bc96f72ca45bd898c8f3f35dc3cf8d78992b3d1c7a74b9f89b62e7a649ce931d2a0bc41a348cb95520aec465899e973f13645cf4c9195ca14b4647c0bd097d2096412843e991b14b42604c8b84b61b7c1234c89969611dc2d64c878bf62042642c17b0aa1)))) (q (q (ReplayFast.packedGroup 6 0x10ec3a98f670af63de4417820e8edb1d543b64b939ace3d3a1bbc3771481284e20e8a129237004c0078b929167005c0098c60909b079c0098cbc8ff305040a28c2c8fef213445944398fee10e2190c32108711bae3fb87f8884f0c843fc42db85b6109a20ac2db0829108e21186ea8e57108c764449388463b1a186c30d092510366f7840c8923360c24847238e5a1c8c394872b123622fa0cac195167d33061688cc0994b27446524d2f9a5e2d3a5a6cb4d169d225e3d788968d731ae459f40ed967e00ec07d80ec8bfb17f45a74c2b829a30aa6b7c3c70b720d54216808905620efa6b5c44302ca143452f41ed8f5e07b233ac90d0ce9078e22981e28b8b19c42e244a989522cfa1f4c19107d10d7e223835e82471d6409143b185660ec21d7c04f075d0eb602783ac83af05ac0eb4d6997821d4a6b3cc1d0faa3bb269cccf719ea34e407a4ba38d222e8a6b1cdd30f8d358653d889313ed30164d588eb93a22672471c8eb180a238a6afc7610f5220426aec7bf0e121d840ad82ba9ab7165c2c4497b904e25ea570c9bd14fe2b82304c6090e012b8642e8ae09897312c59f49a1935623244d04613919227443094d5993a22aa44ce4d57859e0a123c6c78d08c92db66ab8a66890b3344108447f88fe12140ccc19b16da0662187c30f09212f1e5e384908a3b3a7c28e4d5794f61e0c4638a7090b71d643c4440f8bba103a0b4c25102d2216a6aac72f1ba50806100893e9aa72d0c6b289e70421346668c83bc9a9f29fc42e89c09a9b09440b08a198c422792236cef11d0e30d474e8463143211b235bc2b10d6d352e1de8ac3086a15526a4c8c9141507660ec82bc90fb057c43e48618d162182418cae31061351e458892f057d35162ee874715aa2d3a6a1cbdb061135064648543141534fe1648c929a7b0f5c40a4d3b95c634da69cc00518d934de483819d0eb227da69acbe309d602b431241e382be078a699cb4f03c217745e14a198a3a286460e405f80be039258cc1bf163134c621d8f66881f10b4168840e9a5f308c6744b0d8f522c32696cf6708ca2f02425c84b0dd134ae5a18d6513ce10a204ccd51168635944f380989a1309446844d298cba1b72693c0b10db9349601a8b3e81ff33dc07f8cf49a47318c4834d21935623244cc4d098082342268fc35505f20ef23ccc799074134766f6840c9a373dbc64b8f7098f331e45a14d1980e2300e02e8c029a2f36042484cc7871a331a1e9c3d3183d345627483bc998b0dcc66246758cea33ea617c495185e0ae2689ce9d0a39344602081da9a1f0d142204d0d8d9631f2685c3751151026621f860880df01bc04c8baa9a03010c02088e499f71eac5854cf986760b3251bc75f146e1d5440e876c99d720245b8cc3516e132863048daa8f7b18243de4c9586aa3236274866a8e6b1acc2c7c7350b1d31d673a8e8683f33a7428e8ec283ef07dc0fc83b28fdf1fbc28e4c738bd62b1a637c893198525de33d8977127d313e5e08faf189d19ae1de83b9054a19aa1efcde907bd2d861de807116c131566678b3f1682339459786a8989f3d9c7bc820f8fbe083a142c2ab050904462d0811107791ade03884768c5f18bc35b4b71904e2f044bdc97b0e6d2d4631988e6964b3dbc0ba8f7096373b1476b85ff1dd92c6612b8196961b1d8461441e383c621f23e6c7cd0571285e56a8ac0881f0dac20780b1080127e64d588c9134527664498a7b15c627da4e3c3431cd126fe3e586f290b321643b349798f521eac15d496f9122280244fc8c914e5220e44f888291671f0445948ff8dbe2f8a339c7570ce523f65a185351695212e0c884ae906718942c0483192ba25523ffc6d9041d1fbe73f8b4b1cea3a1c58d4639858e21da1e9cee31dca0f641e986388fc70b1c15f47d9886a23fa0cacbd10cbe18ec0ca46ab8d561bca3e7c75903351ae635c862d0dd10936126825f048d17163d585c484eb09d450b47cd892a1a623e1c7e30b1d1e1e35789d1133d1bd648089d1189d11b637a843b08da271c64a47418dea2c32188cc730e8233ac18847538dea2c9219fcceb0e820cfa39bc6f5137d1bce63987ce864f33ac3a08c75064d1bae63987fe8bf331cc2fc42ef8e820bba355c74119d61f32354c74119d61f0a214c74119d610a2351c7410d5518be3a08ceb0d5110163a08ceb080905563a081548c1333ac304441999d61d0420c45f199d61fba005cceb0016366c6d942db8dea0b6a2c7c6f50be114766398eb2892733ac6cc449199d6365a211cc731d6910465a7858f0b421e3a1ebc81d12dd0dee35d883e842333ac63987411cfe0f5a107c6f50fca2c620bacc97058e29aa022c0451191026e3ac89f880ab28e43ac8c66808b02b4054823701362d440ba8055145a1f640588b410d9202ec5a5809b0a5a1cdc158822d047629ec03e8b45008a1e143c186a10a2e31742748d01018501164198a7309d20af4022835d06b2030a022cabf077a266c4cb842b123e02c45a582b1168213a455f861d0f6a08f4116852d19fa1cdc11b823b1686011450d8a1f096614742c68caf163d01165a18b4b0a5a1cdc1588045045a088411d86c9097e108c0708cfa82eb015451680c700fe088411d8b450f6a1a8c0ba882d0ea62d0c3ac820e82eb2d0404d837b00aa031c516807f168a1ed43518a7b0e6e011411e82210476) (q (ReplayFast.packedGroup 6 0x4f42dc8bbf1695246e53d8c79179a222415984b71696012c6b78c9717f22d12195cb4307f60ff47338e6d19621ddc73785b911a639c428b82bb05862d2c19589d71236030c5a245ed969e16042c3887b14f629a43c187850b72022c59b876b16be0e1459f85ed17ea32ca738c7831a0539be46987851a051dde1f68b43027a16e45a582b10a760cbc0da87771ade21da736ce6d05ce2d2a736c9d505c22d2a735c8770331399e1728b4a9ccb2b4c5a24e6389d20eea639c6ef18e5398637c84a89cbf24f44aa4051866e01441964e5d95a602ba34bc5bb0d2d396e164860e8c6318c459f4e5988ee394a72bca97057d395649a831c9ca72d2c19a8b73066d28fe3318a3f0e9e2d123ffcf751f5a1ffa728c44b12a5393e13489529c9b22541cb43e19dca0f641f04e4b8f6a2b4c3b24e49968a2b4c5304e4785ca2d2a398c7311689391602584e49bfb110c2ef82e51bf9390e205807b072d0a8e14482a297a72f4c47447318cf21cc26bbcb3f138235da720c2bf0caa2d4271fcb4302f214d41318df49c7b19e43534df58c1a06dc0258df4808f06dc02383169c7719ec5c5cb8b036138e61e3839a9c6f144c6884e35886a10b439d4e33969e245c5984e318eae2b4c4fe4e2f969e0dac6994383969610b41c14e2d932a1e9c45749dd8efa2772647c5ff1de1195e5a584350cae2dcc19a4b8d991e12d2585c88917191f163e28b0a9c572cfc4da89589c532d3c3d68af709650a9e15382bc9c4f35541ef4e2594020acc265861e970f1ed45c34e2393d613a2702c9cb16b5186648582971c09017602e8618867b145419e4e2187860a9455f4a1390fe284a44cc165113138760de8e1c9c3f145c62f4e1d826606da075c07b01d5066e3ac87570335386e43487be897f28c4522852d097d38665d6832e9447224c2f4ca7b0bd123c607e8b668dcf1084511431f969e16bc43d858482db1b9c478831e81e7117c34c4097967e01f420b80f301c501ce59f841d00e5025632e824503d205b2035c09500d60ee2036c09700da0ee2666cc491999188e12886229c2f0ae42508df3967a30c25d9c8c916ca266c59f807d1765370e5a181611be52e865d0839893bf36a46e189de96cb23245b2416d84a205b2339cb4510ae19ca683c2ed1a0d23ae35788ea9c2b0aec55488f89133143444c4e13885a384615880709c1f234c6814e0d993e2d826aacb570fce35b468b8dab083235545a240c9826a066406484b68f671ecc3364e0b94fa29a24b0c9bd12c135e60e0803b1a6d35de54087708f8f10a43e349c3869a153a209c413138507465a785170e8d072e6bb8d79168607440e54527969e1f042934e0986ba0d543c94e0784620afa334cb4f122e19a2309c9b5122e184a702c35d07862dd2701c4e916e938060e0804b0c19335e274887f19ad2b76470861e9447147c511420f9eba083a4d6c9ad15b937fe2898b029bfb143458148f3918e304415d46e7932a23cc18f42a7898e0a9c25f4351967e26f431b86e6868f0d441a34dfb9356185c3c940d986620364196467b8dbe19ea6fccb41168a1b1c45a4da58d8e22d2492c9250bc50da61b48da49bdf0cec6f74d91921636426fbc5f9100137d609982bc9be7318c0db4df1952e05d24b5c25f12d537be1528336984326f46104c7195c631c26f6cb4f0f6a13c2638ca8b18e137ae2db8cfc994716e46514de984fe2a02651c2b1194532b60bc85df0a01072e0e582bc81af038406b4c1b94fa27da459c4d709a22d6206bc0d7096d04b602482bc8237046c09688b297a32744363873a8cf704fc18b46458b5e32b2318c6310c8a19ec5e847cb98363dba379c7cb0de5379e31382ba901f083410d880e9bcb16ac5ac4de381f201926efc5af15cd376621a85351bb20e0a685ca311466342a6eec5ab19f9376e02787089b1f2b8c6c74dd9809a012c2d782b1123632b432b84951949374e28986ec87eb21a41fa4dd18b5e246a25cc135099212e26e7c04b06822e9a6e6c42d080136266cf8da91b122d126e5cdd30819305660a8d129b9310d44cd4dc787b62c3415d443d82921d5421e4dc5967e18cc38b87709b7f26544574dbb8856318a6dcc01d0036007c4f24db79d42108a6d9cc551b631f243978b448d532d14354872f0f9123f647e8d40939f02c44e74da7912623926d2c2e10509368e00283d69b3b324c1638c7e980336a4600437785c20dda1f5c687102d0b6e16d83ea86f7211c1bd4737884a3b5c41387369b3702fc22047c78e5e1f1a4a4c2b312920ef26ccceed08c915463f58550950f2a1c51889fe9b2f2c6c2324d95914a3a2a69fcd3f18fd364e12c8ca88f9b196c3e64bdd97ba205a6c8cad11739258633d8961127d363e15d8d8d8e9e27da6c5c62504a2092a6c4c7011aa9361e4458b8c887b1e9c1eb87ec882b105421e4cc58b6633126c2cc0107bd160e5e285829b07055421f4d819d42124a6bdc36b1af51ace7a88f631ef61f7c30184150d6610f2593c161164d35fe1eb87889a5b33dc07e8cf48e6f1cdc7768d2d1ef135f63d386ac9af716bc2c04d759ea23d8c7bd87df0c060b6c1f586b38b1e1acc7ba8f770af63d1c3ee4d739cd214726b8cedd1de1147636b851d0f9739fc3e54d6793a21b1c4ce4ce19dba33820b6c16d09d532f67b78b9f1ee1318657c8ac6985b2d8c23d82b8841f) (ReplayFast.packedGroup 6 0x17265a585c9167e01122e4cb450b911bfe0e687a08197165c1ac80ca8d7b142c29a85008b931af44b28b43046e172235ec8c9108e1af4490891f0ed1032e2d9858c817b032c05e81b68b471ed45b289b50dfe168c3564c479686070472249658df21faa2e4c11d0b911be614783688b471e143c185170b461e4c37c896517711a36338868c8caf0aac32b4c2190ca0e4a606c8d10629083e61a8c1d08c6083a31cc6330c760afc31c8d369803150c5d34bf98b2e24125efc07d1c71076e15e88770076076a386cbfd11cd07be4d9899483a707bc38681d3057d284e4648d029423284c0cb494d905e35d247dc3e10a2229ec46483db14d11fb60b688e68ea301fc6bf46a59242247c47d469598ca0814646467d9552185c4cd45f5968621fc0db44d5898e325c66144b18a5a1154378428d98460ae424a8283851a0a1213ec5af096109ce2d785f484031eb446489ab15a6242c6108b3f050613544498757140225746d389b104da09cc10d82bf0cfa0802139c89315a61d5c500890b04e601fc59f827d0d2a09bc20589a08d2b1a54508427d95a61a944498757140209b448582730cfa0afc523827d16b62b4c3ab8893140209b43a882be89ab2bcc56342839a1a02c2139c27d127e1fb4141827309a90d4659f894d10ae19fc5ef835091ff386c47f87be96e719f435341b98196338a01bc0ad006e1c620dbcb43036e2dcc0dc4bf797ee233c5384bf78dc229ba3f1cb410d22274443486c70e1d1e5e3cb87e303952f76312858c97a7247c49085170dc224e2294c5d31bb904a648b80de824f04a409385291bb92f360f08b451b3e30022f3c2550bcd183e307800302192d7e15483c3076d0f5620583d4963324044d04b079366269c4ca4af597ea2c2a54cc3d7168921ae6da872f10d529fe1ac874690872b4c17345138d8e2d0216fc51305be210a532cb450cf20c4a3e7c73f0dd9067e711839a824306f4090819e89ef1d0c27b87ce94bf28247ae4a5d9356369a51dcced0a8617ca4eec4431475248e3ab8a7d117912b6256831681bf2bd406f8bf70eb923e65af8bd68ef71dec47c4583969e160c2c348ab8cc62b1a3bec13f027a20322e7c0c7019e0e5a269cbd311d910be21784d28a2b14543d38b448a2b14541ac835d01862d1228ac77d168633b4286884d115613a452e8a650f0a1e0c128891b120a2edc5ba89b70842105c4f288951a022c640c98197088612240e1892317ea145c5a78b4b13ba1e3c03785150b9e2d624eec5a11bc9248e5648b409237198c2cb81d08cd716cc33548ab8efa2d0c6768db904a1213609081bd03311a0e33786830cd9210e0b28a5e8707391c1c147f98042006c1ae84e9175519262ed86488f8f096c42382408f8b16ec58340b9967e1ac405c43ab967e010c1d547a19bea2d0a3bbc6171c291dc63e38b448ed31f0462c4405880a355238cc0111be51b9e2028e26887b054421e46b9922e31822f9ce01168515ae1728e0e895f14ec65143f59bde2d2a08dc00f02350fce1fa8b4087db0b4c6e943e79b9e2d2a1f0c4211b250dde6bd8b4e865721a46be43258a862a62191cb4f0be61602173cb4f0eca30343a342e186e607a4054807684b3096437342c592421f120fbcbdd102903ce1b880f282c70b9c0b141e3959e353a08fc45b06ed0466007884c821b0f8477140df988e2d3a06ecb4302c22c7a015c92112c9004e5a08e6d16860fec1f983fd11a600ac1928e6d16860fec1fe86b9169639b45a183fb0e320b84173801305720cac73388d3005627745a183ed07ce0fcc3098323021a01fc06e80df00fa2d143da8847023e067443b887f03ed043646983f307ce0fb47338e6d00560cac17382e100260ae4191861316860b143b4898b021a04640f18ded1689043646989dd168612bc6818a0b14f62c3c7328785021a0e741dd8895056627fc5e68a030ad51da665985170f0a340a38ccb3f11551ae60b08cb0864b2d3c67385b30b0e29ec33186b90d8e21c41928b448d732b3465845ed8d8e0c964608e2b12a907de15283ba8233340c5058ad10f0a31bc5018a050ff215aa086cb431c0204dc43f84e9036e06d408c8325033207dc3b484db021a330c233889502260e5a257c87d023a164c43f819908de11c41cb4323936a0b14363832313961c6c65985170c5a1dc44238b4486470b1400482770646184c4da82c50d8e2d0c38c88430ee218b428b8d490a8638045a287b504c616f470e8c8c864712bc4da82c500121b1c13b8b430a86380435c8dc50bda1c545a283230dde098c4aa8e1d09d20c2a257ca670f0a145c2578b448d73211c5a245ed936a0b1400486c70ee218b428b8b45095f1ed43778d4f18e500264e98a9500110c8e4da86c70f6a211c25486b90e361c6428b8cb313a631cc37787a084ef2a4c49140138656399c469802b0d8e39b45a183ed07f60fcc1fe808b0ed601fc13b8e6d07fa022c1f9876b00260b9c170832b11a62d0c1f687830f0a145c61b8b5f00f216f459f8cb30c2638846638263064509de5348a6704ee29fc2a18a9504c6092c4388e011c3a096c59f8b450952184c3da8a8109c216cc646432390ee0c8c6fa4195895e096c0ca432b96860582015ce67168600ac469817b1a0500ae2dc8e6d1cce2d0c1f683fb07e60ff44698cb10eee00ac2f68777168604f42dc832b1236))) (q (q (ReplayFast.packedGroup 6 0x1e1443541218a4204822a6c54d1661226e1ab889a9cdb31245394db198c606622e1c1390b8510a62148db08e5b33dc3968cf49c7726d435d868c976f2d0c36f813f1c752a9e3638b4086c70f0c5db42b590a21dfa042c079010a0d8c0ef8aa684370ad42f7420d841a086c40b4e6786b2380a70dcecf165930ae70d8b4e8ccf16bc333483390662d3a075cad31cba0afc5fe8c2a81572cfc05580ea90c71e9c42088629ccb1e9c43488b092ef0bf44d789769cc7279c5a14be78bb62f9a613cb4f06d6309a730c5db08aa163272dc04d12e9396629d83789c8f225414789c49c732cfc32f81710e2113ce15684f29c4f29a4469837880730ae401c8e168ee728c43b94e1d95a6160a6efc087076d374e00b8dcc988311546ef4a8598822b9a53bc5df1561197e542865e8caf195c5a54a4f952629dc539428189d20af46e983bc8297052c0a381490502280c13c8b9f149d299e2a1852f14cd2e2e5c583169c3711542d849c79cfe2d2c3fd87fd138e217a692c65d0e330ae439f80350e310de65a5842d06f134561ae83c307750b8e5a582ab05c60cb264cc9df1a3904ce5a1816102652ef64238d248c1729ec444860a8ebb16ec2b2875c8d3f05945de4611936a1842341caf70f5a050c34f40b992421a0a049c093017130863318ad30b11259609982378b6608da11dc5411bb908de1ac8c8c845b04cc5a1402d8032023200bc0170a762d0a00bc017005a196c11d8237045a0ac421a86a1188e0d5c68a40178b5e16ec34d8b448023005c0088b4f08b6125a016c65b056208dc21a8b430a7600b45a1853b0cb60ac411b8435184200a415c80690b7616bc7258b44805b2d3c2d78069005a11744b2402d886a0ae4014c02d00513086116823b0cb608dc5a18139056217d4610835d06b2030c5a24c21886a0ef464c8c209953228c66a4bc79cb60432291c2530b96148c654486b8cea26bc66647fb8ff639fc745409999ca05545e3809910d538566cf89de9c1f272c7164289851237d221fcb57087d122609e8c94887b211c33f8ae308791206240848903310f7603e83dd082e0e72700c9cb132937d6012801f1c051c364478a3516191c1638687049be722245864bcd958a0af21efcde1179a0f7a6f7cd6d1a2d36262068bcc90d72d146cf8d8910d607826f2c2f916e935563458b4098ef2b4c6aa456d8b7615b463b4dd7857a13a4154839f01c2187a256cb4b00460094256490f921e0dac3c94293804a007c1494dd3854a2d2a6e8c1e1164d352e6a58b409b9f0be4274825701ee329a622c6371889371629d8dd0913b2d3c2d784450b15142e169850a910b22744428cd49b8337046eb405180a22d826adcb4f0b5e0d642c24cef91921a32651cb4f06b20c7a2f2cb4f06b21792014c02906590cd65a58335065e150c6774c5188560f041dd486390c620fa3cfc9b7133a1854490867c8f2f1e7c3cb46c986aa398a256c42d0441129e6518b3e846f2d0432d8237047608b43648869095a2d2c5a1853b188e1a842748c4d18a2129c2fd8d5a9afb013c46982b1085a14ec19644ad8d9212b40228b3f1afa233c5a28d93908e1da46bfc671058935f630e8997123e0f6c1958b44895b011411b86c9169e117422d87eb167e2d92252c4a5095935ee04487f89aeb21fc5d54d6f8cea210c624471f9192282a15ac2b50e3e342a149c4e9052633e2568cad118dd227e53d889e846f08dc5a14cef91a60b4c5334c2199de327a139c273169d0c8e5a785af064508de11b86c916ca2cfc02247c19082308211bc23d046e0ddc3e0865b16960d543648b4110d208ec116842d056214ec55583b310fe17ec6ed84e48f831f045a28ad3193d356e6ed8c9491370aac44d4d558b7616cc3b24133826606f40db4d4f8eb2064a651ce5d0e2a328a686c87912a906ee02581c10375037e06f8b4e9947211c651426d84da134a64acc951685196e0228b3f1682184c5a7823d046e196c2d7832299cf223c2694ce3829e052c4aa4cc7908e2992658c6b507b60dea64ac53b062d206643488188b632d3c2d883228d272d143da869295eb0aec30b8af49813013c09f8c08855f13b415740478a86011a605cb4b1cfe324c3fe465b8cb62d124e6cb410e362734387465b8f4e196a5f7c04f0a860c5a586c9ff17d627ea346c99b1816266232dc68d167e02c405680a90cb62c345cdc8c914f629a2586cb410f061e145fa8bd08cb7196c5a78917114d1a363468b4090871e0c586468d90861b244e8868d06561e0c3c28bee908702d405b887b0b911fde38a871715022b644aa45c990862d3a017c6c90b9200bc3fb8b4f08a2114c3f5865d167e2d044e88b648fef00bc36487f7015202d459f8b41122e27444ce89b48fef17243fb80b711c11fde5a0802f122e2f42017c02f016e172405a88e08aaf10b464a422196960b4472c40618b76155a017cb410b9200bc5a78444805f172411d822d0d9208842218045167e1fdc46489b50aee2d945a58e090c22185415883db14ce150c01786a109d22e6c1de8061094e2384014831681ab035401682b88f672cfc42389210ce21ecc730873a994719e42544c6586b22fe2630cd5b169d316628b8b84805f2d0c0e08907005e181a4b2cb4f047a08dc2d783590b0109f62cb827c8b9317245a0450b8a162bea2e4c23d046e17245a785970b11) (ReplayFast.packedGroup 6 0x176c12586ed03d2079c39f45bd9686058443f86068b53378400b45a392162b1a249cd81163a124a2cfc5a90b3e2d622a3cecf1dad14c62748355077d14163c18a6889cf1c7407d8b3e89c307040258064897716842c88584889f37046d089de885f331c5a2441385762fd44518b80824f112c093440386b21922200c66315a6356a1dcc50d109a2fe21ccc00316c10df60b888e8847f1b7c434823e86db10ec7b3894c8667165c5ee430b896e2f1425d426986b62ed2132cb4113a21b1c4348c6a846b2a2c56f89b310b1088e54a876283b3198c70e41878e722d3a0c1c813176e20420c0cf6f14923dc20bfcecf163504a62d78e10823b324c5a54117810a108a084cef11db6029e24980859cfe3a1a03cc33317620cba013c037057100265a080090a6a2d0a004c085004e00242ed8b4f047208bc5c885cd0bae005c05380790212045c43e8b42822f23e459f88c9170904265f4826901160d6c61b85bd0dfe2eaa03cc35d021209a403c864682130d740848bd70c8e01e603c8b4310ee1e82084c87d1685029e5a180090bb62d140618027002e00242eb85cd172208e42ed8b4f010a2d141528be904460d7462880a7089e09a447c808b0c8e2cfc273807f108e151c282863b1a45029e01382a50012176c5a78d15086a005c11c808511923a0459f88f9023a045a042cb450012176c5a78e7b0f6a2aec00485db169e37b417482c1089a08bc1118b910b9a175c00b835d0a2e0214007800d002e1c645a14085967e211c5a18535009a30c437f83170c1a18ec09f874b0a1a060c2828ba700fe0c2c0848c630b4e166c6bd8399052e2d1a004c017010a2e540ef81dd1cf6009c5a287af03c237b45eb8b410e7e01245a78235168614d40268c31014a0c5c5de866909d208141018bab06ba1d1c56780a70a2a0e4c4328008814f1b1c59f85a3167e18ec4da8522810b02143638b40810b2d04042807519ba005c1ad864700fe2d1459f8847004e168c2544085889a005c0bf80850e7e0ae45a1853504c6013461884010495002600488c9149e1382042c44f10fa2d0a013cb45004e29dc59f82e5085e177c1aa8dd30302029c7318e7b02de099428688470252061c201840908262cfc1aa842d01160db404286e906fa18ec1dd83b916d2065c15285a703b1061e0c38e6305ca10b4217801706aa39ec2ef80a70252009c024816f168614d4131804d11321a5412541879c9e2d0a013c2e5085e177c1aa8dd3085a398c73d8b450252009c1b6808506fa0eec1528b4310ee38fa013c2e5085e177c10c816f0a62185c01381870afd185e00b8c33168514c67278b42885f177c2178531131a2d0a298c5df05ca02dc05a8e4f168510be0ee81df085e02dc5eb442f83be07742ef816f05ca18045eb8b430a6a01346188401830e1832132c5df0b6e0994298842e83fb185c44182ba814f2d1453b8b3f1cc60d5422681810bbe10b41728e7b10ae32b422787eb0802104c20486370dd209a40bf804916821abc3778bcb00fe1c745a1853504c601346f586131c6e0c5c05286ff191a0af45bc81fd014d32b62868cad16851ba61b6807f0dd2264c57b874c995b0b9429a8cac9c5f096c422824083032d3c2d98e2e809306040244e818d5e26d44cd4787936a1e1a73dc5b91cde2d0a731c1e117cd14062ed844b0a01392e485835d04e51b9650786e49c6f0a9419c80f107751b4e17681b489231b4c2488d65087d378e43b8de305792e2e5c58b429b5f36bc5a24e278f7a358a6eac75905ee064a6e7c7bd1aca360a6d7c72f197136b63318ad30b0d25be15f88a912dd1a0e34185de8dff1bfc5a146838d062d126d5cb4119ca2cbc3514d0d93ce345a3b2c42d003e0a9436446ff878e0f0c37f46ef88161bba341ce790bba1e0434146ef8826296a2f5c6ef0bd61d925cbc9e70f792b960e081bd0aad26ee22b82ad15c9031671b80c5172d0f4654589ba879721dc1e583d118c51c963928dda9963224c4d588ec99332d1433f8ae30ce52e2614a8cf880cf36f46e5405f80ce017a0aac155092235946c14b579cc632824b2c5f11931233600587010fe2370473d48a592ca2d0a442c8cd1a19217e6e78b3e85df39c417744939d46124a395cea30e55108e75184228ff722943fd47e7914a3a323dcc85f0ff510366ea840c861b0c346d64701861a36ba005c30d00150cfe19f87008f670cfc6d546d396ae1b4a3cfcb570fcd05560aa86d289ef1ee427b453d8a7a389a3b8c88505751afe205879e86f31e9c65841db82c2076a055cb8916960de409c89d6802b005405546bd8d7e1eca093c2d30d79045608a8126851b12841464405880a1dc253bc2e514ed285e4858a168d3f1a7c5a14d15922e345205cc6c1017135ee48b8d7a9b0f392c5a74283859e0a0a13ec35904f92a2635d8b648ff32b7c544403785aa00da094c129169d170e48b87f882bf057c2e1474d8e9a2d3a32fc6df0bf61c4a291c65f167d106e20d852285270a9414949039206361a08dc173023538163ab89d8934727445fa89a296172fd45e848c5918a245458544e18d8e1ed42708e8100123812740cb5b1a8b269c2b34b35966a351230ec8c90c3931664648c589cfb2d2c168837899331fc464c4e7b9a3a0c8264ccc99064139e65418e77919229a2738c1550fcd39be09e8bbe9b8336d43978dc09663)) (q (ReplayFast.packedGroup 6 0x19d46e3433b96961b1c02081611b4a35bc128833b05d6272c4e98703186221a43d38ae31cca22bc45483d71042206c4488cdb1672353c500433b9696103a19acb4b0a7639f436382b1086e0bac33a8bb9167e1b1c1288161169614ec73e82b1002e0cd45a582b10a7616bc59f804111a618140d683e712ea0cec24a8bcc866b0bac21a8b11175a0cd221bcb4b086a38645884385961a22546f2437d802e21c2189c04510e109865618a9683cb056c49c4171970a36f20a5c8931356063c0b88a7b119223ba07cc60d041635d200ac015029629ec07c826103ca35542ea42619192056c53441e5919226ac4a68783199a2d020a5c0f914f6005422a88c91356224c5a58df907da0ddc6d38153075619042df83af0d8e392c69040f986fa0d640ec827d0b5e1e9c39780151df21e7c0058b3f009e2d2c29d82b102962d2c59f8165186229ec22a88c916960fb41be835904e616bc73081d904fa03e442287570d2503e653d845511922d2c1f6837d06b209cc2d78e61056214ec0ec827d0f4e079453d845511922d2c1f6837d06b209cc2d78e6103b209f43d38841109203e40c7817106ee239c44484bf0e9e1f4c367838502b621e45a040f984b60df41ac8273002a3be413e8f471d9e17fc75d8cd10f3e002c2d78d9f061a1fc45a5845507da39a46e086eb0e5e36d46a884911b5236f46e589c70bf220044048e7f1996059453d89e71cc2165429d81d9167e013c3fe87551aca25d421f8d9d0f7a36046b18edb1ce63bc47438c351a262f0470d8c1d1e9e3da4417801704962d04672825f04ce34e407c862f1ef226fc3e887d70fd23dd436c8603082a163c34e87dd1eba399472e41e58d261d3c60b81590a2e387c0f286450de2000c1bb8b6111121b3c71a41e58f4e145c70f8e550de204fc10e881f062607942a5414b9f0229ec464850519e629c45348d65061e35440ad8167087e1c044f3897519421fc40e782611c3e145c5c38af302961d6424983bd02520a0443f803b033a09420a5ca7b169627f455682790c3a0c9421a8a9b154204a421b865102960eb2249cb6f1c690ec628b821d075a053c32785e1076222dc3678bca84c32d2c29d816712ea279c6688d65087e39fc13e8f4706b217fc7678ebb167e3ebc2c18d9f0b2a16443048dcb0872271c2fc8801101209846da87bd1ac636542498edb1de230d45e08753183a386c3f7882d1682339452c8d390c5d0986158853b18a2098241fca6b13e905660ad8159107d1a4e5a583590f4e27dc3fe86931112063c0b8881b11ce26cc25fc9a708aa0ac42d789fd08da12fc36785531156145c0ad887916811ff60b2845516960ac429d85af0f4e22f44fb89fd07ae22243c4846d070a04bc0ad8e6d14123104378813f14d605d40f28c470dbe205a1c2c6cf08aa2d2c158853b0b5e305c1c2446d8f0631ea1c2c5171c3e38d4496437d802a0df44648a7b0a0a29a40ad8bf517a22d021bec45506461e9c35c4377831e0df210eca6b117d067e73987fd0bf2332c24988011db611b200ac015088a1e9c0cf86b919d10056027819f043a29ec1bb8c3706d609cc22e8a690a0a056c5a08b3f081616bc1b58dad14f621a434889d1169630ec4eb86c70586005438783db0ee22abc636421d8f4e1ae20cfc27d176a067c4498ad10f6a16bc1b58dad0b46283c53d89c5121630dc579821d0b5e0dac7308b3f01620e1210ecd0314e2056c10e88f310c22d0210ec279043a0c941d885e1153d067e61b8a7b157a16bc1b5804f033e013c49d83fd187524ee2d7836b0709067e2c68e611a06059c4ba8b3f1276102c1b58251033e01ec43d8163169512f60ba84bc870b30dc53d8abd02c20e1207ccb3f11b22c9407c8ca6870b2cfc128804f12ea0e145a54bb586ee0dac1398b3f1276160c53d8c3714e22cfc2a1836b0b5e013c0b0825112ea2d2c1c2cb3f0816313415883c3070a014a544c7210e1d1ade5a586ef0f4e0dec0ad8c8d056216bc635817b009e14ec4ba835911922a244da8a7b086a0ef419783b300e21adc43f83470bf62ed45ee88ed191f205c44783d68d6f2d2c15886b7065d32363d8837917ea233c5f089d116810986244860d03860982635c2630dde013c1bd817b091130ee72c8b4a986f35f45a5403996c600e204ec09d023107f617e81fc93f30bf44fc4c3184c6094400b81e104952ff63d88c5897bb013c09f81b497971a1415d4825904a32825e2c6091b5d1a7e027813f0d3d2ef64e98bbc976b2d445fe8bb4977b1c0c7074bb79ada3432402cebb10fa3b6c647880519d5104e5cd815b08252ed60c78c3a96a3063c5a84bb183c2196c4384b91829205340574b8593ce32825bccc771af52da628b8ad317392d1e3978dca8f631ec43c1837a963b0b942ec8e508ddb0b943764b1b9a261caa567c8931b1d2aee58686631c992a2e4da88c9134506ce68987ef11ea06ca4a6ca7b14d123e64648e3a897312e415346b995a61ae2451c41d00f60e5a44ccd950925220e6508d8490fb39cc05348658ee20afa42ccca10c111d8e2dc8e6e8e9737cc1ed41b383661aa237cc4510df11ce62d784450f1d029e3f380a68ddf21a45a04109986a1f9c08446e995c6363417e4695969e16bc22a878e873f0a642cb839e8027004c6e64669885611021cbc2990b2e0e5a323c149029a0544075461782c2) (ReplayFast.packedGroup 6 0x241a055c2b1085a14ec197840b06aa25d46268d1909d233fc0da803b01de01ec05542f182b6013c0f78159908e1ed4377815917f90ace0208a10833f19ac1e683ca82b7056c02782f10566067a178c53d14f50ace0ad81670f6a2b4c64f8153009e31e44ba8355169630ec21682b11c260fe41408cbb065d07be5a5853b1cf9067e59f825082b72d046d2815b1425063e3da87c082ff272c6a2415b82b61e0c3c2851718bd056e0ad891f12420f6c509415b94261ed45a086c7009e054c0b38b4b0a7625d43c28783056224d40c78b3f168209440ad8167169614ec6dc88c9159205fc061418f95a6030c2ba85730de2232471a8a7b07320ec20c1c3d7030505464268a8d055e14fc5144023804a008c08e4147828e052463f414f829e054463f417f888a1914632415b8f0621846fd415382c200545a787b5018a31dc569804f1c662d2c29d874706ba03e2062cb4b018a0054158853b085a2d3c56987b5009e0cb42b5815b0f060742062c01516822d2c0bf8073969e05f471982b10a761ed459f86c710d20944569804f0186369434d898106ba247c4908c9f07b60e4c00b88631092054c59f82d3008203140398c8882a729ec464889f12ea054c29d86c710d2013c3a78c2908da04fc4038bdd09fa110c25b81c1162237c4633415383a20b040a98643031e10d45888e2100e213d40ed418f8ace1afc4d3855304f609e44748895031e22fc0d6813f17ba2a1443f807b1a09063e22189e9143105fe00a8b4f0186247c49083db142505f65a78af71b0d052e7348d730dae1caa07dc17f1839017e75d85ff19b1005600a805f03c1028e6318caf10ee01f41f1839a80bf2d2c59f818f14ee063c5a08b4b033e00543d7805f16022e8c114869e80bf3be402f8e6919a21e7c00a872f168236940cf830f075a026459f8b4b108629ec73288c9031e052c75d887d092639cc3f3800b1b6a1fcc3808e1508721ee408b8d650d8e05846a8863d13ce3b3c1ac85ff1db6200c7788c3508c639fc7438ce507fa386c60e843b1052028c363884315a6387c0f481e70582056c5eb888481470acc3eb87d101461b1c4348e651016104c5de81ee814726fc0518cf719ea05f437e80fb133626dc1dc836683df26dc4cd414b95c6052c52e80af02a62c74669418f80be124c73480151682369404c8e730f3e1cbc0cf830f075a1f9c0058db50fe61c0470a84390f72045c3638b4b161e23244348e6514f6210c3d78f810e3e079413b8e7f152a387c743818f119209dc53d81e50d8e21a4421854b177a27e20c7cebb10fa063c29881ef0d2216fc4d141ef967e102c1b08cd10f3e1cbc18783ad01323aec43e8e731cfe3a1c3f3800b1b6a1fcc3808e1508721ee408b8d651aa2279c76785ff08263b6c4018ef11a26386c672846501460eba0c7c8691cca2c2c76785ff1db6200c77881ef1a263a5447a82f118fe063c6a382c90ba216ec19d45bf934e38b21d7c463137e0eba298c86919ee1cb437b8e2c892726cc3fc44139d2a0bc469f818f13d20d9a1fec7ef1a26028c1f5cc191a7d0cee2fd833485673d447b48f511f5e17943a041ef9f02013c77c8c3508c60acc580841317ea1b340f742b39f5e386c60e843b07d5028e6cf862e80bf2cfc5a5840f167e01045a58015009e058412882b307da0b4c051845f083a017c5e742b396822cfc0cf8b4b05663694363825102c2013c53d88c90e3e2c3c19d82b1141210dc58688dd13350cee1ac841d008214841cf8db919ad0ace0cf8b3f05660cea0f7c68f132e26640c189c903dd07d60fa878887d717943a943af9f5e3aec76785ff0bca1f447a3841f1ad10eb63808e151b110cd61ac84e91755067e5a086c7066a232453d80150f5e2cfc43482511696067c22a83ad075e0eb45a0819f009e056c3c1838316150ebe44b8229002e07840f481e70e32302430b8365055a2fb40d68ba303ee143444a85bb0d2e1f4c1bb883f0c3d0eb60cf8455169614ec00a8b3f16821b1c12888c9009e16bc1ac83830c8a3714114801703d21c6411d86170e7e14442838dd905462e9c42f899b19762eac4db8b09057906b640f83ea833f232453d8f8114d20cd4734801516822d2c29d81ad167e09440b0804f02b61e0c4ba819f16162d2c29d85af0562371461d842d065e275c1fe8cbb00c614c20cfc6c702c22d2c3cf800b0f6e354424887010fe238543758d89167e21a412880991d7616bc1ac82b1033e145c24983bd045216f20cfc5ff10fa3b3c76d8ef10f7217e44018b4b0a7625d473f8b3f1f5e17947a38425075a0bc41d7819f08163be21d7cb4b0a7639fc59f81c100760bc40da805f033e02ac77c43ad85623d742748abf15562b0c54b8ef9164a2dc21d5cbdf1bad0cd600a8b3f16962d8c20e804104a2017c00b81e71c2d0b7e22a82de835b00541d58b4b0a76013c73e80151682013c3d78b3f0d8e094433a8b4b0a7601042d78dc505620cd421b89011ace0bac4db88d318922ee402f874f035a31ea1d5ca7b1356232452e895b02a60ebc36387b7075619042df83ac875f232453d8a5d02a626ac4ad83af0c9618fc6fc83aa8b1f2d8c01341ad835a21ea2a5c84914f226b225fcd651b0512565498a750ee50ace5a586c70c86013c42184951ade0bf460882b3097e2d2c20744bf85d612fc29a8436897f0bac21b8d40892b))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae12883590b2e0d8c4f840538212014c5a78b4b02c22d043638263026621a41ac85b3161e02ac07c88a5066a013c3ec420f9396269c4cd40859d9e02120b3c3491bc5054621a842d05d504265a582f3056214ec0298b4f1b8a2d0443486c702c20424128816706b2054400b820f008210745b182d506f6385c35b81e905c201ec4928cb5009610da107cd5116a60ebc0b3805305e6367c1868dc102a23be42ff8ebb02122d041f18f4700161cbc6da87f313ce3ebc7c08ecf1cd21bac1078d5116a6002c3978db50fe60ebc0b38053169e0bcc6cf830d1b8239a437581511df20d641f18f471eba2d044f38b4b1f5e3e04767884714ca15dc6b2830f1cfe04a41d88da919ca332c65e8d3f0f7236f46c18db71c4e2012107ccd1092236a46de8dcb0f7217e44008809092236a46de8e690bfe3aec7ae8ecf1aca10fc3de8d631ce621f476d8ef1041e30d45968bc11ae625ec7b78f7113de136c69c83cc82a3014c5a78359021209441d7816105e616bc5a582b10a7637145558e131562234c4b489d714f607641618a6907b622246bc84d502a213a20b3cb410d8e042412883e300a62d3c5a58167062a005c2d782b106b223244d58a7b11260bac6808abf06fe0e24072437b826a33c41854315875e0f8c0298b4f16962d040848167002a2b8c2a586750d8e21a43d382510b5e0ac4216836b076617ec00b840f119226ac53d889316da3404476827b0e121c4c4e9816d10761c8c409416795c619d42d788690f4e1ec41bd8315135e10f4624878507b60dac555840f12ba222c4bb8b7e82130ebc5a0886907c63d1c0298b4f05e616bc5a582b11eba35445a9800b0e5e36d43f989e71f5e3e047678b3f199e211c5978491002e3594380843f1b8232846de8dcb08720fac75d85ff06b2367c53287bd1ac61fec2fc88010212279c6a884911aca10fc6508dbd0f7a358c2ff8ecf046e384c7348cbd19ca39cc43e862f1db635cc0b341099df21adc4048d4b078e32f4672897b0c5e2f0473a810887d721a43d38b3f06f6005c42386c70cea2b8c18a89af0cfe10f45dc893d109608dc5bf43af968221a43d386c702c22d2c29d8053169e0fac1fc84130ba6172c11788c901471a841ac81610b5e0ac429d8c47066a13a42fd83bd157e376c54b842b13362e2c27289b7027e028c6d1881685ab01041d7804d05aa28f2209cb4107f20f8c33a86c714f6224c69089090dd20f6c49c43fd96c611ec01343f980a62d3c2ee43eb82c2014c5a785af16960ac429d8b3f0bba08bc1ac8c470d4213a41de857687c7014c44e43ad89d210d45d942f396820eb44648a0b173629ec50f8a1b14120bcc3a543cd99ca18ba1d8c9e71aa2372c4128dbc86df051c1b743ad80a622721b7c14f18fe34fc6a385d1078e16ec5dd433788f211c4735431590d20cac3d88b30846f10b41688c9c810b213c0428eda84333b3c2ff8800810b021439541b39b6a1fbc68981b30d5205341f541679d9e3b0c427873682b309c417c40f181120f1c5d5408b806e10741ac828d02362fe2029cb9b02ce1e143c18b4b00a62d0436385171c6a022c1318133015608dc29340ab961e17ca045c1670e7a14ec15885b90be60ed406182370116396c43d4057854a12b2029c0531b4a2d02029c7b500a6015c5a088690d5a1e0c3c28b6880af014c5a58159015600ae3da86bb056200ac1aa87b502c210b4158853b1682364c48f8935189a01c45df83c3026a0af40258057065d00ae5698c9f162617ec5a0802b18ae21a43568d9317721ec453687090e261e14000891f12fe272c38b81d1170e37142ee853719822abc54840ab80a61ed45a088690d5a1ec43c28c5880a7014c4218e1f0f0a2e6a029cb3f16961ed429d82b10762058c00b816104a22b4c1aa8c9f1c262aac05583b101e20d545a587b515a6327c5558e13167e094400b82b10a76168c20583c3071227ac02981350dca31ba055ca7b1192340c28280ab0f0a012c2748135171a12dc26a8517112a07442af8e4310f5054609a84b681e32d2c1d8842d02b22cfc5a080f106aa102c464825102c236e43da83ad13d205444828061050103c659f87b502c62b541b7821904a205846dc8017085a0ac429d85a3193e2a3c70983b3177e131c09f81350732187c56e89f10e8e018c0788911066e0cbc1ed88d3034606ac1578907049613dc0218b350d860c521d8cb4b056214ec59f81590f6a005c0b08251168221a43638ad3193e0bc44648d030f061e1428b81d10e7638d44508dc5157e2cdc09485fb0e2624741408645026a1a844ba845b0ae612dc133825f009a0ae426a84cf05f20b0c44488fa875f3714616438d8e5235342dd838c875b2cfc464825102c236e45a086c710d2005c15887b50f061e1428b891b126a38d44508bbf076a04fc09a81390bf62c243a289f1120a1c4c002826918da00d40734399888a1bc21c6ca2904a205846dc84c713e21514002813f1a790dbe1b7838d13c204e45df42f186ba29fa10cc91310c1056e61f8d3682430944020812082b31ed40278b4102b61bbc356817b169608645a0815b0f6a1bbc35682f11696013c0ac82b1085a14ec197817b12ea0d54158853b1afa10b45698a7b193e313470983b51a3213a41a385fb17ba000c64784d28433098c244405786aa0ac42168c4d1a3213a42de80570432) (q (ReplayFast.packedGroup 6 0x3da21c9cedd1de5002e00587f286fb17c43f9437380161fc21adcfad10690d5e7d687c2867f3ebc41a43379f5e1f9219acfaf0f850cce03f866c862b18dc31c40178942005a084c7810211019e33b806686271abc54542ef99520aea167c5bb0dc9030e30680c2813b02745a7412182c20482153c7ad0d7109861ac84ba84971ce45a74025804a1d92092c4430a1504560928114840329f4100423d86ba24c211dc18d083108e62e682a6845f171c18a405780ae2d2a024c2e9009108a60c6833e81731eec05c4037859e226a006c00d006d063e44c8b4a831b12443d9418986ea0ad20bec53b0971057e63f86f282a70a5c19b410f85de345a06cc9631521014e2fc8802802b005435d8009168221a419587b10f0a2a2a00acb4110d22d2c36380090d221c940b0825113a214ec00a840b12ea014c3f1815307f60fbc1ff80d9031d041e64b830a81c70f74459401580122d045e88915123200541ed8b9a802b00245a0801517d22d3c07140ed80f6041a071c5db176101de0c6818901c500560048e330f4e2d2c5a087e304ca27443638bd10d2221a41288053122a24643928161002a232447c83db0d1a196c1178a67136e20e464a84e510ee04fc03b40c98f9606045d288d8818706d4272813f0dbe1efa03bcda303ed01ce43d84f30571005635b801480cf2aec4fe405396821b1c1f9404583ce057a017cdb50e5e019a015cc63036d00260298009168200ac434884508aa2d3c3da83930d4a229a015cb4b005e00ac029800908aa2d3c3da804508ae116438c807302f22d045698c9f114e0d74714886902a60ac403b85130a5e01ec1ae82510496018c5d58b3716ce03b435084e880ef01ec12880450a2614bc0bc822904ce097c2f189250cbe2afc0768a9d078a21fc2748659019101ce02984fb001100be029800908aa2d3c3da88a7123e24845a088470ed100ae004805308aa2d3c3da8b41167e229c48f8d92801300246d28b40802f226c0134009802e002439e8b4a8013005c0158045005e014c3da8b4b001215b40be813915cd00265a0807300a6144c0178b4b10d2005c3da84010012030c5a080771192144c0178847136a184430a87688187054c08780170562014c53d8869005e1ed420085130012030c64f8921123e2b9c30f83db027e1e940d681d118d20872087c2b114f614bc2d786670962191409f81ad043a028e0018b61066a10d42fd8a9680ef014c5a58a7700572d040178b3f136a144c4238077169600bc00b80530706013c01540778d7a18543b4402f80a601cc01783ed169500be5a7807300ee00bc0f08312805f005c03b8045169e014c5a58dc5005e0dcc1b88718805f2d0443487a7002e2d3c2d7805316962b9c09f81ad0962371403b804504a201cc46485130d2a09cc087822903d208ec3e7873f0e3214442838dd901e622540518a7b136a06a401740a382a632fc55240779682005c28988c11c5600be5a7805314f610040048b4b043a12c200bc01716822d2c11c80c3123e24846c38af100ee124c56980530a2601cc00480a303be077439f802f156217b211cc07703c22d2c051c0770a2601cc004837d14f638ac25340778a2600245698b9d123e2484732884307b622145b4401780e6014c00b83ed1695005e5a78073002e0d6424d4017969601cc191805300ee005c4d58a7700e62d3c18a8535168221a43d388c90a2605e4114823b0145005e029800900e623245a78b411cca01dc00b823906b209ca11cca7b03ce07a438c80f3112a06a44548b0c80ef2d0403980090a2638ac5a7835914f621a43d385ed0e1a0f82039c07700e61cf45a5418f923a063a062c795106d01ce06280530bb62d3c3da851300ee14bc11e822f001205e45a582b1168221a40398a7b1b0e16ec5738c910c3e04fc09c81ad02fa2d3c5698d870b7621a4061821d188e26242748260831f20e415e417d86ae0d6c38c407380a601dc5a0886916960ac428985db169e2b4c3da85df001205e40618a7b193e248448f8ae70c3e0f6c6c9813f185201cc0d681d10c520872062c0530bbe176c5a78513167e26d430a8d93168101de02983ae805f2d3c1ed818e8013014c0178009169500be0178053119210043d383cd193e0bc45a582510a2614342978a29113a05e453b82b11642187c243848d09162ffc701402f969608e456983cd005e014c7148aa70f4e0bc46c88077119211340bc817d018a143412883e31086387c28a83330c4a362c3bd8c0d0b4216ac329825f1b720ee40218adb16d508e60298b4f00ee31840f381e90a1a1f3c5a5417d969601dc0be8ad308262e720bec053089a0f340178b4f18c2079c0f4871880ef08e402985db02fa08bc3d38b4b168221a4029852f14520f340178179188e01da1e6c89d079a2cfc35d89b50c2a364c5a04413923e364c5a043cd879a014c2ef805312a62d2a1e6c05305ca2d2a0c7c18f07990a9e284859d0842179a03bc15f0a5e113438c835b0bc601dc2fd82a713ba16ec3be43f980f6164a1f5c62504f90e3667b8cf518320e321f1c1790a6a0ba428043e18d2e351a12bc1bf04ae34da1e6c7b511920f6c0bf8a4f0bd50ec60db8421082e318a1d7c5db02f90e264568ac912090dfe44a87cc869336146cf8da8862b14441f042f399a21aa2029c0531b4a2d02084ca830c4e381a07cc0370519) (ReplayFast.packedGroup 6 0x4fc29d86f1002a10041ac8033168204440bc85db0c92398453e8be30b2a1b7c133825f035a1d5c4fb80e31c6104460978b4b0f5a16bc18e813f0a761bc432282b108020d645a08a7d054e13bc5668bd3159204542ee85d30b96156c5ef8dd7009606e421a8abf02220cbc1e081cd069a07da0dcca7d14d21e0400a8acd0eae0d645a08c5d169225143fa81eb1836222208aca7d025e2b345a5853b0de216bc18e873d08021d5c019827d0372306c45e8e31016204520fbc96b0b3107ae24584c31bc906e600a8945025e29f45a587ad0a761bc4200875706b200cc2d7827d0b1a2f8c7178c1b1c62165413381ff01c72254071412f969614ec37885af063a1cf401983590b02176c53e85dd0f3a10043ab8c07117a27f44648115948a292453e8757168229a444487810ef21b8455489790d1608d41078505053503e64808c04818b07a40f380f8806704543bc878114fa1d5c2d78b41006619d457182fd0dc231241e7888b182211147124033822a1de4176875703c207a40f387af16820d64062855d08b621ec32e812f169614ec158804d0066225412e89ed11122dd43708aa9078e1a2c1288c5303ea07ac21a830b0da60cbc26d8c0280673aec00a81e11b3e168c1868dc10e5e36d41be8de11a3a10e40f381e91696163c73487b90bf22324062887b009a0ac429d812f022a0bb422d865d128a15f42b68ef908aa3e042228f470aba0d642ff8d650f022d04603825118a613ac1338bb707be21f4401880903ee135c24f84db09b2134456b86d317be06e415e8033107626d44a841f786b217fc53e85af061607dc09a80030c6a13a44748abf158625c20fbcb991eba3dbc1858827027e0cfc0fb84151d9e107a097c0c50afa15b477c84551f0211147a3855d06b217fc75d81151aca1de43c08a7d002a07846cf85a3061a37043978db506fa378468e843903d2079c5cc87af1eba2d047b88b0d112a37d45ba83c7039637bc1ef87fb0bf22d2c2c78e69111221f43708aa910061a2c4048827067e105419a87df1ef2337c61a898f1d9e2fd46ac833316f903161ac81150ef21e0453e87571682100406285610a2e04bc5a5853b11921bc456484cb17be2ab405c8b9e825f04543c08779018a145c2b0840106b229f43ab87af0b5e2d0450089fd112a2dd41e38b4b119205f45648003111e1d441ca4115825e152c3d7812f15c628945a08675022a29f43ab85af169614ec15886f118f6132c53583cf097504be1ac811514fa1d5c0f481e7025e15f42b08ad3169614ec37886451192132c5348c1b0e7e22541428c2f1cce1974024412f818a29f422a88c914d1045608a8ae30eae0f4208aca7d03d2079c08a8e31169614ec1cc88c9090629a4566873f0a0104561ac8a7d0eae07a40f38b991682179406284550aba116c43d8b0d14de197459e88950a862dd45a5804d1112223c2de8b9904aa085408a812e8b7b314c2de868b03d606d41ac887f16e907ae0f087af168204fc09a81eb035a2e3c73345bd86b22dd416087af05761d0c09f887f0369168e6728e70891f1c0c3838816825f073430340c59732179420083590b5e1e3c2b68a7d0eae07840f481e70f5e2d0449189fd169614ec00b831d0de204fc5228a49119208d45aa84ef15520314370868b053621bc28289cb134e26740ea848f0f121e2c3f640c5973217943ab8a7d08022d2c29d86f103ce07a400b864506b216bc3c78b55063a23246038895018a02b43e68a68818b1ebc3ab8a7d04a22d0409f84ef15522d2c46489fd149a0ac4603889512460d642d785bd025e1a2c2d18bf503aa1e24339881f15322e7c31a8071018a2b1421a85f7136e1c122dec0150f5e04fc277892303c22d0425d82bf035a1b7c311429b827e07d43be88171396206c14d45a38b461a1421a89d100e22e7a0fac1f5041a395a2d1c68b154617141998e23073915b65cc81e903ce157c5a5456b8d0e2a222afc9d7156107d640f81f48aa73e043ef454b888a381225dcc49097515160a18c490dc212ea29fc75f06121ebc47f453d8bba274458c445f88be349229bc6cb1552314c3b087be8a63177469345278d96083a28ac9d111922e6c4628b170ef21b04289c73b09721e045fa450d82f205ec5344181986a337c415833f05b60cd43ef8f790f9606045928505152d038e0718b9e8a171abc5b2450993a21b0448c873a8a0b219c4378b5a89ef2fbc3bb44f58db21232279c73f12a5137635789b50e1e1b6c2f441f783c21a443d781eb03ee06b427782bf0fb6131c3b844d39e8e278a246c3370919131e48c8cfa89772aa46f344b99506232453444ad92662dca21dcd951ce6086474388091a26209c042843a894f31243fa4419882a307c20c833487ff20241ff4167857a012c0b343fb86b60fea15bc2b70e42137224dcec319c20cd2249c9e71bdd124619a82da887b0cfc21e448d866a1052244c41d072d043e4f3810e88f7200423d4487999620046c0847b9012263c4138c35189d10f621e8414883310643ef443b867e30d421d841488db2e0c19a44659ef20b6c21ec7df066910ee4be833487ff263c1ff441f931e332419a44199ef2104e7a783ae87ff209c61a835b19be0fee16d8f7907dd0fce1ad8f79082a0fbe3ef835687c73bb420f43e18fba3dda1eec43b10510f3621d8f6887732f0441443af9782))) (q (q (ReplayFast.packedGroup 6 0x29f401881e116961d5c1ac85b30a1e198c4fe8a39095d00f600a803103c22dec01e80310b66162c0f080cb0bba172c2e980330a8600540f08b7b16960d642cb836304c62d0454188c91cf214343c087790dfe145c564879313d2164c4d387a100fe1de43c0851709c623245498a950f5a2b044ca82c518e62b2c370885110ce0adc3cd88810e4e062415f403d97e22322018c0331682050c0328af70f5a046c032803302862a0c464811d00662a0c0328b4b119214342718b4103721eb457b814306b2150c54980310bb617742e985cb0aca12e45e98781158e1e4c56589a7132a141445788150bf61a2c3488a1d17560aec3ba8579039a235c46d8d4717ba0dd433240318066050c0328b4b002a2a0c4648543007a2a4c28684e3168206e42cb87ad15ee0d640b98a770472298c0238015047211342a188c90a1a165c3d68af706b22d040f381e90ade189432e873f025e0b040268049006225142818c010a2e03da023ca2f10e62f8c2d586df008e042448f8881158e1e4c6a38acb134e0dd430d8b5b132a0ad2084c0330f5a2bdc4978a83119214342718b410372050c554817f132a22bc40a868b05761ddc0848bdd0e0626dc0e68997047a2ad418d41738066050c0328a8317a6317a08eca730f02387a08dc75714fa38c470f86c511a21e043138a73023a2caa07bc3890086379416480a5112a1b7c47488b10ca9022e30d82b4807b00cc28687ad15ee0d645a080c50912228c045817300fe000c4398403058a174c2e58bd3162e00f444080db97b6351a032c0db0bb61c7c0198a93113a29f406d85db0bba2d040a188c9097208d43c08d5b0eae198c5aa89fd155225e415d8a33140e280c107868b0a0a203201ec59706b2022c20e829900960d0401e839f039a030c032852b01ee3792023c54306b2165c1b18b41058e1a1c40f8b151162316c09f867b036e011c02681cd057a2dd408d81c9038e0a3c15c8ad707f105ce1ac88a3011610741cf804b06820e8c1d3832e81b700545a5835900662d042f280db0b12160461085bb03ee179406d8359169600cc53e8757184227f450385810b7616245a0814316aa2aa40d880331842301c44a8143168200546ab81d505761b8444282510d0e1e4447f81730cb906c60d887ab12f21b84442868702c223fa0fbc0e317c61b7c0718a7d0eae27f45198a31124606e40a1823516aa2aa40fb86df0d161eac0fa8e0118b507de15d86e10eee29bc442804f0a6a1a1c2b580c313960adc2f741d585861a2c59e88fe81b7179453e875700662d045a581b902860d643d781e703d216bc00b855f0b0a198c5aa83e5119208d46338aa9112a28c451981b101c6036c05687cd0d121b8434581f7115218d40b688af0636219c28281d51176272c4cf41f7903e19bc18d40db846a232453e81b901b622a431a854502da1a2c03941b990de274c111407380e622ba0d8c235119229f454a8a03140e2c5445486350a8a1a2c408816d903605b445d88e6804721f46c083df00461e5c6f7411d940e2c5208ac16d132a083c4d38aa9111226c2071c1791a0d036e458807384a2314a019cb4b1b8a036c019801500e6116c2b9865d04a21e42039c0e301b62d04039890b0bba320a071cb4b0b5e0c740398b4101b6242c019801501c605e45f181ab0706320a071c073168219d45a585af063a04fc06d87ad09de312456a80e3006609f2071cc0711161fd206dc89d00e61d5c4ec407380660054071845d08b61974039857304a21e42039c0e308ba2d2c06d826300ea294403940db802a16bc0198359042a2d2c29d80e3088a29f43ab845d08b6197408a849f023a038c00a85af00660d6410a8b4b056214ec2228a7d0eae117422d865d0cc607642e980db01c6115422e845b169616bc0198359042a127c0ec85d30a7629f40e681b1002a197426782f9128a2b3446441b189d2012c3698a691191036e5ba889513f6135c26d84d101b62b3446440db928a22cc56b842b17be325c06d804b065d04764fe8c0709ae136c2688895023a0f04274896b009614a40e681b0823b2dd42ac82510f21045600a803306b2038c222845d08b6197475d85a31bc207fc60388951aca2edc38088cd1b8234744e385f9022a2d2c29d82b10616005401980e30b5e0d6410a813508aa116c2228a7d0372301c44a81f7034206ac133845d0cba25147c08f471d763d745a084e905f20d34197842d04a2047208acb750ab204520fbc53b06b22f8c29481f70ab22dd210ac5cb0b2a161a0ffc01501c6117422d865d08aa111453e8b4b0a760ac418581b9128a04d409f8f6f0eae3e047a383590bfe3aec01985af1eba168c5a08de10cc62b640ec8c270ba6172c77c81ff0dbe085c0d581a11aca2edc38088cd1b8234744e385f9023a2dd456188950f7e27ec12a87ab0f5231242538bf102820a1c13c8325153e193410a87c484ab1efc73f8f8109de205c3ed8d9f1b5236140c788031012209c19f82db066a1f7c7bc8cdf186a263c767894f12ae131c5c084a6842b255c66a411d9cfe3be47b782b10a7617fc1e382f909d204741a689c3065e10d41d282151d9e121a10ace690a160c1c1fe41ff802a038c22e845b0cba188a0fbc53b03d7073472284e883732b34464412f84ce33f208ac2510f21044617c8ad70739038e464812f16961cf43d685af063a) (ReplayFast.packedGroup 6 0x1a5413081e905be01945a587cf14ee0ac401e8d25063a1cfc07985071bb222541c58381071e2b0c04a82250d96376c387857f01fa142c03b409584a205844a2862309ba2d640d580e90856042c19c40659d7600546f085a30046354467281550e0209446e88dc11a3a23342d78d9f1b5236143fd85f90bfe01741ac809d04e607a416f8e6910fa200c739889d02c229ec22a82610a5e08bc7a3872f1b6a3d744f38b410dbe2f6c62989cf1aca02b43658ef91b0620243de87c91ae63b0c6b88c3519be20ac5a587cf007a1cfc3e68c470a0e34b46ec889500ca0ddc2fb8b67032223a2032cef91e8e2c947bc84f50a163dd46688f631aa62e4a02ec023002a05841ac85af013a019422d8d290aba07a404a825f04ce3aec6f085a31aa233940aa870104a237446e08d1d119a367c6d48d850ff617e444e8f470e5e36d47ae85ff13ce022c7348e7310fa200c05281471696157c77c880900b9029675d80151bc2168c0118d5119ca055438082511ba2370468e88cd0b5e367c6d48d850ff617e42ff8359013a019422d809504ce097c0b08d290aba022c734887d100639cc32e86d1006a07a43d786df1f0222747a3872f1b6a3d744f38b411696157c29d82b1009a3be41bd8809014a14ec7c08f5d029a06b46ce813f1cfe3a1c6898ec31ae230d466f882b067e105419a87df1ef22c940e081b4814b2c8c413833f082a0cd43ef8f7919be30d46b88ec31ae61f2425f87bc81170d64128816108360acc181851b1bc9019600a832303d21ebc44e84011d7637842d180231aa233940aa870104a237446e08d1d119a16bc6cf8da91b0a1fec2fc8f4706b202743978db51eba17fc0b089e716822d2c2af853b063a163c77c86f11cd239cc43e8803101201940a3805c80cb3d1c77c85ff100620240aa8da91b0a39a4739813f0a7629ec7c0872f1b6a3d7475d89e700ca1b7c6238d65164a360c41387bd067e1f2420a8d73093501960d6821c80bb39a47c08d651b061ef43e48d731d8635c461a8cdf10560cfc20a83350fbe3dec7b18f4f183e1f5473f89be809320ac35940478a6e2a5a019c8b11a8e0afc58082c906761742011c015008e00cc0a18023168219d462481e116f60172023c0230066012450b80468093008c638404780462d2c03281790bb6112c09388c9150626ac0238001110e2394021808b0c4a3182023cb4b00ca2d0401980230bb605e409380490896011c630408b815a0ba461940658066050c0118b410cea312402ec75715c629f43fa888b14022fc44848a050ee901663488b010a7d01264d58a83028619d4624895f0a89011e4d58a8303d21ebc0a1867518921b84612877705821b8c1188625184622541eb8369008e0afc3af848f119624a4495831a808f1a1c4588a250df612b2018c8670efd008e019801506b200c4011826303c216cc5bd8075008e15cc5f1817b02ee2cf443a8001145a1d5c53e80e313fa24e45038a0319021e940244047802a01642ee80310ab2174c0198359004601d40f08b7b1682011c53e875704c616cc5a582150972232438f8515046a2c3c1768a950dfe2dd45d5889501a217ec4fd8065026e2fbc02e86cb041e17bc10d88670e2501965a582b9009a082a02ec2630c45016600a802303c2098c0b08be2808f0d6413185b303c22dec03a8b4b042a165c22984511a662f0c1b18c23167a19742e9804d128a092425c88c90ef22fc42a186ff09ca0c5c0528b75112a11a4238804701e22eac02e82bd03f6269402c8a27049e2b5c334402380461eb401885730afa00cc0a18b41002a2a0c464850d17c61b7c45880650066008c0188a830286112c5e98c5e80cb1c340758e1f0c861b145fd40238062008c05680a910f5008e00a8031004615642ae82510f2100f62a0812e804700c422d8015004600c401e81790bb61184694403d807a39a40328235119229f4019863d168206e40a18f811aca022c2ee8515097209dc08a8ecf0f02032c5f88a5f1436287c58688890fea25e4345881081973be400a85a31bc2032c68e8dc109261c02065c0150b461cbc6da800b1bc2109c7a38e7f0bfe3aec4e385f908f63aec00a85a31bc2063c6c28bb71b3e36a2045c3590046160a01ec0151696103c20e800d00ca08d44648a7d0eae00cc5a081b906b2022c2e985cb0a1a2c3c01e80670196001c4a285270bdd032e0338395073628e417d8303039a153c17c408b86b2008c2c1403d80f6328a011c03108b639fc00a8de10b46367c1868dc11a3a2d2c0328f471d761cbc6da800b0872271c2fc80cb1cd22e640f381e90abe3be43d7803314fa00c438683590bfe2d043128b3d0582022c76788011012115431e8f811bc2367c1868dc11a3a332c6b280231aca07a45cc87af06b217fc4c78c3507720cfc20a83350fbe3de41d78f4f007a307c36f8ed711623b0c5db83df1ce63a1c689814706de2c046a3408b846a232453e870d0eae06e40a189d10d222c044628bf515ea0c245548685133a0ccc15f8aa3134e019c31a8a311466342c2f7816d0a0a022a065c1e703d2163a032c0310889011e25c87811192274428986c105dd008e011814f1b0100f6651804d094900c600a803103c22dec6a48047006600f453e8015006207845bd875715a6306c7188a0315a629f473c88890f021de4640804997a62b1a023c033007a)) (q (ReplayFast.packedGroup 6 0x36747a380b11df23aec6f085a31aa233940aa87011ba2370468e88cd06921fec2fc85ff006e39a443e8803101239cc5a081b91b3e02b431e86cb13ce13a4003802d0a76058409f8a15036e0c5c6e18b0d0386013c2158417112a23c404a8c2e800f03040038e7f1d0e344c7618d7100ee30d460f83b91e9e0f347bc848d0fbe3e043e6889513fe095c45d8d0081832d041ac8b4b0562005401182511ba216bc0b0853b00ca01140168401007a0984054809d0b0208946ad859500e613a45618a7b172236747a380b11df23aec6f085a31aa233940aa87011b82347446683490ff617e42ff80371cd221f440188091ce61ebc6cf80ad106618f436589e715da39fc7438d131d8635c461a83b900ee307c7a783cd1ef212343ef8f810f9e1cfc3e6865905462254165842b057a2a1c4ff83bd05c60b1c4548725035226cc28240558272046402a84c081771b7c6a340ab8dbe376a053c4e917660a2415e40958632110203bc72f1b6a1f544df8dcf0f9101ce00e8021037a04d42608cf109aa133c06680c7018222541388110808b16bc12881611b72165c022805d0cba0a3c733406596960ac429d80150b5e00b41ac81611682251431186df04c6099c03985db0b9601dc00a80730bba188c131889d0f5a019203bc4010e3e286c50f87bf0bf61a1c5618b3712aa01dc5064073802a188c1318b4b0b5e00b41ac825102c22d043c887af03ce07a42af81b900ca100403982dd0b2a08bc3c78af71a92317c13b8a09143e247c63382430e9e2654554817e80e700545a582510f2200b431182630f5e079c0f4855f00ca2d0436f88b108022554001826702c22514158853b0b5e0d640398abf09d20be409a84cf098101ce00a8b4b04a21e44016862304c61ebc0f381e90abe01945a086df116210044aa800302c229ec0dc83590b5e00dc1338945056214ec03b84e9158601cc0c2898712e2125458388e680ef000c0108135098228e426a84cf18ce222417c874f15862aa454b406596960ac429d85af005a0d64011825102c22d046dc8597113a2bdc02e80ab09d20e24561891f0a6e2afc5d9405d826a1324260402d91922d2c00a8de10b46008c6a88ce502aa1c0402e8b9902c20944032845d08b6197412482631b8234744668db5128a11147a385730ab2177477c85db1f02172c2e985af1eba0d642ff8ebb13ce2d040458a7b1cd235943dc8d830bf232846c28e7310fa200c4048095005a133c26d8384805b00b407f84cd01e900b603b82b11ee21a0446c84d905f23794215841707360a741df8bdf00f600b414f4077904e0cfc16d83350fbe3de466f8c35131e35c47678ec313a201dc6b94095802a01742ee8ef900ca11147a38ebb1bc2168c0118d5119ca05545cc816104a2117422d865d0492098c46687011b8234744a285590ba6022c73487b90bf217fc4f385db1aca360c6508d8510fa200c4048e730e5e36d42b98f811eba3dbc413833f05b60cd43ef8f7919be30d46b88ec31ae61f246cf87bc80ef142c179406580ba17742d7835902c22d045a58dc50a760ac432286f100ee156c032822b0d96197405d82890129019603b801500ba008c0b08251169614ec32286f10ab616bc18e8b9904920684051840116821cf409f87ad18a606b40d585dd06b2019453d821d00060eac73389b7112a06a2051cdb90902399a03bc0151bc2168c0118d5119ca05543808b4b0e7a370468e872f119a36d429d86450562371402e85dd1df2176c7c085cb0ba62e642d78f5d06b217fc75d816113ce2d0444e83491e8e367c3fd85f900ee08ac05486cb03d6163c6b28c47157e2b0c7348d831336083c739887d0f7a26cc40187c9101235cc7618d71030101de2d78d9f113a3d1c130873d1b6a0c7477c85ff1d763394128816113ce35446f08945049206ac6b28d830f7a1f2473a80a7100620244f38d830f7a1f241588ef90b5e3d741ac85ff1d7601947348d731d8635c461a8cdf10560cfc16d83350fbe3de47bd86811ec634b417c8f4f157e307c28584850fa90196158853b05aa10dc285405d919216bc00a816100ba02940328b4b1b8a0ac418e84b1192204fc00a8161056209446e887ad0b5e0d645a08ad314f6028c5698a7706b2008c1288161168207a42b08d25054e000414480f3112a391c6bc8aa900ed028e5f186dd08061b7c36584f9035a028c10e40cb8cba1b42052c57d08ba116c69440658b5e2d2c18e813f0a761bc432282b1002a09446e8805d0f5a0d640b08b41014a00540118b4b1b8a00dc734805d0a761bc432285af063a0ac46f085a31aa233940aa870104a237446e08d1d06b23aec0b08b4103d202642b0855f1ce621f403282250d9619745ec82890129019675d80151bc2168c0118d5119ca05541288dd1119a1c046e08d1d1cd21ee42fc85ff10063be46cf813f1f021eb43978db51eba05844f38b4118a613e40d68d651d9e360c4c787bd186a1f242318d731d863b5c60f8d3110561acc3eb87d1002a378401182511ba21cbc6cf8db513ce33946a88d651b061ef43e487ad15a629ec0328d5319a239240af40a597c61b7413e858d0dbe1b2c33184f9035a028c53d821c812b311c03bcb61075a0af2032c023168233dc67a838d0e52087201bc161002e00dc00680a90da1017600a85af06b205845a0809d00ba08bc297845504e6) (ReplayFast.packedGroup 6 0x1484090800d004e032c17085cb03b60f2c1528b88806f07040de81c3037e067a019c8c9006617742ed8007168200dc02a89ab14f6224c5cd8793188601960ab86e880b32c044e88691120614dc17540558046010401985db006e001c57185dd173209440b08b411356358438f88930f261d643a7854302b6242448681930cfa2d2c17b8301086a0fd4198865710ee068c17088d5004d00de01985dd1732001c5a089ab0f26242c3ce8007006e26ac02a80431445015601b8007006617742ed8b41004616cc2dd816104a2015448381c513561e4c4848ae314f628dc621895d1736055c66989790ec21d3c58a896e806f2d2c00a802302c2094401985cb0ba604842908d11001a00dc05482e10c4627c423b83cb034e0694152829519f2137c631842b065d015601985dd000e2d0402a890b190501562d78033000e008c5a08b4b056219d402a82b10a76191437885af0b96174c12881611b72131429e89ab121e16145b08dbb08fd015600380330bba2d044d5889314f6243c3c986e90b0a242409d867d070e2afa022c9a1112629ec3744033919200540118251000e05845a0804512162b5464189cf0a62079c0f4856f142e26ac0198007008a005401182511ba22d040b0890b190602c462987ad06d6285c298856f1b722d2c5df842d02fa04fc27c81288067224c53d8d01157a2b446bc80331a6e25740d084bc808b0d64022802304a2001c0b08b4116960164571889314f6015405889ab0d96340407c8065106227dc1638d370eb221dc0c982a500e62d2c02c8007002a011402a89ab00ca20c4163802315c609440b0889314f6340469b8877054a32c40de834713ee1d640c98a5d015a37445a085bb0b56168403b8ae318de19d453d87af0c4a2c540008a07159e055c44f407797c616240d381a5022636ec19740738f1e00f408983cb02a20ef2032cb41002a01145a5805900aa02c400386cb01f2008c4498a7b1356257477c80a9015a2b8c7a38de10b463544672815504a2374446687011b82347473487b902c23d746e285af056214ec24b831f0c3e2e3404c8225126e39cc6ce87e7022e39fc0328c471649019621d8f8107221f3202aca7b000e224c5718015004609446e881611682188c36e8c530f5e26ac4ae8d0100aa16bc158831d0c3e04fc0d081ad033a29ac04d40598b2e2d2c0228059015a10442c4878f0c4a16ac0118251000e26ac0b08db915c6224c53d8cb11a0234dc12b81c3037a0964147887f15ae0d3c63183a10856366a02cc597002a008c5a5841102c21b745a0825118a6188c02c80450f1e16ec00a802304a237443d78b41116224bc00389ab0cea099c0b08ae3112629ec4ae8c4312de34046a38d370eb21d3c0028877032607f428f862d012e318a02cc5af0562092c18e861f034211fa02ac8b11061011e4018c1f10123d3c4158f631ef610f2022cb4b06b200540068007004609440b08041008e02a401b8ae3112629ec4fb8d3b0eb2064c1818d571a6a19743128044808f005400680230082001c12881610dba1b440628d57112a0c0c5718a7b03261d644fb404583421dba01bc169051900ce53d80071126008c020825102c234ec6b081a7034a06843ac89db03260bdc5e74007800e2322016c3b91e9e0cfc1e68464800f00540b08007005a15cc052402d800e00b405680a910f500b600a80450bba3be42ed8f81000e15642e585d3169600b41ac85ff1d76168c0118d5119ca0554380825102c2279c5a08de1128a188c04586df04c639a44668dc11a3a1ee42fc804706b209440b080331bca054c2388036808f3d1c31e8a7b1736282c6b28e7f1b0632846c28e7310fa3a1c4018809008e27444628b010d22142429b8d5c808f3b3c4c78c3507720cfc16d83350fbe3de466f83af14be3d3c5868c1f112a3b5c6f28c151d8501160038045015202b443d4045802a37842d180231aa233940aa870104a237446e08d1d119a2d2c003802d06b217fc75d816113ce2d044a286230f22314c13387af03ce07a404c855d1b3e22c42af87fb01163be42fc8e691ce621f4401804506b209640198c231bca00d42388479032501167a3863d14f6202438680471f0239fc74380451d9e0dbc4c78d13186a3b0c1dc8077067e1062022c9d10089011e0f481e708bd011602c88c516021a4402382be806f11e41708b5d184500ce6dc83590a5614640e1884d0146241c5fc8e670a9e010c4db8895181e238a003c02d06b2008c1288161168216bc5a5853b0562019405886cb008a100402a865d000e176c2e985cb0456282c53d8a09188e1a840f58b0d18ce2afc44a87591336029c4db839d00fa02fc06382bd033a32bc2158d0e800f005401685af169614ec158802300ca011420086cb016200f453d8ce3000e00cc2d7835904a2058409a84c1147233c465584cf019e031c2e7839d0b2a158412682f8806700541288dd10f5a00b457b835902c22d041538033000602ec623403389d200cc00a802d15ee00f41ac8161168213a455f8ac3077a10ac0538561195e2f8c05580c280672afc5618d350dbe2a5c0194007969616bc01e802304a214ec158806508020d640b08b410b02356c13082250b2a01cc62384e9157e2d2c0168015004614ec1588065008a10040b08a7b172209441ac85af007a0984054809d0b0208946ad859500e6)))) (q (q (ReplayFast.packedGroup 6 0x3b0c61a8ed719be307c4158f4f06b63d8c16d8f7b07dd006e5a5800311922d040038b4f0036113401a8007169e1eb45698c9e806b2efc09c801f1a4a021c2e1401b800e000c0138b4b16820ac45a787ad0036001c0018027169623245a083c7056214ec128883d006a001c5a787ad15a6327a01acbbf0c3e04e4261801f06ba27a41de879500de108420b843318c600dc4b9401b8036008403e83d511920f1c1288161000e2d3c22384490cba007c1ae8921123e27a458b8421082e00d42d285b500c2318c5ba847108f2066201ac3bd0f2a377c2bb883b006a238201bc96b04e1007e00d802100fa0f54564879313d226d40354003800e2d3c01b87ad030e00545a585c915a6327c178891f0d360ac453d804300060f0c5af8a8f168210d400f845709f61164692865d00c61e8a00fc01f0a76001c5a7861f096a0414070813900da2fb45548d250d7e03b2001cb4b00820af40258003168221dc021803714f600ec0038b4f0f5a2b4c64f82b10a7609440b0857f036a1b7c09f8139035a087430f845709fa197419685ad0aee32ea021c015169600dc0038b4f0f5a172402088c900763be47a38e7f1d763d744f38de11f0201646a88d65061e2d4c4668701181637042fc8d1d0086007c68d8ce5001a360c03b4043802a37845a987011b8234746b2853b1eba001c5a787ad02c2279c43b82bd1682012c6238ce5036a1b7c6c1813f194206b46c28cbd031e003201dcb4b000e2d3c3d685c9030e2b4c64f82b10a7609440b08a771316264c5898c4d132201642fd887f09d200ec53d819d1a6e311c3ac888f0dbe07d46334041800e2d3c3d6803715a6327c34d81870b923d1c5a582b11cfe3aec29d8f5d0e5e36d400a825102c2279c6f082c9003a06f409a8b8d00e6346c1678041008629ec58689fd1cd238c4447874f033635442768b531f02002c21388c90a2e39dc0f2816b1aca1a841878ce50dbe1c046c18dc1194234746c289c7031e17e40068ef9130a262c0e98704806f2d2c03c85bb177e04d446480370b762efc09a82b1000e2d3c0b0801f0c422ea41a2805b08860f0c158835d1242247c30c8a8f162e166c2ce846f08ea10cc6d8405b969e1eb40c34037857a012c5a580790b762efc09a8139027e016c4648ef90af617fc75d8f5d000e2d3c3d6801504a205844f38de1057a03d45a089e500762a0c2778d650116339422384431ce219747c08bd31bde2b243c988cd0e0226d46058dc119a232ec07285f91a3a1a8c3028d9f00f6128401b408b96960ac403c85bb0c3e130c29d883d177e04d415e803b02ce001c5a787ad02c209444f288c9188e25ac11c805880f3001c34d40779106063a02dcb4b000e2d3c12880b10d360d54216835f02c6102c158853b0b762a3c5df83c3027204d415c82bd00f600ec02580ef00b601e2039c007169e09440b0801d026a12dc1678cf114f638c2036cad3138a1d3c44a8c67192e0b32035caeb04d101961dc87fe801b3b3c2ff800c802702c420583550d06004a02cce0b0f022d3c5698e0b0ef2074202ac91f12422ddc5eb813b026e13da022c96b086100de5a787ad0e5e36d47348da91b0a39cc43e88030f7a1f246b98ec31ae230d4231882706b60b6c1ab87df1ef234c460f85c90a8d009e5a78af9004e2d3a019c13f1629009e48b874c80472d3c48b80de801b20041ff4007919200cc003801504a205845a0800d0046098c0f08b7b124e13ac05680a913561e4c6118a7b1126310c0328b9a804700340198007004609440b08b411356009c4ec8ae314f6224c4ad8c430eb21d3c6378d7901b234040c98175033a13b401b8a6902ae334a01bc2c710ee005412881611682177405889cf0a62314c0d381a10f5e22c4154830a804f001c4d580230066094453d88931a0211f42398192801b00cc0038015004609440b08b410082003413181e10b662dec4938dd109d6174c2e5857101521b2c175843513a22d2c01b8197033a1494157809f14e228ec01380d5045a034c6528656801b008c0b08033000e09445a0805515c601cc5a580770ba6172c2b185590ae2003402c808b008a1b2c1758151038606fc20e887f1c4231bc43b8a3900de01b419e4045802a008c5a08161000e00cc02a8073169601dc006825100b2022c2b885630c46069c0d2806b17ca1b14022406b808209441758151086e0a9443b806d00d61074077408b95c601040ad8892801b00cc03b8563002a172c2e98b4b001a001c02a8ae31b8a116c29d82b110f6197417086230116070443b83cb0342035c67c8c9718dd022e5a58023008214ec00a825102c20ac41bd800d006621ec17084771682371422d865d18a6188c4a28073000e01545718197033a056c29282af0eb2224444589fd083a26a4045853b009606ac083408b836a10dc197813f05d610ac35781d701ce06b445c8123057e31b409580030206040203bcb4b002a008c02a80730066025404b86cb1682001c5718161001a07040de808b008209446378d6100ee03e451c875903260c0c180830511fa2e9c0d2835905262f8c69a88770aba15a40698798812f00540b08b4b001a00cc368845a812b001c011816115c60104128815b1125022e0b08dc508b6032a03bcdd51ac101ce2078b4a80ab005401181610066114c2288d0908d62d2c32e862304ce09440b08041120e) (q (ReplayFast.packedGroup 6 0x2d0c47c8008808b2d045a28b3f005a2d0c03d85d90c2600240bc824d0b5e01141e08c4c810f12c413e821c808b05e417283610bb2115457d85070a22167c7308591008a2d6203dc02d00d30d842ec8272806f0f6c1954031967e19c4048402d968605840188359168a2cfc2d782b10a762d040168ad300d200c42ff8ecf1d7601ec6f08e69199e1e7c5a18d6509261c041b9842713ce16bc01d8ca1039e34743dc85f910022d145a0802d15a62cfc0f18b2f19ca14ec1588a7b02c23e042ee842d189a2c4c126827d007a21fc1e285fb01ba36d46c2872f0f5a39cc43e80370bba2d0c29d85af02c20d6405a80b710f616341c0811f0fd604c409c806d09d100de4da88c904821f1c11f8a0b1a06094c3988a591b3e021c68f834b16fe354416b86330e2e2d4473f83270366007c473870b006e23dc1508dbf1eb901a62bb89b51192142c3578e2b02520ed43c98e2110ee17ec55c8ab701ba030c02582bd05921a8436f8c5b12ce208c0ae8b7e805b01ec0188b430022232459f89b51df222747a3853b056216bc53d8de11cd2333c3cf8d6509261c041b9842713ce17fc1ac8ecf1f023aec5a285770a1604a41da83bd1c4239fc43b85fb0792339401d80dd16ae113c0178d850f7239cc43e85f91d0e263c61a8a69010e35440d98ec31dae00b47b78f7113de32f45258661103e38f2014c02900d2024a008c3590b5e085444e82b114f605845a28b3f0bba3134589824d007a076404e801116820be42fd87eb0aa2232416b89b5048a1f1c50586af0dbe38ac49e88bf01b22dfc4448a59101e291c4bc82870c5a35da044c2bf0cf21522018cb45054e29ec01888c914d100c65a18b3f011601ec01885dd190a02d405b80888117011c5a0408990f616c2018cb410061021e59f863714b6182c33886e080632cfc0bd8047168a177434880311602021c59f80470bba02d405b887b0645021e11f87bf143e1c7a018cb45167e05ec02385dd06c2160c2cb81d914f600c42ee8b3f0f8e02d405b887b064500c64e08087040e1eac5f988c7002237143f589b5047e1abc3488a7b167e24f44ac89cd16fe22fc521880f148e084c57f8a8100622d6a043cb3f008e0d842ee85830b2e2d140ec8a610e6226d44648b7f0d5e256203dcb4500f600245a1407d80122d0a03dcb3f168a01ec59f87830f0a0c4c5a0407b86562d0203cc57b1e8d01de36f81ea80eb19546738e4080e717fc6b8406f8bfe200a016c803183e2024016406d80da2d0a01bcec31dae0e4c6cc84630fa20f8c01b406d8382012c0da406b8cb21bb2032c03b172d01865418bf680b72cfc357885516b5015657281b680931abc63e40438d5e010a023c9d10a1500fe01f84e0808726d430a88c90c222c5a020c30d06e5007e6678b3f1682339400f403b999e36ac59f403786220db201acf4f079a005c023833f1eba105431e846c80573de4032401f965e084200acf51079a005431e83dd07e5006e1ee83fa802f0ee4415863d1eb900567ae804880271c542544007969e1eb45a7891715f21d22001c003000e2602001c00700062d2c0098b4f0b721eb46bd81868027001c5a7801315a638a2009c00300ea2d2c39e813d0b72004c4dd803680273e0400d8ef9002a05845a58003027a098c29d81bb0026005c2dc82b1096e325c6728e711a363d7475d8007169e3d1c4f38de114f638c46b2822d061e35446c1870119420dcc0e78d1d087239fc60585f9001a063c6cf8bc4803705845a58003027a098c29d81bb002e16e40998556802f001c5a78ad30f5a0b9a009c007169e004c4858ad51185004e5a58003002a004c5a0826304a205840038b4f00ea022400b8249015a007c1ae85c3003627a42db85a7082e10840678d22803f000c5a58763000e2d3c57b874c802f000c0098b4b16820224464826302c2001c5a781dd003e0d742e189e90b6e169c10283b08027004c5a5800304c609440b08007169e005c05680a90d962d045ec802b003604cc6dc835d0d96279427482a5052e186468a8c510b36167421a84330ace318c4db8907018e3412015c0031696001c5a7876315ee1d3200dc91f124223245418b170dc2015453940179696232400a800304c609440b08007169e1eb4300824903ba077c3b18023003600d41ae8921123e2c5c1168db913ca13a415286191a2a005c62883b70b3616742198203005500d65a58015000e000c128816104c6092461e87628037113469240178eba018430c4013802a000c131825102c22cec5a5816313aa0aac2168007169e005c00980231b7204cc364401780061d8c5a54003800e2d3c0018ad31c51000e003898100060f1c0038b4f0f5a006c2e48ad3193e2d2c1788ce51ce2384c77c82b11bbe005434d8a8f1d9e3d1c5a08c190bfe3aec7ae89e71bc215dc668810f119a1c046e08d1d138e17e44008809006a005c22b8036802f00546f0800713ce3d7475d85ff0006306400d8f4716962d3c3d685c9030e2b4c64f82f11c263be41e38ce516820ac434d8a8f0aee3344738810f0e02370468e8ecf119a271c2fc8801101200d44648a7b123e2afc5618ddf15d20b1c29d861f096a087409c8d25002e1a6444a8e47198606a41bb8aa9148a269c4d985050e1100de22c8d24806b23245a787ad0b923b3c73f8db51f0201646a88d650dce1aa40c787ef131e) (ReplayFast.packedGroup 6 0x7845a287af167e2d043578e2b01b6024a015c0050afa2e640f381e916861f3c288853514f62d145698b3f03c201ec464856f06b23104158813f16821abc043806b1555009e160837f035d003e00780271689003e0078b3f16822d1401580051686089c11985350bae173415886a1119207ac05f85bb0d3500ae007802b168a02b41588b4f15a62d0459f89b5000a1ebc5a188c91ad615dc7048c9f0766018c17480a10e7d00ae5a18165167e003c5a086af0a6a26d4002809900560ac42dc8b95027a17d405d402b9d7639a4667879f16863594249870106e600ec6728b3f16822cbc5ab81cf0dd62d1401787b90bf202b47ae8b4f0d5e38ac03689e71cfe3d1c77c8ecf001217fc6f088011b0a202473980a503c605fc285869b1d0e263c4e98ae9186a337c0158f631e9e32dc04481b31016016c6a840899a2639fc74340199d9e17fc4c7400f81122d140028b4f15a61ebc0b7842d06aa0ac464f83b300c631341e18e130a5a2d0c43b8b1f011a38a400c81f303da003c050c0a1150901ae2ef8b43007a05bc1e283c1192201ac12f81ea81132d1400287af0b9102166b280651685017e2bd84d2800f3b3c02f4005967e00140038b45010a00245a1408596822d3c19587830f0a153200dcec51d9e21f44c78d970fa21f54231801a800f001c5a2401b87c634c400d4007800a2d3c0038b3f0c262d02003c0071695002e5a78ad316f21d1a003c005015a002c00380598ec62d0a005c00b169500a659f86af1c5626d4464808880170014003800b015a2d0c29a8b4102c22d3c3d68b3f136a110c6fe82b111923a0421a8ad3193e38240588071076a187c0548533078200a4126879104a625ca005c005169e1eb44648059000a2cfc6f08ccf0f3e2d0c6b284930e02370468e89e7007632846c28e691b6a1cbc00584270f7239cc3f3811704322d045978ce51d9e001c6a886a91ae6021405c8ebb1d863b5c0228463015a17fc75d8d511f021cbc6da8ecf1bc239a47ae857b104e0d6c16d83570fbe3de469883e30fa2367c6a940b9969e1eb427840af831a36f2053cb3f165e1cbc6da8ecf1cd2333c65b80fb06a235446a94099969e184c59f40559396274c7158647167e26d4569870d015e198400980b90a46214c42e862d0bde319c04c8b0c800f001402a8b4f15a6001a02ac0a716962cfc5a1801102c22d0413182b10b7204f44da80550bea02ea05fc9b51c122afc74040bb9192159c7048abe81632d3c25982f1151d02b65a78ad31c5101b65928b2300da311c40f813f0dbe2882053c005169e1eb459f8b4315a63d1c4648a7b160a2af464f82f1014e005c0548b4a814f029c5a540a989fe13ec2ef8b430562187c5c68b410aee014200bcb4313023aec5a78ad30f5a2c147ae8a7b11922af47c080591aa22d2c2ff8ecf1bc239a43cf8b431aca124c3808373084e370468e87b90bf220044f3843f1942361443e898f084a39cc5a787ad1b6a2cfc0b08b411b661abc715851d1d86011466f801706b60b6c1ab87df1ef22c94591806d188e04fc36f81ac814f2cfc0028b4f15a61eb41788c9f168629ec4648abd02c226d41588b410d5e38ac0538b3f0d5e38ac0028b4f15a61eb4158816105e229ec46489b5085a02745308096814f3a042bb8b3700e202742fd8029012e22fc11f820c814b1e7c5a18d6509261c046e08d1d1cd239cc3f38db510fa052c75d86a904023542051c2b10a7612da009c013167d027e33c871512d902763d68b3f0cf21c54343881f127a1a9c12d83c9048e2a3c62d4055968604f42dc805481371e9c40e875f103102664448982802719e40094097917e0afc447826c812b099c6ee4093967e1abc71589b514f6232438683d71abe0aec316852311ce1c5438d8661015e28dc1048ad915be09fc28287be81132cfc31b8857188a0222045cb3f16822cbc6728ecf1cd2333c6b280650f9235cc0428425104e0cfc20a83350fbe3de466f80451b2e3b0c6a9808b1d75024653d89b51886224c31686e8805b2404016408b86a23542002c005169501f63d68af71a8628aa03dc7ad1c9101a66cf89de808b3b3c2ff878c805b26f4571889314f625744b080d880231abc5a04005800a00444858b3f14ae2d144de867f056200b2019c6af168100b63d68ad5121630e4563835907922a3a008c0110bb60014019802d002234847254033967e1abc5a0402d80d2004659f8005137a2d14464803300221ad4346802d06c2165c2ee858280232cfc5a28005006629ec4648cb1112606bc5708ae30cfe01145a18b4500fa0042022c2eb15fa09bc3a787a914e209ec15089950f1100ce3578b40805b224c5718b3f137a19fc53d809113ee258c3a784ab118e24fc621862d093100160168093006601145a285db167e2d0c00286b10d762632002cb430bb62cfc4da800501162d0a002cb2904b601ec1ac8be70b662d040788e2b127a0254075800510ee38fa04ac13d1881024e019802d0bb630aa048cb3f0c660fa429140878f5a2cfc4da899b1332250421a8ab715220ed440f8c8680f72b4c48b8bae806702445a28ad3005a176c53d88c904fa2d14048802d00f62d0c0bc804516821eb42ed8b3f136a1abc7158793156e00cc72e870d0126351a019cc410066021a049cc8b1279024601685db06b209ca045c8f9001101ee5a28b3f008a))) (q (q (ReplayFast.packedGroup 6 0x2d0c0048b44801b2d140068b4a802f2cfc42b8637136a00c200acdb50e5e1aaa006cb4f0f5a2d3c0c3835d15a6327c59f8b4302c200547c08de1199e1e7c6b284930e020dcc0008ce500762d045978b57039e347419089c71cfe14ec1588f5d001a00045a1853b05622cfc0f7842d1626384c02782210bf604d44c58555096e1b7c05e400d9df2012402185770a161abc75d8d5100e210dc7108e2b0bf2279c373804b057a2c940c78135001a2efc7a34015969e061c1ae8ad3193e29ec5a1853b00020b4c1f38b4100020b645a181790a760ac459f80a9024a0fb44da845911921abc660899b1c5602fc2bb8437166e2acc27482b9026a018c25b809d043900060008b4a8023367c317400f8cf2216c0ca400b8d0e027a002c35903d2189461182ab11190006005800500022cfc44e803318f90016000800f001600145a18b3f137a224c2f486f912d2079c3f58c9b0c49003e0008b45000a1ebc278400b968a2cfc000867f137a00143d78ae3112629ec4c088b9001617a446481af01220d6459983c904d61ccc40f81f10daa1e24194899f0e9e10d447985af1291002e59f8005168a00043d7800b1192024459983c9126a3132005c8c9005900060058001000a2e645a2800f002202b402c400f9686279c75d879f1aca124c38083731cd237842138b4119ca00ec5ab81cf1a3a1ee42fc8b451b0a21f40378e730e5e36d400080051732003c7c08d9f00ca1f246b980170bfe15ec5a78b3f0c26367c5a280050f5e2b4c724801a80030004005cb3f168a2d0c00488c9136a2d0435a8037028a1ad435d80370282268a000c01516822cfc0238b41000200540058b43000a079c0f08969003e0d8429d8291004a189200fc6f90fd500065a28b41167e1abc7158015000a002c0f086b512d20d845a1801f03d229ec29d800112d20d845a1816103ce07a411280b707e21fac53d8b4113a21abc46489b50d222d0c29d887b14820ab41518c470d42225414582bd065a0b1c027872501b2315c5b3886f161a2b7c56c827480030094312887b0002290444a81af057628fc18f402594f62d1459f86af1c561ad446489b5000a1ebc160804d14a617a4291860b14aa239c15d802f0cc20f5c57f8aef14c21d6c56f89ed1bd21db200fcb41002a184c59f4015801e3e0475d8de11cd21e7c002800b1b3e01042138b4503c20c346e08d1d0f7217e45a18d6509260f7c43e8e730e5e36d404287c91ae6005400f8ef916862d145a08b3f0d5e38ac46489b5000a002c0f387af12d2009437c86250fd6326c291871514f617a452a89f314c20afa012c42d1686058400a8ebb1cd2002c002879f1aca124c1ef8e73168a07843978de11b6a367c5a083590082109c1868dc11a3a1ee42fc887d00de1f9c0f4800f1f021ebc59f8f4714f616bc29d82b10a7231347098b13079217ec046809f011e2c8c041808b01023d74386895511520afc5f58067059217442048076803f00640378ebb1d8601142318ecf1dae17fc65b80351e8e227200ac00b16822d1459f86af1c5626d45a18161000a23242be856f06b21ebc29d82b1003e1e4c74080bb156e2cdc53d8e4907920f1c43f85fb013e030c00a8075009601745d4401f856214ec464857d0ade0d640f387af12d231347098b1307920f0c2fd809f002a007c02e86250fd604b200aca7b15a6392404b400b968a00143d785c9168a2d0c008800b015a1d8a005cde1001e002c77c801480172d0c0b08b45000a1ebc0128b95001500962ff8ecf1d763784734879f16863594249870106e6109c2278d1d0f7217e44008b450e5e36d459f8b4f15a600442bd89e7001e3e0400287af1682339401d8b571b0a39cc6cf8e4900ca1f246b9801a802b2d0c667879f1aca124c380844f1a3a39a475d8b451b3e36a46c2887d00320dcc21387b90bf2086461a84631ce62cfc00287af169e39243978db515a63e045a08ce5010a2cbc3e48d73014e00540038d531aa2215c3988026801700945a78b43161e31dc0058ae50f41009e7348c7f0de5006e59f8b2f168a1cbc00287af1cd2333c58280291eba3544108801a80232d3c5a28ad3001e29ec00287af167e26d446485c91a9239dc2598ced0b760bc400b8a3b172a03c411680110502155c6e44017800a1ebc5a285c91e8e005a00fc3650521003e007800503ce07a45cc801f089613cc5a1401f801e007c22a8a7b11922d0459f800503d2079c0138b4503c21ad43d786af1c561a4402d8b0115ea1c34015405b8d223104200813f14c2025c33c881f0e2a2c544a586a6805f2d1400287af167e1abc7158691030500ae1eb8d5e803f003c00f800503d2079c5cc844b09e62d0a00fc00f003e00145cc8b430a6a0254015816f06b22cfc4da81e703d21cfc0f08b450f5e11542d782b1160609842008b410a22338c53086af1c5600a433082bf07ae148c33c8731116218ec3c4825b0dbe1d6435081eb033a36ec1de401f968a001400781e1199e1e7c6cf830d1b822d0c6b284931b1239a475d800907be21f400c8f470bfe3b3c02086eb0f7217e440084251ce637844f3802b0e5e36d45cc87af167e3d746208455026a10045a08ce5010a298459780290f9236746a88d73003e3b0c3ea8d970fa2337c1f1882b1e9e3d8c7bd84f507c239fc188402b968a2b4c0158af718be338c48f8921000a) (ReplayFast.packedGroup 6 0xfb2003c011000e0a9c5a24007968600342d7800716960ac40008b630686359401d853b06b217fc767801b1df20044667879f167e2d045978ce5004a1c041b98f5d1cfe2d14397802b1bc200a421a8e21157e008421b812903960f2415e804d1a360124322887b07d634746628f470872271c6da801d1b3e32e40428d950f92018c63a88091636209c00c8c3519be01c4032841500d63dd44f18c1f1dae07e475d890b166500a659f8b410036142a003c011000e0a9c5a240218a76008200ec02502e1001e5a2800714fa2d2c008800d0aca15cc5a1831d027e14ec32282b10c3e15d400d8b4100022cfc3d68ad31afe13bc5e98c4917c210d421b804b1c19001e73f8ccf167e2d045978ce5004a1e7c3808b4b002200342b98b430e7a113c6da8d6500020d0c2ff8ecf00361abc77c83731eba35444f380af18aa103421c89c7168a367c027872f005a36543178de100c631d400a8b1b008600640228ed708c6307c698882b003a234c5e48006803b2d2c59f8b41002200342b98b430aca15d4158861f0a76191402885c0800f001c037807700ca0b6c0358f7500f20f8200dc001001a2d2c2ee80411685004e5b185dd046e02dc1f540118022000400d8b4b001a11541f68b4280232d0459f802f00262d0c0088b4b02c22d1435a8001001a2d8c00e87af03d2079c312803905820d4c1128c95027e13bc6248bf50f0d00760098b41003600bc59f800d003a165c2c1835d11d626d200ecb4b003600bc5a0869100222d0c4e88b3f0d5e05840148b451e8e004c77c8d650076333c5978ce5004a1e7c38089e700920dcc6d28de11a3a10e43978d9f10b232e43fd80010a76007437a8ebb068600cc6da80850f9201b46c080531012003420d8f5d0b5e00f401f882700ce105419a807119be30d46b881f91cfe31d2019cb4301ba062c593401396862d2c00d800100820032008cccf0f3e2cfc5a08b2f19ca00943808d5100b20dcc5a28b4313ce359411d8b470872367c20287fb00022d2c357853b005e1a440b089d100520074397805d0dea3aec77c8343001a004c0f081e903ce36d401c80110b520894036807b1b02016c0fc8073186a118c03a889d1e8d004e0068359001a006c2c185971e8e017477c8ccf0f3e2cfc5a08b2f19ca00943808d5100b20dcc5a28b4313ce359411d8b470872367c20287fb00022d2c357853b005e1a440b089d10052007437a8ebb068607640198de1085201b46c0805310121cbc20d8f5d0b5e00f401f882700ce105419a807119be30d46b881f900f636d47158a7b164e04f412d80a30026087203ac073186a2d2c5a1853b02c200bc5a089d10002003420d869100363d7466f882b00ce105419a80710a5200fa02ec00d00022d2c00d8b4300832d8c6e28cc080672d1435a8b4110d201043d38265085e05140a088cf14c22192017c01b167e00045a5805d001a2d8c5a18dc519823be42ff8ecf19323aec6cf8ccf0f3e2d045978ce5004a1c045a2802d1bc225940348d1d0e5e00cc65c87fb1bee0d0c7ae805f1b6a02143e48e7f005d017600d800d1b3e333c3cf8b3f16822cbc67280250e0200045a58b45005a37844b2872f1aa201641148dcb19721fec02e8ef90bca3d1c2ff8ecf06863d745a18d6513ce10a403680631012017c6da807b1636006461a8cdf1056019c20a833500ee278c60f8ed7008639fc00a405f8b5e2d0c01e853b05620d640f085fd01ba3144657405d801a0d642d7800116962d8c00d8237198202dc22e8832805f01b46c0898f186a118c63a81f91dae307c698882b00ce017c20a401b801a176c00685dd167e2d04357801b005d013e6cf8b451b5e10146f088b51aa100fe5a1853b167e2d043578f6f1ee227bc52586610e1e1c4436f886f10ce013c62384e5164a06fc71c89b9019100765a18b410c1e04340a48c47007e1b7c273870e803722747a3800d0bba3be40008b4b06863b3c2ff8ccf0f3e2cfc5a08b2f19ca00943808d9f13be0dcc0198b450e5e372c21c89c71cfe2d0c0048de11972365403188091aca1abc7ae89e700362d0c4f38161113a3d1c00685dd1df200045a583431d9e17fc667879f167e2d045978ce5004a1c046cf89df06e600cc5a2872f1b9610e44e38e7f0012378465c8d9500c6202415883590a7635942e58f5d193235442148c751636006400e8c3500ba010c34080150b8204f423383ba80373aec0c78019186a01740408f6f1ee227bc60f8a4b1dae19840fc8c75003610a202ecf5d0bfe227402e8f4708c601d201fc3d9178e11dc01f40819a6220ac03382db00bf0cd4038805f00ed00860258436803b3b5c0408393003a008461a8d1b00eb337c1dc807500e21242040ced7072630d466f882b00ce0b6c19a807100ee27bc1e989e280f710142148e75064d01de7bd855280eb3de419b40719ef2154a037cf511ec501b673a87e680d73e0439a40679f020cfa032cf810fc1018e6db880080bb36dc401405b8846200a02cc18d039d012665081ce8087344c762404186f200b200fc5db003d00d6580809a806700946b286a316ae2d0c4f38608806326e453c8766805f26d46774027804e2cfa00fc455003d00b60048b42805700245a14029968614ec4ba80ab0d4100365a2800d169e2be434d40278c56251a012c10f1685007e1698dfe803735445ea400d801a)) (q (ReplayFast.packedGroup 5 0x1f8c01a80370cc224546094009800a00245a14005801a0a9c00380230016000459f8b411696011c2ee80048017003459f8b41008e00045a58b3f168200345a1800700460d644e886af080e0b4438f854307ce23247158a7b19660d9c4a1800a801b001c0568b41002217740078015001a004c5a585971732172c2e98359167e1abc0008b43150623244da8bd514b6005c03085c10a1a1c7403f8543072e2e8418282ff05ea07341f38ba71ca613a402683a707522d343b5822b043e06dc05e80b30a9e056200ac00702862cfc35789af004e21aa009c007001e2cfc5a08d7f0029003e006889d16822cfc00885dd000e00342b28b4b0d5e15cc5a1816100021eb4290859705320d640dc8ad314f6078c46489b51c5605fc2e08277132a004c03e800f146a223c5008759093a21b426484a316c1004e0b08263005500365a080070372004c59f8857001a001c35788c917aa09dc3fb401380263d1c00885dd1df217fc7678ccf0f3e339459f8b41165e009438083730e5e37846a880591a3a10e45a58e7f138e00645a080110bba001c0dc801a80333aec6fb8809003232e46cf8228803300041a18b3f16822cbc6728ccf0f3e00943808d5100b23474003863d1e8e177477c85ff1d9e063c00c8c350772019c16d833500e2104c60f8ed703f231d43e48d9f1a55004e5a08b4302c200b2008cb4100222d2c009401598be247c018400585a208dc05a80b7000a34ba009c00100422cfc00983eb056223245a1853b009a10dc7404011800e00546b2803b1686279c3ab8a7d167e215c0068b410d5e06e40178ebb199e1e7c6728b2f004a1c04019806906e6378468e84390c7a3d1c0008b4b068617fc767872f0022017c77c8db51b3e00743de8cb90f921fec0368df71b02202400c8c350772019c16d833500e2104c60f8ed703f239fc63a4015999e1e7c6728b3f16822cbc0128701006601a41b98de11a3a10e44e38e7f1aa2001c31e8f4700022d2c1a185ff1d9e1cbc6cf82291972365403180111df220245a189e71aca017c214801518ea010c58d8028802316bc5b182371982079c008403396862d040b0802c8063050c253402d95a6001c59f86af000229ec3868647119226d402a802d1d021984291825b00ae237c18a402980323b5c0228c1f0772104c014400f967e0afc330800e805f001c59f89af0c6219da016cb3f136a001c7158e5e805716cc59f871f173628ec09988a50aae15da014c06700e20cd416d402188a20dc4141401b967e1abc5718007135e19fc4648ae118de083c62540118bba0fdc05b80b510f61602006cadf0061001e5a18b4b001a001c2ed800108aa) (ReplayFast.packedGroup 1 0xb450002000c5a14001968a001c056800500022d2c00f4005968a00140048b3f0d6a001c4218c491682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800600000804000000000000000008000a000000810200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800600000804000000000000000008000a000000810200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800600000804000000000000000008000a000000810200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 59, 85, 87, 103, 174, 183, 205, 206, 219, 226, 229, 235, 250] 0x40008240800600000804000000000000000008000a000000810200040000000 hsat ?_ (by rfl)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
