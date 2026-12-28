import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2681d) (leaf 0x120890))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19e2444788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1a433847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f19b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619431823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462895)) (.fork (leaf 0xf61dc39833) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1b43584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x116a2b)) (.fork (leaf 0x2022043f841) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb956b236)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd219c32829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1d434865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722644b889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x1da2f45688d) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea39471865)) (.fork (leaf 0x13623445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11e88c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1131ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc70881)) (.fork (leaf 0x1722c454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43d86d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f88e)) (leaf 0x1121bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc21742a81d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346288d)) (.fork (leaf 0xee1bc33847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1be35c678c7)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x115195) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xf61b43582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x1722a453889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbc5712e0)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842f821) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16224446889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35469855)) (.fork (leaf 0x108a0f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21c434867) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d636c668cb)) (.fork (leaf 0xda19422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b435865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc3d802fe)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045c8b1)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1a432825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc59833) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac71863)) (.fork (leaf 0x15226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac32863) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a432849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x102145) (leaf 0x112a23)) (.fork (leaf 0x1111a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11b806)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc2a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da394568a5)) (.fork (leaf 0x16a2944a835) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac2682d) (leaf 0x130830))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x10e18d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758730c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4888f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xee1a433847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4d81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ba354668c5)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619c31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3544a855)) (.fork (leaf 0xee1cc29833) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d459893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15229c52889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023846e8a1)) (.fork (leaf 0x20220430841) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xba56d236)) (leaf 0x3703e0600b91682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c631c61883)) (.fork (leaf 0x1021842f859) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a224447889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x101153) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x1da2f45682d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0xc217c2d81f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1161ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f478881)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13625449883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235462895)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a432849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb6565234)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c678cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc32835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2c45788f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc6d8623e)) (leaf 0x1171bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba1542681d) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x106151) (leaf 0x1da3ac668cb)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae2644b893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61b43584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbd5732e4)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16228448889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1b432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44a835) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4d82302)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2d81f) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11518f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e42c839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1a432845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62dc59893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238460881)) (.fork (leaf 0x1622b44682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239471865)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa33462845)) (.fork (leaf 0xd619431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61d439853) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x107145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb8569236)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d239464869)) (.fork (leaf 0x13e2444788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1de3b47586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xda1942682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1a433827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11419b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1b43582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16e2bc53827) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x20220438841) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631c61883)) (.fork (leaf 0x1be17c2781f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c658c7)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0xd219422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x17a2b44682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ca38c62865)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0xc217c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33837) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0x1ca19431825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec39833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da3ac5686d)) (.fork (leaf 0x12e25449883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee1d439833) (leaf 0x133836))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc32855) (leaf 0x13683c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3282d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc658523e)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21742681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa213425845) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xee1bc33827) (leaf 0x129822))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc31833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18622c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xbcd722e2)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e851) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a224446889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c437851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11a804)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d452835) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43584d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5d03a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc4581300)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x202304588a1)) (.fork (leaf 0xbe16c2781f) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11018f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ec35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21a432829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb7d68236)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2d452835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43284d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10f18d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12222408809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668c5)) (.fork (leaf 0xee1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3946a8c5)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ae33c63847)) (.fork (leaf 0xd619c31823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac678af)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61b435863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846c8d1)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbbd702de)) (leaf 0x1101b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842f851) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xea1941a825)) (.fork (leaf 0x1822c457891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de344678c7)) (.fork (leaf 0xe21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1181f5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644a889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5602c)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8a1)) (.fork (leaf 0xc217c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x106a0b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1be36c6b8d3)) (leaf 0x17e2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0xda1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431823) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13625c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235462855)) (.fork (leaf 0xf61d439833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432829) (leaf 0x12c828))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc4782f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc758723e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x118a2f)) (.fork (leaf 0xfa1742a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x107151) (leaf 0x1de3ac678cb)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1101ef)) (.fork (leaf 0x16e27c4c897) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61dc3a873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb4d62234)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca19422825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b435865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6704e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da39462865)) (.fork (leaf 0x19a2344580d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11f80e)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18e31461883)) (.fork (leaf 0x1be17c2d81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c32849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1a432825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x13225c4a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x17a2b45288d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619431843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61d439833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1bc34867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xea1942a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239454869)) (.fork (leaf 0x15e2444788b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd521acc35915dd0fe63ab8af087eb0c342cf43f388362bba1f0c75707b10f762af8af08147197405143db88e611ec05d849f05d50ab64b182ad12d10f66559879a87ab054424643cb8e621cdc1d743c583622ba21e0c58f0ab50efe4d389b115f90ebe4b883ae8777266c4ca8afc876b0e741cf82e687630acc4a683af92ea0bb21d6cae914061c321d5c58f0b221e821ccc0fd01fe0baa1cbcaa31522158a1c6c90712160ba2159c949056625321c5c39507220b9a1c3c39b07320b9a1c2cf6b1ef50cb61968daa87070cb46d44381865a369a1bfc32d1b490df61968da286230c44661437b862233021bcc311197d0d9e1888cbc86cb0c4465d4317862e32d21b1c31719650d8618b8cb086bf0c5c657434f862e32b218dc31b192d0d3618d8c9486970c6c6494349863632421a2c31b191d0ca61948c4086830ca461f433f865230f219ec3291875072e0e58c2286470c8c609433b86463042192c32518090c661928c02862b2fd418a831917cd0cde18a8be2866b2b8435b433395c2191a198cae10be9028e57180a280cb2b8c032404795be011a197c7170d5a1bb2196cd9f00023682195c7a70f521eac3d682ed11f623fc57e4327835a2ba2190c08f010d0c7e4ea89d705d10c6e64582f319190c5e6548cab02a71b0c0a98ae8862732645928c9a862332dc17b8cb880173114005831d065231d41888c33188231440058c7718ae3182188cc6718522c74615400b86560cb41948c43063a30d41938c27064630641908313062e0c6c18f831100163de47bb8ba88017002c5db431186222f1218fc31f179d0c6e18d8bdc862f0c5c5f6431386262ff2190c32118150cb66228c548657315c6324315862a2f441778bd2862b0c545ea4329986e0bd461c431d83960c9c61241cb86520cac18e8319062a2fdc5fc8bf117ca2f9c5f08bd503962f4a195c325180d0ca61918c14864f0c9c192832118110c9e1918c16864b2ffc0018c00864730341788c0e86430c4c18e8bfa86270c5c1898bea862f0c6c18b8bda86370c7c18d8bcc863f0c7c1908f771eea2e9a190c00b17690c7e1888bc2863b0c4c18c8be886270c5c1898bd8862f0c6c18b8bca86370c6c18e8f751ee62e9218ec00b17650c6e1888bc086330c4c18a8bd686270c5c1898bc8862f0c5c18c8f731ee22e8a18cc00b17610c5e1888bbe862b0c4c5e38315062e3dbc7b68b9e862f002c5d6431586222eea189c313062a3dc47b78ba0862b002c5d74313977a0c465718bb880172b7c5d5400980122d94005430f80122d8c005430d80122d84005430b80122d7c00542f980122d4c005400780122cf40054005800a2c3400342f7800a2c2c00342f5800a2c240034003800a2c1c003400180022c1400142f380022c0c00142f180022c0400142ef80022bfc00142ed95ca2b8457c42eb95c62b7c57b42e995c22b9457a42e795be2b8c57942e580162b6c00442e380162b5c00442e180162b4c00442df80162b4400442dd9596002a16dcac900150b66562800a85af2b0c00542d59576002a169ca6100150b4652f800a859f297400542cd94b6002a164c9c500150b0642b8006856b215400342b390a6001a157c851000d0ab642680068553212c00342a79092001a151c82700050a7e4128002853b208c001429b903e000a14cc81900150a5e40b800a852b204c00542938daa001a148c6d3000d0a3e3688006851b1b3c00342898d9a001a143c6cb000d0a16364800685071b1c00342658d36000a127c66d000d093633480068483199c003422f8cc6001a10ec661000d082e32f8006840b18e400142038c6e000a100c635000507fe319800283f718bc00341f98c5a001a0fbc62b000d07d6314800683e7189400341f18c42001a0eec61f000d07662f2800283ab178c00141d38bc2000a0e5c5df0005071600385dd0009064600385db0009063e00385d90009063600385d70009061e00385d50009061600385d30009060600185d1000105f600185cf0001059e00185cd0001059600185cb0001058e00185c90001058600185c70001057e00485c50015057600485c30015056e00485c1001505662de800882af16cc00441558b6200220a0c59b001104ee215800882570b84002412385be0012090c2dd0009047e16d8004823b0b64002411b85aa001208cc2d30009045e168800481df0a4400040eb851e0002074c28d0001039e143800881cb0a1400440e385060022070c167000903760b280048187058c00240bb82c2001205cc15f000902de0ae8004816b056c00240b382b20012058c157000902be0aa8004815b048400040ab823e0002053c11b0001021605d8004810702e40024081816e001203fc0b5000901ee059800480f302c40024077815e001203ac0ad000901ce055800480e30214000406f81060002036c081000101ae03f800080d301ec002406180f2001202dc0770009013603a8004808b01cc002404180e2001201fc06f000900f60368004807301ac002403780d20012017c02f000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xcdc2e946c593a61aac3a786608847108c57745c78f4e2bb43d587ad0f520bb42e285c68baf15d42c185d687e721a443783f307c9169e17880a10b4d0496179817502960492303c3fd0c0d18f61fe8a8d0c0d18ee178863d0c75190617886410c75021e178808d010d1b0e57588010bc91ade1798437025e04922dfc2f10142021a2b1c5e515d5130e17984c288071284201452d80b22bba004c009159914662d68a14865f0cbc57344a58a1a0c2c252836b0a5905a628c8009083216ac2df413585ee12840a381bb026a05a22afcaf10ac62d442af44af895e03da05ec2f501791ad63868ae88d4f1c4c574469f8ac62bc22adc55b15e115962b28af08d3b1c44574469b8dde2b9a34cc00110591a5e1858a628d2b0c3455e45b5861e16d2343c7d515d51a163e88aea8cdf0bd433742a180020a82340c2f9139119b644f8aec8cd72274576466985e60492217c2f9085d199e178808680630bbc01841b383662ba2332c2f702d1198e185852c835f06bc574419d833a2b9a0cbc19715cd01f6001807c8327064c573419983322b9a0cdc19b15cd1986179869e8517001c145435386a62bba32fc6eb15cd19563768ae68c9b2254576464b8dce2b9a323c89715d918e61878ac68c6f226c576435b86b62bba1a8c35115dd18d653e8af08c670024566463194ee2bc2317c7d715d518b653f8af08c5729ec578462994f22bc22aec55d15e1189e178863a8c4b1f4c57546238f9e2baa2f9c0090b7d12ae25284ab15f50d2e5738a2f0dd50cfe12282590f49010e0218aed0be62b9a192c34b064a320c63d810518f10c9619f8c5718b6311419246218fa22baa0cac19515cd0bf617e830505cd187e203899907d1187667c871f19f510f621e82e68c37040c067461992fa260c57e461794322e3450845d38ba62fca27ac4f51e7d185627a8f3c867f0cfc63845cb8b96307a0d6c1ad1859184e41d89a51291184644c8aec8c1f3c642918f1a8c1b085459382188c1714742868afa8c0f101c576883b12a1181609b80e1042d180e6a387af1a91180673089771cc517e66a387b51a910e2e1c583fd07d917de57488010c061c4a2fac72d03be0bb400282ea8bdf36141408d828bd335546a38b3b1a91179e40087ce8bcb19e43e745e38fc21f422f0c1510929177e1da8566836b06d457445dd85021fec574852100be0c9a2edc14d0ff62ba22ecc97312de2bf21e0c909121a0f0457845d7921229ea1ecc65b07b1175628d816f09cd11be43683578bda225a140caeb05022014574431d88de2bc218dc13d0a6d0c5e1ab8aee86270bbc2f343119226243c17441cb9c260ddc70a400b8626175418883170646329c18d800b188a072c6268c5718bd002e62b831d18c231cc0058c888bab3314667431399c633842ea8cd10626334a2eac32319460d8c1bd834d998a3332191c34d0baa0cfc6398323063a318a2eacc87067e31bc6338c8518f62c7c63c433f8646315c62f4325862a3122191c3150396313a18ac33f0baa175c19183250ba60c522ebc5cb184117560d68c2e8ba72fbc0318bf08ba336440038d928b9f372c0028dcc8b9b2bbc6ec83031bb5107e74d841f1d3915de78785331e2113d627a8f3b0aee3ce227ac4f515e10d067ad830f1eb90ca67b180091ec90c760e58c53065206b418e8c3283970d042e685cb039517360d68c308b97306c04c8c1c84bf2bbc6df82cb1b7906c66a3825f1a9106b6614865d185502c657481ad016206c22e4c83912a1171e41a889e854f2bb444c889f0be20a9c17645c59346268457e45c38aee299c2b2428395d21c3414181fb05d917064a38b95129d0a0e574852b05061c322decae9100e1b0429545bb95e229dc5ca8a7c8ac3158457845b9939a273c17445b78dd22b9a2d9c05906a116c60f081e305cd09ae3f4826b15cd169e0f180868b4309140f081290431167e279843b08e5167621a82d988ea0b2624f84a105d50a5e164829705b22bf2227c451089e0b9a2cdcaef06ae2c541ad459991f2240c1764597929a2e1c4a74595816603842494591848e0baa2c0c097019915be13787d08a7f26044c282ec8a77289c4338a128a6f084c58b82168a6728c45764403826a100a295c70915d1142e250813508f1141624b8b290921018e0318aee8a071cec39b8afc89ff2ba457784830a3610ac1a881ad023202c417544fb8eaa1d4c27cc86505d113d679c8a931e7513c63db87b115f913ae3888b690e1d139643389d514250d561aa8aee89c333fc68a424b9a8e092c6a444df905e253a26ac83505d9134e4b68b7112cd13463ec8aea899325b45b9896a898b2ba40db8b290789130e354869e89833c8c1858f24896709e407c44b185da20d44a844af963603ca254c3e9169e0f92245ce371c91122675482f91d5511c67a28470890f10e42ae448395de146c1aa44819236248c1f24427884e3d3a238c4271e9911be2b28b370ab5118e57386e905121b9a22fcaef0a260d5a22ec5790ac110b6578858f07fd10ae574851b078910a677784a31de1109e7a4830d1e9510963b0875f05d11036490840c882f093c17642398eba1d6c17440a582a608e41f0401980320292208c20505d1103648f82e8836f06dc574440b95522abc57e440388ee2d0c23c43ff95e207941ff44018fae2baa1ffc5750ac50d665778359168a) (ReplayFast.packedGroup 6 0x2522446c82f0d31222e3c381f691130c0417d82e6910b027c05e488399f21c9467d48539db610a43988ee71df2214a440c2ab05cd21ee74589a51d1921e66d687871b5d21de3298969049e1e82428c49d10a121d641d89f48d431a84330486f9566196c1ec82850f411e9e3d3886e90e72d9c335464580760baa08ac6450199043e63d8c79021e045417548718cc20ba2351c2e90d461982437c7ad15f907ee72c8e6e83e707ec0f986a690c7022433348619cde3a0a141c18d030a07cc141485f80ba1f52163c2c7054121761d7896890b70ff41f341f58c9607d432a4859944628b457e485796ee16da42ac41b07c9214e39f86e1084e1ba41a6847106f5214624d8afa909f1eac176484d87d62d241f3484b9a4e34ea423caed0be2211a424ca2f0c21211e51788438c222e1431b48418f561e8241ec5ed05d1143e24d850f092920e63d586530f4120de2f88611106307ec2db43138bd60c4a416c6bf0f521e8a415c293050e1e8a414caed144e209e41d81f78c8e07dc33644b187620ebc32184b0904b0ebc1768835129d208e2bc855c904313cc2ea481f8cae189a284c50909cd2076550861290371f84268481986260ba240bc313063d0b4616682d11429065e57381971646067240ac1e903ce1e52409c17105cd20462f68312901f10dc21a82e6900b00d42c0444d93b2113457847f5825a1fbe0a686688fd704b40b586688fd320ec3c247d990621a623ebc2e70b62049221eca29143910ee21d843c8b03099c2c0427384e609ec57d47d5806a05b401847d383da07ac17347d195e215d40f3855c8f8f099c04680cc8f8b0a0431147c3829619a23e0c44b08920b9a3dbc193165a06523dac1bb037e0baa3d8c5730acd1e665788a8d139618a23cbc6710c4d1e56183830905cd1e4e4e889d305d11e1e41e8aec8f0b26644a4478395d61f84317477b95d619f431146e58dca18ba3bcc25d041d1d7606a8b19019d1b7604a80d08b973bcc2e546db9d963b7a1bfcebd1d220dfa36cce671cf51b5e71e8e568dab38f472846d39c3238ba368cded1c0517466f68e088b9b17442e646cf9a9a358a366cd4d1ad11b2e3248d368d93348c69b45ef9a4634f21c3c3871a290d161a28cf08b9f335c678437d868a33aa1afccd719d50cee19d86dd1cf90cee19d86db1cd10cee19d86d91ca50cee19d86d71c7d0cee12f86d51c61097e12f85ef1c35097e12f85cf1c09097e12f833b06be0df46da425f84be37ba19dc6c906761b4c6bd46c98d8e1b446b246c78d721b3c6a746b98c921b3469c46498c921b2c6924649870e1b2468b438786ca1b1c6804365868a0d94676432185e2004c1c38320868b0d3c1a28cd88bc72bac0b785e315cd17d639281d70be916be57588010cea1f3a052c65d05020292187c7eb061e268c51d8a9f158d15de40787f48a53270432444f594a629421c7cab90d710e165608a4e863314a41c742bd8a520af215cc5af057101262d78048862b0c5463583190aee32021a7c315069e0e1463644c1898213d2373c6e709e91bae26086ea8e7f1b9c375473b9dda3bfa39cceeb1dfd1cde7768efc8e633bac77e472f9d8a3b62394cec51dad1c7e74383828e2b397473a47139cbe39ca388ce5d1ce51c3e71b8e4a8e1b383c712470b9c223892384ce111c4d1c0e1bc8df8865b35bc19646ff9ae20cb237dcd451ab11bde6a18d588deb35146ad46f19a3a34ba005c00b1a191bbe0058d0a862b1bbc18a8c4a8ddf311c62e43299ea60ca21bdcf5106510d8e7a98f56869b3d447ab4323864633d219bc32319e5002e191800b19ed0c9619b8cda86471bbc1a6837b06c60c941918ca48ddf0cdc66f46ed866e3372194cf550651109e7a3842689eb3cdc27a46eb9e6a13d230acf330c291ba6798861489833c3426046e79e1613022e9cf090ba51b8678385d28b973c142e544899e06172a1c1ce9907050e0674b8380883f3a54244841f1d4512262448eb08dbb399436dce4f0db338ec36bce2d0dab385c2f7ce010b9f097c6f543799b760de21b3cdb906cd0d866db83608b9b36cc1af425f86fa17342e78db104be37022e7c5cf1b9d17362e68ddc865b360419643499afe0d2219ecd7d067917466bc833a86fb1b4c1be85d11aee17bc6c345d18ba23652369cd610da3352c367cd350d9b3484365cd130d9333f4363cce906cb0d1466a434f98fe0c621a2c5770d8e0d941a78c9d18fa0d12363ccc5198d15de6348385988e31620d6cbe103590d065ef81ac86530e1419483411ec10ca61948f68870b0e142bb83411ebd15de1948f668983130479085771e2d13062608f2a8ba7174c78f85771e29174e2608f288b97172c78e85771e25172e2608f2687070e0c20f8ea68707122475a43818702107c752438189123aca1bfc37f083e3a821bfc4891d5d0de61bc837f04be37221bfc5cf1bad0de62e68de486cf0d9c1bc825f1b8d0de62e78dd486cf17346f1436186c20d9c12f8dc486cf173c6e943618b9a37821afc35f06c2097c6e143618b9e37421afc5cd1bbd0cb6196835f0bde363a1afc5d11b390d261c183490bde36321a4c5d11b350cf61c0833d0bde362a19ec5d11b310cee1bf833b0bde362219dc5d11b2d0cde19b8379064a32841b04337998a332a18cc31906ce0d7c1a48c9e8633331466441ad867a06b42e5833b0632))) (q (q (ReplayFast.packedGroup 6 0x26ec73f841e94df2994311408599f2074467d40818102021410a4a6b80f6020c10a48d18e362342145c1cd051529963aa875305d1298e14882ec910b008c010801b0b222212087c0230042043a530ca9b0c7109ae575826b14bf18945c0868490c33964430838094bb384c52c8e14906716e4419869894b73854709837115dd0dd61b8837515f529661ba8aee8db31b641bf4a5795d629563fd862e89f321ac27c4a538f422dec3cf41498942052445b430386062bba528c851021a044c1644a4f859201fe108807f042d292e69986031a763542524c57f012e086a1a7cc57069d203603a87b4833f00ec0df819e801320340044885873222122c8c2450b21291e1fe880494872ba438b86bf0d39290651f8a450bb12476578858f03ca157a48cc919123a0ba23dfc91d0cb2189a2eec5db0bb917e66a38d490bf21efc57e4a3d95d60ba4212867b0c4512ae080810309560e62469c4ef11a517a66ab85e91a6634ea46fc61111be07cc17648c99192225c1764417850a1e8420b8966946f26e47694a35829e22da519c515091928c628a8494945b19f433d82e89447025c04c87848fdf05d43f74a0395d619f45014a1f8eae286e5598a809407280c5754a178ffa1e6a504c05f090510ae5778ae900aa146c1aa80690855281e02984ae8ef71dec5754a038fc21a12500c74d15222a024fec82f15d927ee02980f689bf266426f41b595d206cc58981b493f304b44fbc26704212116422848c93df0dcc57d462195d61d343f0862093db09bc10849e98cba03da4f3caeb05021d5c31149db908a125a4e8c9d115d5276613c83268ef71fec3bd49d18ff61e0a3f2c7e10fca2b9c01d80ce8823050c0b8866880eb03cc03a80f0854707641518410856b19b40fb82b505d91426066807b019d077e274850883af33e467d81d703be0baa4e4c21101720852248c1530921271e080810315f5254e09481430cd121ee57386b31452192a243caf10ae6121a429c08300f6083a165c2cb15dd0d3e47d834e870f15d446a437d917633940d68c5706fa2ba4270890f070d0c9645d8ce715d22b9c66988bf064a33bc681460f8c1e214a373c60f0dcd1c7e43d871e86ff254c43d837e8b97183c2e544898c1e122220fc87b083d1bb645d86ec8b9b21e42e6436190f20d82363c8bb035a1b1c6b4436790f20d9a381c8790e050cde45d8336938b22ec1924345835a22ec1a2432391760c8a365c8bb035a1b2a35cc8bb035a1ae212fc1ad117621e412f8e2e938706b445d837c938306b445d86c71ac526f645d81ad070d0d9645d81ad06c90d3e45d81ad069d0c5645d81ad0629192645d81ad0c9234f2378c00b0de11cfe307873e8983183c26046eb8c1e1baa2e9c60f0ba51b8630786e08e5f254c397472992a61ca21c0c87b07010e0e43d8e89070526ee4a98ec09373254c76149b78b26144420e827d0b5617ca4dac0ff007603524d7c14f0cd126ae57585af10020ba4338862293530bac16482b108e906560ca80450335179e2f38aea933f034c58780d0933b252c5c2894c922f245448b82e8932b2b9c34d8b790b6d06de0d78b2f036d26166a3825d1a91260e3ab840093030b2c4b6497f95e21d5c559863092fb194c4b347cf95d61d5c57587fd0f9d25ee0d688bb06ca13841c3861d19cd25e604b8099129125860678b1701a508660498247043123362bf88cc92bf2bac312862f0cea10924aece071bce37c24adce1f1bce1b4249fc4270dd211c449f492b8f3a2df43cd46ef8ea62baa005c8bb0dde256c67289571256002a4adc3370015255e45f8cd092a73adc2268eb88c1f183c577487b90f62bb249fcf59065124ae1928322924f01d403980d0855f2bb42f6846f055e1842492c51309cd247e2cc8358921f187466949038a26123247fcae7006a13cc292c1390329013e02780330061103e292851514291026204840f15f523ee63d810518f123ce1fe83f08cef08040e982e88ce719cc33b82e891172bb44cc888a91e3016447448ef93962a02476cab3156e1592475c2b5055225b2474c0350061239e481835890832bc4559862a8c9f193c42048e58a2a139a456ca271159055e23a847302ae2142471ca2f1439238615588dc91bf184415786468d470ba435d86a291bb0b1415048db856a0aa44b348d995d21c5c35f86a690e721cc33648d786da0baa46ac58f0acd218e57387170d5a0cbc5b3869a813b027443148d389d22bea468c71705d9233e559865b12c5233604b889a91973b8c77b41cf99f2073c67d48c99a8e1ee46a448c78c3a339c1af48c59c823954735431598ae0c52233c46709290d0602180cc835b0d0402181ac918737c470348c199f21cd467d404181a2010406648bf99f2070c67d48bd95ce0bac3da803b032d22ee64d813d19311a8e18f86a291730ebc31e48b789222d1424a48318be220c442348b595ce1ab439a86548ca325d4328896891673b3c77147bd8f7a0bb2458c09305910ade3c38adf056d22be5348a12915b28bc299889315cd22ae064860c9153024c129860c914f33e43968cfa914b26b457e48a39a3e349a44fcae90d7e1e8c147869c913b00d40cb489b8272084244cc5750acd22364ea888c912f351c3de8d488a7f398429f8e62912b093c120894c912704e423c42858f420a143cd4891945e284a447c951049a) (ReplayFast.packedGroup 6 0x31145d081ac86fb31145d0837c92f72e84622897a979b2eac30746d397521b4a363cc4517421b1a387cba90e1d122e5d4848a868b31141a246cb988a2e8436546b9988a2e8435c49c3988a270a4e0cc45174227024decc45174226f21b2cc4506c90c56622831489c32e8427046499742311432446f197421bc2005cba10016347469844279756109a238cbab08e12f2e5d48e3297932e8468d4bc7974234625e2cba91c6911f609c857508f9012e025803096732bc42b28b390ab9213e3d4884e84eb04e42ba8472820f09d40838aa884bf2e845d48c451bfe097a49fcbab0dd624fa5e1c24b1a652f066a98d1f0d912efe5148a12977b2bc4488879897772e8462289c309c2255c4de4bb984aa2bea366c6cd06792ede3af89d716212ed62998a12976728fc50a4bb182622d4a5d7ca271396284a5d6c83b16d9049e0a181270cd12eae7a08ab71e852ea6714890d1c552e9e6a085e8974b0b2403a8415083a21425d1c153156e22da504ca0915dd1f0e12e825905d504be09787c29743343c3ac8d1096af2bc42b983930ab91d663ac8aea890f2bc42d68393090d156e5788b570ab52c9e23d8b2708ed2e7e4d28aec972f016c175495f9002257a5caca371dcd0eee1dd8950902705cc4094b918d9e17325c7c575042d086609c8218971710e42ba88928433099c10c4b8988360fa25c3c41b07d92e166228c6711f60d924b2c967172e259248cc2e912321a625c1c3a107c904960988124869f31141a74b7d8a46382a5bdc5c50cd9224e279889296f30ff41f5432186420b9a5bbc86710da0ba25abcb570ac1084e09b821296e30fa41f289a5124625425b6c99912a12dae04c809712952da6120859696cf05d40bb83b48827104c1fb83e896cb05cc0b883b496c72bc4221891c807b2b9c01d803d03252d8617582b107b52d6607f8b5896bf0cf46a88d66883f29dc767433d883e0cf20d6c41f0359173620f85cc8693107c1a446ff883e1bfa196c41f0659097e20f825e96bb2a444a446b590021ad202bc05700612d6601d875c8d8b1b0436244fb90d613ea50dc91b143528ce0a986c114662ba25aacaf1123618c255cc9cf157124be09b84a108f1228e6aa85e90c06228a126c24d126a24bc15a4b538afe08425a7c7fb14ca0ba436087a4969b33e439e8cfa94c707d45318654969715c42da4b478e8227425a1c975041625a234ece131c2a072c46b45178d4e1a74031851706a11a6e34d8b670ca92d060c6819110492cfe3ef87e715f92cf6597831a967700141764b379206144c05a8496966b09bc2db4b3395d61d5c57f488581262212597c24904862bea594c15314652c9604f80f8962b2bbc1ad8b15062d2c863ee87f90c5d1d465108a3f14391d3e3a7875105d12c7e76788ca963b384c2cc8e1496372bbc290805f06a1181603f860505d52c662998a8314252c5e29083d496232bc449186308c5b2bc44e5862c883f35d41378d728647107c1918b0d19dd0c8e1918d06961b33e467d8ce716663392585c5ad10b70e4c42d40e78422039c1094b09812e099c1088b07966a083a582c03d006e0672581caed133219b2580c3f1080a0fdc57d4aff95d61fec3114af995ce1f8443d43d58b1e0f5257bc17311e12bd6338867505d12bce577805f08360d420e0c1c1037a2bea572c9cb084a2a0205ec96317222592040ca6b010229ec05e4ae38072016c0d74ae19cb23b9c7378acd146d2b7e66985cf15ce340c68288bf19ca0d7a565c99d15d92b1641783110d312a5e77b8ee31d9e29dc4dcc6011cd522ee57387170d5e195243fc043006121f604b82108c5b244431648799a8e09646a4423990fa21fc11c462d951a18b237dc7fd0c451a5654b86948deb1bec37a8d471a9234fc59d8d328e5f266448889928c5b2bc43148b830c591ca63388675063d1c7e7098e1512022bb21bfc71f06fd0e0e1c1837e86c30e0c394433d867a0d8219bc3371a0d107e1918d0886ff26e4397437993723b5219dc41f1cce3a020d6c37f10f206b445d833a86cf0d9c43c83791bf526ee1b38df68a470d9c6fa441f883e26ea1c0ce85070113fe2918aee885710ac27f4a4f8b722b2a470c015158920ce0be883288ab115422c8a4e87230bec1c888e0888324242204009948a0022208c1270821260e4c18aea911b10d4470481b90ce22323cbc81b15d51d2e3a5863f0f2d1fd60b587f488df11bc57645e18b1e1782190c00d06412a962c18aa491d3015c47447ef888e1fba0dbc1b715d1210e4218aec8667026419945cf8dda173a554c09f01e91d163a28aa895bb21fc43e82e895b720ec513864695b32a443154ad7956618aa56ac74d0c512b4e468899495a32a345784acf90762bb2566ce8307012b2e17486c10e862ae2564caf110fe2b1e18f8630958b1f0446e4ac389fa126c23d4abf957e2bc2560c9cb151a18b255fc90915221d1c4204abd92122acc4b44ab192122ac255dc90915e12ae63558660953f016407b41f9953e18e20f8c1f903e21a9a558c31f08811a8635d86a088832a443a38a1a887f10fc22082e6955318fc3df4aa388360fc254ec0430c952a660218646952703d458980f6951716e45094a878e3e1ca2541c86915d923a60b688e894ff296c52e8afa94fb0d944de84e1117e339207cc0f5162a03e253dc07300ee085253cce6b14ef)) (q (ReplayFast.packedGroup 6 0x26406a4c9d800a213a64dc3f7082a0faa64cc69d05ea2c7230dc3f70c35325e1fb885090cb05e406a45698ad2219230acd1f1a662f1c42586149013196c4b4472b875e1cac2ec463393622ad4404863291bb0bec46e452584ce14925f3c8c900062f422bec7e30c5d0d8e2be8be686530d8c1944c9590d22852649c6c11459324633c8c52991f19745494c8d8ff61d045254be39542190c5f1488f911e0ad44a84c8b9cd60e0261ec9bb1c1516fe61e8b1c83db07b42df4b6984de26d2525c6bf0f52292a2b8cb690f390a3e14782ec8ad715c42b54b7396e61e9263ecdf318fa379a3bec741109e1df21bdc583151a15721a6c34d06f5286e5468a1a8c1f39bc7358acd0c1d292e3d28b7310591c8e5258bfc8e431c843918afc88bb208c5ad845c99132d6c2ae4c8784ce07f40664c27862a0d7a5e0ce21179111761c9845c8c2b2f0430a8d5109c200146134c45988a39022b5c56b138d2f962c28be48d7b273c3a986a50d7a1982642c3810705183e53b860e9907379c63e4c819a3e349c2f78bc098ff396c737472d956a1cb20edccf903b633ea63ec5d1179637fc368491d886615d448e45bd8df61a2c2de45cd9a3e1ae45c88bc30b992f160838850977315e448e43db81fa040407f83da96db26645b68ac596de253a39dc5850ad6157a392cd471a9206c45dc45f58bea33e225fccf90e4a33ea1bcc3791dce10a477c873b097d23761ce88dc90cb0bb41d7866e8dff21940c08ac486cf1bfc1b3432d865a0d9a381c6ff0e05109e196870286c7109c1b1434d884e0d32387cbc50e1d2fbe5e28e4697932f147224337866e2f22191c32317910d266b68348978f34145e34b7189522dc237dc6fb15d52fb66208aea8e9f2fbc57546a38e9e1a8a2f2c5e515d52ede5f68aea8b0f161c5784b47976e2bc25a0c1c516812ae6577842300be0d5235ac6b515d120ce0b2883291c300444704915886205bc27988e48fdb09bc3f642718b4609c2223c743157110d65a38aea872310d41c84411888e104240dc91510350cd609e833498f700ec07f81bf00a201f240ec3fd103931e61c98b7897ef271c5fb8afa98ef2ddc50a4c75938e03d2503c0ff140d31ce3bb8775133931c605082e698df15e458445ff83d2023410843138bfe0c4a636c08d0b7d31ae44483e498d30e4c1fe884c942f196c50b4c658aea1572631ce6f1c9a3962630c2bf0541317e1cc80f298bb028407845a7956e02f2048c0910b4d022e04d808a938305b40b582e68b9b27042e644bd96a22e2221fc4bd1ddd04be1cf83b5087e04ba62dc7fb0e82188a62ccd510d991b1e7268e54867b1b1c19e466b8cd62e343264c558aea10fc2ae4c5393662fca44dc5751135314627085ee989f1b2460284e08333066c5878198864b0c945e34adf95be2f1a626c62f16ea1a125e5ce1f1795312e140862e98930e645494bcd946e2f322dac8510b692b56226843315a90f6e08183da988f19ec56e43db88662ea41ed4c459be230ca621c6031aa12c8e49382c8918b39bc7038acd1c3a0e0c462860e8b6b2ea42b6c47b164611d2138c5010ada101413885b498831d0437dcaf50df5075617481d50a5530fe5488af0987b0bdc34e46cf8d9e1732097c16b025d30ee13c80f0918b2f2c4628a768ee71dc43b9894c8bcb1ff42f24c3986f23b9a367cc150d9d30de7738381146d30d66698ae715d2339c45f8c1e9867381c6114c25973628542998c2497832f041258d509863154c29c8210822304445284c2f84b21992616cd6b069111f621982c908f92e3e09c8b8e985716e450c4c299a062f1a5cdca1517362842613c8a71191309621982748beb17d467d4c239c3a2f2a610c9c71525307e1af84e0983b079c0f482e69837010c3234c1983d2222225ec4bd1de1305e2708d28982b13843644c139c26385438f88fd15f918565e08d5109c226140eb4489891211c630a8470982337cc7034c0f8d922e42606ce55181738745e58e409813384c1b68e148fe31fc45e54c0797a200144644c0599f233ec0eb82f50e492f066948bc0969728dc7978b4a98070cf46948d67178334cc5258d3b1781300672a8a7897ff2a345404bfd9ace0cf25fdc021004a21e40eb8d510ccf13846948d3a8117022c3334b4b9dce3be425fc6e1127d09a61348b4a897b12f425f82ea9163258401d88b1133d2fe641d8a8d111d1ac641d8a270d612fde13b80f2825f07ac097428b8516197a5fac7590c452fce4cc886913252fc61da83e4849b289c550881d0c0e18fc5bb824c97df2bd45f6474b8cae1d2a5f6c8010bce2dfc3124beb84be379a5f4c82516de12c25f3c4050b69161e2c38be58ad61a7a358c6b113e91b4e36886d297c725d44ce4ad595e22a4456a4be19a8e1ebc6a44bdf8086015a5eecaeb0eae295a5edc1310cd12f66542862a97af1b043304bd595ce28a445d4bd39076251a4bec97512f9256e672895b15d12ae63608ab892b7270c270890f14f91fc66ff8df31c0e256a396c9bf0c650e3e1c787f08e4b1c9439682ec97a3351c3e18d48979f26cc4c9482395e20e4c4114bab85ea0bb244ac13917410ace159889505d9012e019804a8ad31eac3d488248acb2bc42b485850ac91ba63748470975315a42b68afa9743160c546847280cb018c032460f97560de43074a7d9742311453e41ad9752) (ReplayFast.packedGroup 6 0x2fe28d82ff16ce139c27781df0aea208409281e507fe161c2c683b500ba00c42098043165e09cc4698593063602fc145441f8ba639ac20f88728fab0bcc35483b500ba1f5454e803081cb03940d9400785fe001a064c0cb019118ee2c8808105d504960f0812481930324107463985ce16c4092450395e21d5c56b4229846e08a429b44db84f2017c28d841b18ba03cc03a8b97037109ee16580bc82270724175410d934609ea077c10d02260baa003c0ef09b6001a038c679136601c20e3c96f075e17c4281407189f21cba003c00701de071c03843a395e21d3456c41c782a209e402f851b0b4a16ac20d84af199e232c08181c714350ade53b8c0d1cd5001e15b80070eae2bc215bc00715e22acc15b4357960e27b215bc0070b762bc44ea89d70df5071e2c48c5d17ee071c0dc427b951218e2077caed00e2001c077887f0a36001c3c38aed133228bc1ab8af110d2222c399827b0ebe1d8418f891905962bca13dc27900be2bc4484851b04f627544eb831f145a106c1ac80f1199e23e432e82f70c760bb213dcaf1121225fa077c071000e2bc4484851b04f6017c13c84690836332407880ef07520adc05083a286af2bb4435835690ff2bc44848c908c9b2b04578459395f62cbc131821484f7001c578890912fe1ca43e741698b2609ec0b442b98176083a09dc151092501c600380710276106c0038af11566242428d805f15da0d44165897d145e017c664878715da26645c9864d13ce03c4667865d05ee259405e898b056904ee5788ab30eae242431586791366196c55e892d11aa264a038c071000e2afa038c953000e2bc45598757121201c43158a8d0b0625fc22685ab0b4a146c20d805f1992132c46a892f199e0e64140827701ee18bc052826f02760ae45028aed156624243c389a503ee1ccc43f42b9970e249c1d4806f0572028a1d2cc4b01e10e8e66c83a2857b0aec10742b9856e0af4054413b81d203bc1ae849307da04ec4284071800e2bc44848ab30eae2b1428d841b00be3324578890908d22e2407783a9056e0ae41d283a3011a01bc0388a93073231e606389c8958b160c3154953800e2bc4484897f0e521f3a46aca0f12fd232e07483508e8b19ec3a248739db610a446547d789620ebc56241b582ee2352003c2ff000d02d605a80dd03691cce4398aec800f16b400346fd82a61bf419344578fc218ba15dc25b04ae0baa00cc7330bb1001e576800713320064576805f0f0e146c20d8cc9145e254a00cc43915da001c4cc85750fae15743e881e900be1e1c28d841b003203a41a8401995da0b9c1f98a2f02ee2a6402b4007800e1f5c28d805f0836332421c846918f22e240778b67056e077c27382bb08ae00641fb840516ce0e7c2ba8439123a332c1da8057018a03cc549827f014601dc03c8bf70b0a0fd24a9c44315da2d9c1e688690c8e010c02b8961076a0e640f389528feb079c3fa4ce9918e255c614437180be29641b88bf699c71fdc317442f820610ba480c90115f9140e28185b697031e745c0879e808f010c0234cdf83d2021a489c09301a919364828991131a222c4b680bd075e197417b8c4888d30bfc42a425d95ba264a003c91319be1f5c3fe800681cf1f0c29b400785fe16b432d851b08722d9c273846908ae13bc5768a2f03be0e842ba87870bc2332c1da805d0062104c021800716ce10e466583b500ba0bfc018804f0a3616b427384570bc211a41d0839315da15d43c387590a8a28c424b8a1b02a60b2c08b82eb0f4a024c12e80e715da0bfc4b8841b1712187c065864d041e239c42740e78992108c1f4861f019625444a78b6f041d001e39d855f156e162c57d800719c6054c24982cb017a259c21189bf07d2187c1aa80c90c9a2404073830f0bb1338e3ce892b04aa14da670c41907d1337e48982ff0b5a106c1f24cdd94ca1bea594c0bd142e0b2c5944081812602025c9c2cb06a1244e4828c9115d901f6089807c86232bb45c98913062213e41ab4cdb84de033266cc2b90749335e3ac87fd0c45231e2e78c29118e2f1a66ac30b0bb102c60588c5e999f332462f4ccd826e14dc0708478999705d40f3814d17b5332608b811d06b92c9607e8b24998f045c08e83529437051c25088b68f271d5c3c98a1a8fdf09143f74cc5822e047458a4c5d82ee05d462e82e69987106c1f248d582ea0b9a3ebc7d715d91fbe09b85368faf1f5c3ab87ef10d228bc4cc82ff12121e1c28d8c911566106c02f888b0cda21fe5798a090596045c47c897d05da0bdc1cc8a9301e6197414082848faf1fbc4cc85ad05fe1e1c28d843911aa0e7c1ce8b6709ce28bc23488690fae21fc32348d58aea10e40f285ad11a921fe02e887e8fdf330c2aa82ff0b5a146c5b38cc50eae2acc27385470ab2115c23488b70a0a051c3f78153022e0ed450b804f00ba0bac20d839900ea02945494cc5998615545b382ff0b5a146c27384570bc1330e2d682ff08360f92660c74d0fc22dd2554c0fd15512dd63428b750c5d32fe6a88348997b04d41754cbb80fe0baa654c34f195132e632d87a0996f1f0c3d14cb58bf22d7a659cc57170932c600e801b003e22f2657ce210e1d183e72a860e995b17343658603172132ae41d82749953173c6144acf959e191a653c98f0c45329644b89850be9328e3fd826f0c5d328660d80d4993f)))) (q (q (q (ReplayFast.packedGroup 6 0x139c2998aed133221a441b841b044a017c342862f131e0a04078865d01520494082841b11e6028a054c32f116a0f12051c4b10fae2dbc41a8568809f02c402e80a300f2106c02f80a9079a0e4c1d085ad0a3610e427385331042031c1da804f00ae010c0628af2818f10e466540c585962bb443489990c8e26342648975126a24cc0628aed10d2266420d805f04de0a2c16182f705d60e6405f40c5906e118c1d840bf924e2a4a058c5ad00f22a8c1fb851b0872028c27384ef03be106c02f80b100ba16b403c8aa30a36028c21c85750836017c00388ed0152106c4c688dd183a015c0628a9303662bca058c8990b0a162c5fb40a98c460a043fd842a814701e42ba841b0b5a017c02e8439000e146c0bb817516ce2a8c57683f7120a02c4051898d087205dc2d68b670aea106c02f851b11da23740da8c1d010e197405e8b92814723b452f826b0c461f9c3ef82810ffe03c4079807501fe030405f865d120a2bb40f48c1d01460a8416380a9057e25f44b1896506320bac55c85d905ee16641858388817f27241cc8bf31572046457940b184f212bc0f280f10182031c05f85de80f3179402ec5ad019202c4003805d08d22e242ba83f70836017c28d84390b5a139c2778ccb076a013c02b80c501e62a4c13b827f10a2055c46981370b0a125c16182eb057601e2112c05f189603ca03cc07907e9017602e87fd0c45017602e87e116e9017602e822485230d5408c835081cb0b0c24c405d8d1a15d42d684130a3610e406484e709de077c02e85590a8e03940b48b2f0622178202ec43919960ed4064804f08523b6c00386750b5a104c02e851b09ce379c4108cd1138a0c8c005834f118e34b437a8d1f1a4e35042f48703161638e43008e4d15da39dc0588ec71e5e10b4699865b1a760a442a28d5d16ea2ca461687e70fbe2ad4556852318261c2c2458711150e1cc46ff8af31c160b0c7108bd11792354472c8bfd1cde37c45668e07146e308c7738e411df2395420f893e852310e4216865b0aea1a7c5f28ab70b16234c50b896304c6054c165829087ff054c1ec431188b214da148c455092508962d6846881cb2acc32d8b2880bb15d428d84390b5a139c1d08909071a241c5c187d1063a157459c842308322adc0f482730cb61b040a985a70aca017446980e5064d03262d68656817f089410a40b18b5a02c4359843914521f84410864b154202fc576883b133217b4434866d019207d41608a630c861df2064c9f50b7219ec34240bf81621f8435984391452208432a864b15422c2c32b8aed0bda11a45c483a10faa184c126863f052216e435840b18b5a02c44f189e113be15d421c80070a36032405f80b1139610f205fc4e71396283c4e689cf08b611b405f8a2d15da0c442b78999144608445678bdf07fd1bf61628c1c87ff307446a82c50a8a125a064c0b113be272c0648b74816328a42d680b084f70b2c1a8425585021bf20d9c65d04f502c60588a8d04a902c60d980bf07fe02c232bcb6708d102c602f851b083610f4576883b133221a43998a1d141218bc1b682810e0a02c221ec439000e05dc5b388d487ff06cc05f826f00be15d421c80070a36106c1ff84e708da2bb441d899910d20d443998acf0086015c504811906ee10f446e8c1c887b157403f83b505d604fc5ed43ff8872001c0bb8b6711a902fe32b841b00be15d421c851b04de02fc2348b8916ce0fdc20281df09ce116c236843d0d3e27b410b814101820ffa32bc41b00be15d421c851b08d22e243178b670502139c079845b08da031c06080bf042210f61ce8b670836017c2ba8439183a151402b804f018a03cc54982810cba195a0d9c5ad16ea06cc06482559212287a064c77904de02fc13785750a3610e4003843d09ce11b42ff845b0ffa196c2098ccb11ba0b9c02e804f0062032432b83ab0b0a162c2a288d304aa085a3bcc90519222bb205fc575087202fa32bc51b1436125c51882c302a60bac3d2864181261de2064c5750872159418e884d0756162c064825511a510f621c817716ce23520d9cb750b5a09bc2ba84390a3606cc3388cd706f6242c32b864116ce084423684e683672bb40d98905192106ce21c88210fbe09bc5468575000e146c66588dd082631f4472846d0bfe0b9c02e82ef0cb62bb44f98a950062010c32f843d08b610e42618bd702a612540d985850b16330a21ec38d16ee2b3c21e892d137e2ad44b440bf817e2ce2661c1cd11a531f621c817716ce163262ec3b5198530360f28d329813122c3884b978f760bb2583c28101612b6613f85f2958b1ff456245a7876a0b9c18e82c70b4d2b5e2c8836f165d27be0b787b5037120ae57b82e68363351c6a481b117a209541b789ee85270a4c5b9882a885701d4215410d8fce0432562c7550c4510f65768a39107610f45678637059a1712560c7e10d66195254ec6430ef9254e165859a906f20dc57641cb984631f460481cb123f2f445c848f9920a2a544b98bac91ab2bc4470858c91970d3c463435784de0d5a43fc71b0cbd21ae54884b0904f162424a4593904e2bb20e3c973038d163660e8c648b0f001c20d812487ff03cc13f8bf685172bb448f866d108e1352139ca65142d04965b3857505fe20845768a2f19960ed402e804f0062187c02186471086192c231883b123e04f423a82f50591) (ReplayFast.packedGroup 6 0x93e6328af0845f093c117879c8baf15d42eb8af090331abc4ff89f48c130ba43048818866f0cdc67c8323138a334c6688b3119f50cc60218330838f071c57342bb85762bba0ebc7fd03ad0e1e6518aea836b07941c34057836a015a19ec9bd067920de41b8ae68397072c577458d8b1a2bc2528cc5515e129364828c528d632a84358458785fe161a149c287052528ee6608aea946b2b145754a1d8896332a22ec45d15e115f62be8aea9413316c575473b8e762bc24fbcbb915e120ce27f8a4c8c532bc431a8b990c510e6e4198aea811f0e6c0474809860620224f9cb730f45116e140845a821b28ec086427b884609ea4f7ca5f15d5217e180885e90172dd457541e383c631b2182c30515ed1cb6405872c923b247457848dd889223723a5c90b0e951bfe0b286fe91ab235473047438e86140a4f1c01f0036044a4efc0250042044a4dcc4330bc1266e7638bcc92cb010c066495f84de0102044c0fd0112267a4adcb2115d5254e4e58778927f0d6c01f83508f6f1edc573455d8eb2160c536855c8b872adc2e1438187021804735445988b22bc249ac9b9070124b654a8a9b15f91c2e4ad870a920f257c57546bb8d761a94438419d809a0672195c57f05560caa480c7870ad923fe24b8b2b092523de17f882691e710e441048e585d22ddc57a88108e7b1cf42db48d7856215b246ac9771cc5231e0b78ae682232bbc17f88c682172944088810b0591231e28d8af280eb106c02f807491570534173487d81fa1b7242ec905192120ce3128b7f0c45107e57382670272107c596819284ab0954415cb2d035d209e1fe8b868bc7289c57645038bc62b7a0f6caf11236140c5ce897e811f023c0f6480985960d42401c2c3162d1f562c185790c691e960c281870b322bb23bcca2714251d0e614861d15bd1c2e6728ae915ce334430e8c1e8a23141c28889c68d0f1a1c10780c3016606da382c95312cd1bbe2c78a3480df0e64255806e82af055c17546db95d61d343c145cb8db6172a19ec33d17f91b361c48b910d732614089468f84f22c92343c0af016e06da32bc00715dd0da61b48b2e8cab099c43e464d83761ed41cc8095812a267a324c06b05cd18e617e882a828b05144f7459f95d61f743fb868687771fe440185d884c317641dd421784c2085a195c1390b3d0a861508af0858f0b1c47a832a8bd31d0c5eb45e38dda2ba46738cef19d1169e6938d41114516964d28aec8b0f0c0c5d78aec857b15ec15e433d869e1bb46778c291a521924621833c8adf1b8449f456987fa2a8a292ca29142513ee578857508661572277c7fd10dd136e105822f133912ee0508c3a8333066457344b5811a04ea24cc41d082a070202bc2e70f2a015a23bcc6711f6270a236c4310592224a21dc43b0c71088e7358c3683af1d0431141cf93662022089ccf919f6075c573861d15d2073c089421f8446087c078445b8cba1a3c07844598eae18c221ec757044910ae02f89e7083603ca20fc52515cd0f16573826711fd0ec6407850482130e4c5884051859221440288277021203ca1c4cc5718ce23ec2e643799db60de21bbc99b14c10d8e3ac8a56867b0d3c3768cef18520d7c2708c811a3e1ae419e8bc30d990d763ac8622865f13ec57f431996ee20cc1744311850a2172003c2ff000d0b1e3d388f706550afe5768a39159d0aee07e8399018e0b0c1a942a18b1e0f720abc2c900df0b0c24b404f826e128423a400782ae01bc02f804f15e2279c20d80f301fe01d408081691212001c2188ba50eae140c55985d7151a11d409b82eb0586146c579428b91fa24020efc7ef0c7505a627785a504da0d8a0abc06f009e1f3c578406f886201ba09dc13913ed032e06588aa824b04dc107406f82ae01bc20d805f04f2013c578890900ea12bc003851b02d2054409d82c50586136c09b8a1b0942049455b864d08ed04ee09d835d00c20b22092c4e909de281c4e382c9104d01be0ab806e81170494392406f809e2bc43ab841b00be001c28d81df0f3201bc15081df083614cc2658aed0c3e0aec5078007009e2bc43ab879900de106c02f851b0a06160c145865d01e203dc13f808b05862bca145cab30eae106c02f8af305960b0c4be828b050a1fec58342bb809e077c4bf42a189ce2c9c2d285ab0936127c250849d09562fdc1128a9307ee09bc49382eb06de2822037c41b00be2bc427184cf164e126c24f84a1093a0e640798a9304ee09fc580806f036a2acc0008b47145a104c5c4840510a1077e027890915e1055e0ab804f0eae2bc20abc04f15e21ca455985ba824b0da40d840a3875e02644a7404f809e1d0405140c98b5a11a2058c1310a6d028e058843915da28bc20d85ad0c3e03242ba805f009e1d64377875516ee028c027875515da16b43778b7708721f2c2c340a384d6028c17785ed076a210c5ed8131027e01fc24180c786ee235a051c75515da1bbc5bb80c714ca028c1da40c98aea013c3ac84390b5a1d5c2ae40c5920a2f3a058c4390b5a2d9c02787590aea1d5c2ae40a9896a12e44e340a3905e2a64018408b8202040c1cc813708e611d425d88d280bb0174173407984de089202ecc1d0115013e03c805d000e013c3f080a3087216b403c805d009e178c3f0851b0836017c317828101e219744c68b670aea23b405e8b92814710e42d688210a36)) (q (ReplayFast.packedGroup 6 0x310e699800b0dee1bd43018d1f1a5530ee0118025003e2adc0ab4c0d886216f24cdcc0d05d5231e00388c690c307940ef46b7829a1ada26bcec70e262a1c430899a872b13fc26b8a1481230e54048469b8d362b9a5cfcb9f01a112ee20d84ba84ab2ba4140815304a930de279881309cd2d0e5a1894e94bf07943f748219042297a61ac0970af227e60f389f8985f2ddc4484c2591222bb2060c399018231e22a8c3ed0aa20fa21f3c54d0aaa0f9a25dc05f097512d600a800d183a12d23b1c303104e2bba335c66b15d9035e32a826702660bac1cc80d687f71d8c3d143eb8b460fec1f545cb81c214da238c5cb08e12f4e090847293db079444c4771827a02643b889ec90572ba4290815110aa09e402f882a8cd32a845e9445190762bb209fc129027e114433445ab85fe16ac6704c0f8cb626cc4b1442f87ee047c2174c0d826e1644524466f8c861eac4ba866e97f70a044f94bf1917e2ba2424caed16ee21225a9c09716a52f2e4918af08acf16b422185668da32f2c6ff86d08be7025c4e44421884214742f94be597222f7e4f18b4d180d2156574805f0a4221525eccbd90aa61564181841b07c9201e40386c107b12c5e1628b1697b321a45764b7382fa05840b38aeb145a29ba5a7cae7147217b4325451589fe14545cd432790560c9a56fc44314251c26279870895b70d7c6f385228d271a44349852a955704cc5b940fb81fe014c07d4a6386d60da24a6cadb15d923c607f80d78076035a474c7870c8d220e5598cb8833304e40cc45c18b8225343c3889489072aac5ec411995de106c58d411195de044417f841b00be0464241486595d2339430e8c1e902b169c61647f58fc200d4573470b880e2132384c43914c51a7e38586c8899b0c0c29984cd142518560a985db0a5516f6161849f11fd153e22587f489c306ec0998c2e86fb15d4219869e86bf1c246ff8e0a84e722242b442318d8209ca0fecd55181a34fa0edc41b14f90696116823501e105ee1a7835e805700ac57740ad87262f7a015c1e9005602b41188889083607946ae8bfd0866334c573834f15da2b7c2e78be5186a06942a7839307422e2453e840719ca0d7c0bd41a595ce334c62b88fb12f6319c575834f186a07943fd81e9015a222420d8759170e0f9420283f70a8216a4311868b034a13fc2908b450a563394248835f09c2076c42841a5869e30d40568ae703fa05b40d282e7058a12320fec34f186a334c2e78adf15ce099c6998ce506be13845fd861519f201bc0fe886482f7138430a8cf91106229c0bd8a630fad08c666988fb069e2b7c5f28c0f186900ae1a78adf17ca00ac1188c6711f60df2118cadf17ca30d40158ae7046216f440a830115dd205660e82fb15dd16f657585bd183a23c457745bd8ff600043ac85bd0c4503ae2d185a915f500ae56f8be5186a2bac474830315ce1fec11887590c5e09bc40a8c25142a03ac09c8533183a00ac3db48e995de2b9c4748c1d058a14845794a7d9112217c5f849d980be106c078423195d608c41928be5069e30d2118c9d90462307407588dd15dd08c64ec875904620d3c56f8a7d17c908c6577841b09fe30741628b1b19ca30dc66989c519de30741ce80010ff610cc573875907ca1504311862f0cb60d3c6ae85af091a19c41af8bfd04622d3c3b48614986f319c18a8adf17ca23ec1be423d956e08f253eccd315ce315c47d8a7d0bca319a4ecc9d900b22bba4eccae7006a00c41808aee90ab2ba40a889d8901b0c0c434885515dd06860d0880c983f33bc6144c0f8eb21b0c6338c5712f5300e6ae8c2c97ff11342218a1297cb07946ae8c028d77058c0b381810ebe1aea4a5c9510b4a252a5efc889104d2f3e0118025003e15cc54c4bcd880a325a5e1cd3f1aa914962dc8524977321a43bc4297955a2ad414b4bb58e16303a5d8c7f70fb52eae5bb8bae96df2d345b741bf8eae18d20dcc055037e06e205cc0b90186066a58dcaef058a2c6a11ec153047a285a39ac7fd0cb60a120a5c14b0fd5070e0e1873515cd131e22684c71769254e5bb895296632bbc6ff869d0e192c165988af092431f8404b8bb0903f248440f4a778376065a1e5c2a518c100661e58018833b2c141ac8069033926be09889ae8b372bbc17580c70586166a1bcce4d0c0239547378e6b159a29dc1c18378895712ac25384ad138d2e96359864a8a0f141c24d88fe973304c400b8c1d0aea01fa537c7fb14dd08763d1821d0f352e4e219885108f12dfe1fe8340857f17b415f481182c213e4408418d831a061457388d10b6e17c4576452795d2017c29381ae96eb2bac3fe845696e7079429b44578e82115a5b7c8c11756044a5b3c099122e189a5a3c6c10ff6213c4f94b3193962cc2206c40d143d2cc65478628812b0ff404a4b2d8806235a595c07f08d92ca618488e896432bb44cc8ace96232bc42b984330541252e4a5809901992c2e2c7843302912c1e3ac85570c612c062d682ff0ad12bde140839a958b1d643a688cc8ac32bc46448560957324244e58bfe953310cc46bc2eb0592235a54ac15302a21e6a268c7fb09a1298e3c38caa94c30c7c4484a5f800e2b9a26dc80f17b513564a884db09a915a61c9856893ff09e402f81b8937b13cc20140958732025417544b9849212e41fa48cd84ce2332385c34f0e1525ee4bd8a7d15cd) (ReplayFast.packedGroup 6 0x32743cf4d199a921ee46a34d17804a008c34e4187830a061c58e4c978322071458e4b3b8036007434e49838502260a582c3af1a252896578874d1609231e4848ab3062122ae64b8aec8d632cec089460f982e357439145d19bce320c2e88b668ac321a4342867b098907f64e981fd18050a4e14986b087c339344638e411cb20f84307406d80da22aa1bbc7e3144a0dda103c207076a15824e8cc170b9e270c66989d119cd2d3e32e82548efb2d3c2dc863f8c7e344c4b8877c918b37c4386848b16fa00bc3888e59118934564e584409a2718fc485899c9a23384c1b88e149a1f194c1d5470780c613fc38383268ab70ed40da412f825e156a686cc510059342e3688e409a1333bc5d24cdb8e9a2bc20a2c14505d523ce17f85ad11e5335e25d82e68bab0bfc2ea4c8598462d9a435c90910d52b665178a14898b289c2dc8a128313286c0ab417f831205fc262441d8b16107456c42cf859e20ca607cc3d005d2c9e6f888c693d3305c62848e785fe1ed2463cb4719ad21563ff82c6878b2b9c173881307891e0e57488c710a917de27f85131421138e29984f31425137e400878319a60832216c90915010f8672686011caa39bc7358c84865f2ba438d85f6823b047423a41778aea077a017c95d173100b61258b5e8023138c576817302ee2ba4216800d001e00bc0148aeb07c22c9c577802d00220bbc26f8991065d137e57384390a2628bc2ba890515d61fec4cc856908360bf414882cb09be239c17b839912c20f342b088ed0eb2303c4f4828491cf0ebc57385f111ce184226fcaeb0ff613244c686250ff20d7426f84fb01320f3466d4c0d9a3e32e2216c3e1164e10e42164bbd95ce18746ae8cd1086a0e22593c17715d22bac1f08439005a00bc008800f001a246c3ab8b330bca2acc2ba899115de2634289841b05fa0a44165898112c6197454f839905ee24bc02783af0a66222a51ec58b0b0a2bea1f0c17715d22bc41f08bdc8ebb144c60643e195d60f843ab8af087c32ef457783e1005209bc26c875d01fe15fc21884cf16c1136607e891287c305cc573817715d22bc4361891109b200b40178011001e003421884cf08362bb417e8291133221a451782cb10360f8407e80ff07320b2417b892f164e160c3c3888e87c3106c5758af105de2a7c25780f30cba0a041f0897f04ca28f25b0c92f16c1341e5758679176d2b3e06a8b9f00862b3a682cb771299340e0118021003609bc3f0863a9a03318468f85a6963337c458c4c1995e20f943e88c19049d14ae031852a99ff05bc0cf4cfd95ce234417685f10cbd2da65b4862e99ef1e5448a4cf595ce1f844314cf3880e0fa2678cdf30ba109d62798274891f123c5ad84928573038415c42558f42294c12a879e99db35746164ceb9e5e151c7964b1d963a2bb234ec69d15dd33a6667870e99c314e429e83e499b308344328cd2848b18746138c14842709141094bfd99ca2ff25b7cb6f1829335e5cc8ccf9bfe381a665c8d10d4d0c5e18b8b4906a5011620d8a06806f011401b81ae9987099c4488ae6896724f471c40a18142017c1cc84b2984b0ff42c0411995de005c00a888902311ed61818c24869f1d6414086228417082c1208b80841b0d3c6148bc7161a05ea103c207041a033203ec7b500fa0baa193c32715d1316660a8c5899831d044e84b7f812e2dfa39ec5f10e7932e66288b5f160e32ae1258c90974b30a44ab8314932f265c4c94a39982a255c36441c98f6a0bac0e4869a888b1114162890290eb144c47f472b947221d2295c05f0a550afe15f8aec8e4325cc390872a95af2b9c51c8ba495832b04573436986d20dcc2c84619985a2b6a1b4c36915ad16ce30c88d085fb2bbc17e85b305cd32a64ef8c98994705ec60a4ba58bda2e9264bc83b133219b2648cd33182932263fd879a99030fdc5fb4c658eae188a62acd3b197d0c5618a8c29178e2c346134bfd98da33bc5e3886519a6309a5f8cae719a218746544bef8b9e305c669861d17e2334240ac6f110292f264bd89d30dea3184640434598da0d125ccce2317912d9e7118bee8e1f388c38749bb9c422fba1afc9bb06bd2d1e4dd8e0c8a47148c1af4b198a4638321a4cd5306912c1e6a98bfc866f0cdc6954a6f866e34b2005c33700150c8e1918d2a93a70c8c696497b8646002a2f7c97b0bdd1b264bd86c88b9f25ec694434f869e173a376c34f0dd90c5618a85ce849b0ff412641a382c22d9a0d0c1a30341115e22b8aea8ff329bc57544db8026136a3a4c749168d182657a86088fb71fe43ef87da8ec721a43b1417589e62c6209fc175027d120e2418af08c2b053430a437d86fa2bc2490c26f124126be0f089ae897315ec25c481182c620420dac43303691ade0b586b6872b0c0c1ca466f8ca619ba35dc9d30d75052e0f0814a914711345834743801e2e62196cd5d069e1bb41918c6718a623ec3a18c55065a1d046168c65114625ec4e88cd2988725c441f84c897770e5c2584ba595ce1f845d248a399ce2ba463388fb1775140e6ae8ce7066e34cc621834f065a140c45148158dea2052640cc2d0659205640a832c98fb28bc63c48a3914630b263cc869142531b618a86ec98cb34b46948ba698c334cc3018bc298b70b1418b4c55801634b437a48a39a5a34fc4514c5398ce23ec1a24c4b866e347c0058d2b0de9))) (q (q (ReplayFast.packedGroup 6 0x106c1128101020613d47268543147a3cbc0428c170e4637c45a38ce90e222a1c398856f1df23b9c51b8acd1cde39642e88c57195907460e88ae7040e0e7c577841b0a9e29f2103c1d115ce1d04577841b07ca0bec42f852100be10cc13381390aea153c60e88ed03b6023466f821b0cba1ebc12a41d1840e1f843a081d1073e0e744e08aef083629f42ee862e83a32bbc51783f3081e107464d820704e20c3c3f084330e82106c02f8225074a040427a865d156e28f412a830b0c5e21543ff81d0840f097472683930fc201ac2198de70e8223ec6338e7715de106c11280fd01fe06246758d5d040d0626290818884bb0fcc5178aef081e10743f084330e82106c02f8c69109a1c2c11283a5080a20dc06d865d09ea2adc60c886b191a1ea445a879f02a606ba103cd3318da25ec30186f7084e38e43008ae719a2001c18a8f0113a6318461685230916135c593872318ae173a0e8c8470b8d06861338139183a29220a6c595026904be1a28c28822b1f8440540bf897a2e1a03cc9a7132d01ae0e88669144a2bbc42f852115da289c03582cf0fa601e43a580bf022a2d445098baf089a118415041158cd22894577852115da01ac0e880790e9602fc5d78a2515de01ac0e8885f059e1f4c2c7812e817f21b45bb85b90d56112a03cc2cf10be068466b406b95da20ec3348a271bce2bbc37686011542074445f8a251e021d0468a8f2f00d61d2c42e87fd1cee01e41fe8e3916ea1d3c28a8d5d0a06334c0fa8ce70b7205ec4e98293182e318425d87230a4637c4593848b0e26284c5bb8dff0d561984703843313ea128c5d18e4d1072396458e8c2306f101ae03586691a2a3cbc62b86ed12f6180c69986f70e82379c57785210c02074445f8a251e02319c62988fb0836017c61489d318c21c0c05f85a30b5235744e88c2d0e46148c6f88b4719d201e41fe83d31c7239dc59387131bfe0d647038e4d1cb20de46118e15030e325c1b8884f0b0a10cc24e8a1b00de22dc079815317f501e651280bf16a22bbc0358aed1076289c0e88b87120a26644348c1b00f102fe577806b03a2289405f8aef08362bb4035861f0cd228942b4883b144e24141bb874510d223e433688690e82289c64a8a13098a0b344e7867d0b3e097205fc41b10be0f942a783b480f32bb441d8aa10b022524133811480d701ac3348aed0e960c0c28a84c480d72bbc5a483030cd234547978c570dda25ec3018d330dee1d04576883b144e379c29081d10c0222fc5128f0118ce314c47d8c2913a63184381807900862c3c60d8b211086269473b8a1305a211346ff80bf029a168c2d48d5d13a230b4391852316fa37c46748e0700d6017c3d5866f0ca6041412a8297044901ae2df8c2313761c4c0358dff1c0e308c4dd805f0a422adc2c28e4d06e239641a9837905960b0c242864d125224c44b385610cba3082035c4f5133e2a4c035854f1111053673b86ed12f6180c69986f713a6318438188fb0c0222fc6348ced1c72190c6ae89d11c9a16fc39188c4817f03f405f407995de017c5a483030e8219a45768a270a4207440a6874511560f4450985b900f219f43bd82bb15ee0cc20a6cc570dda25ec3018d330dee379c0e888bf18a630a44e98c610e0623ec6338aef16920c0c3348d151e5e1d04576883b144e14843008a251e02284c226814d080e10141e783c90cda10746768dff1aba2744291872307c2384c2b28370829b19a41818aed144e284c22681d115de2d243a08a25040e168c2d480790202040c25584f50b0a28f40e085210ac2123c0a687c71111158619c84fd0cc513d6255852100de051c45b407980f2033a1f0cc691c72122c5be8bc10e2637c46198df118d238e473b83e0840f07445128aef1a2a217c2a78c87040d112e41d8a271542333c4dc444989161c4a169c8bf182e357439141a188960682167c449162d07d6669820c83a319a457381d10e820b3a0e8c66915422b9c5148ac10fc21acc0fa8af916ea07444f784571982074c3ff8aed0c7e15843958c2b0cfe0b4c41984f50d0515865508ae714521f8435981f50ef90b3e3f086851406264433d85b9177d07463348a25121a16a42d1839315de2b9c5148ac115f21f843a08b7508ae33044f7828103a6106c02f82250206040425582cf0b46148417d83010f6a11342dc82f105ce05340d788b703a228f2167c8270ac20b3a486c669144a2bbc573874118d21584576482b880e0afa1c2c85f07090a3e34d81f5051d19a6577800710562b9a321c9750c862f8c334890d0e1531563808c88953b064454e49ff8cf22c922b0c7e11406158243dc6790ffa188a2fdc58b04fe10821c2c7c1162e0b9a198c147064d0b3e57387e114521acc0fa8ac110f61d0450186850c5e0cc433d87ff0bf616e41c282cf14310de671c8e4106f120ae4798a24897734cc3018c5484bb0efc12e412f825e2bc20d0c5210836200c58b8151097620ac0d089c113fd346e3c38474999f128c4fa4bed98ae11da5b7c8fb18ce11dc51c46cf96de2e4226fc9a303f10c9626f83248d6334cc367436f91822d34358407d86de01f23a7c4470e9e14ee4e6853a9377333c5b3451582c605945f640958046008400d809488cf308c56689bb03f51186219851508c21782093c44b024d114e22984669883275c4ea8c4099c71f746714c9d85d6) (ReplayFast.packedGroup 6 0xb7668f82d31a4e33945748ae719a605ec16e41cb8396136c61144f59a3e345c59d8c9717a2301462c44db9a2e325c62744a59a2e325c602448b997e32ac1a443bd95ce334430e8ca2877332fc4c283a5997e0d2444b85f518290dce16e83731a1a243c12e4373805a0b72172c39303690b766998d3b16be329465c42d38dda3362167caf11566242431542cd858e1e8a156c01915d50026557800884ff319c47d825c84ef28bc5bb8a1284ab19cc526420786f20ca20ebcc2d1879071e577811919ad070678081c6835b315c0d641b98a2a08320cccf010dc105fe00c8aea81b73be42e940a18596054c247407d8ba60da4281406f857e1312036c3b9077a2bea035c6d50675006655f806b15ce00644798aee80d700640038aee803301bc00c867903ad00660358ec70c0201bc00c8aef0d1e01d43a0807d15ce025471c8d5d18ce31b447d8c57025e274c6308c2d059a2afc07e841b152601cc4cf83d319a632cc169835f0916379c59387131c9a07ec1b08df107ee0f3413888bf0e8a0ab45588d3304fe017c780890515aa15945fb81c109fa01b46458e551c82320c6568ce7034e066203ec7e1020901b67638edb0852136a00ccabf003201bc4828ad500da09e40a8858f15de14841678b0b1006055c05089c1037101b6577852100de1d143a0890515aa0064138811910be106c185825504ee0ab455880db003a007c01d8c7b01fe0dcc03e8a931752214451e855f00da22da06dc60118ce31b40bf8cd3062a274c630840f1bce1c0c035801900de241456a874115de09546ae8c2d0a4637fc5be88fb117e081c3918df119d2381c5768c570b8e2d9c3898745055a2ac4290830b083609c42148edb1e023b1c2b78e4d1c72036a12ac5210616106c02f827113b203cc32e80ff0202040c27a8ab70b0a28f412a81c109fa1ebc2528cbc855b19f457b417f80de1f845778019120a2b54576817f0e820414290805f00de2414138841b13b20c2c079865d09ea040c19289ef0c5e2adc2c28bf7131a1ffc66a8968820b0a0431740db9c8207ec72a83610b9d0066577806f120a2b5400c8b0b10060114175401980de2b9c3f08aef00be14843a0890515aa106c11283a501fe041432e80db03120b243378ab715da1d0457387e1120a2664517886902fe325462a82ad136200644b382cb092620dc0a9814719390ab6156896905ca00640d782dd1529173e3988c8b169501f6175805500f9171e0e887231a661fc46118cad030e325c673884f191a1fec58e8c990b3f27cc41c84a1174515be02f8521179e15cc0c48b2d05d62adc2c284fd026a271c3d78b4f15251586226843312fd0b9645a82e48a2b255c60f4503868a0d3226fcc470f7e2b7226bce55030e302a097c31512ae04ba0e3c3771df2135c1a6401995ce071c35680190d35136e25d8b4a89af1b841a244d1885212ea242cecf09090b9617282ec867739ac19d44bd99de2f1a25dca370e6d121651b8ee888c3396c738444b9cb21c52220ce591ce110764bd86f68017002c37b440f92f61bd21f9c00b0de90f8637886f487933cb439f43ab9e5a1baa1bccf2d0dd10dde797873e86d33cbc37543459e5e1ba2198c0990c4d06860d08aec830b061454e432d92de1c820d1c16703450c963a08ce2861f1344575430b8b521072172c73d15cd0b865318368859b0cb457542a185ca0b8447e87b309e2166214bc00f09b50a4e6608aea827f079c09f425d83a217ba10dc437135d07e633e881083a308342e7406f80de2afa0d0ca2f106105fe51787e109bd0296669820c80df01bc052821b123904563f18a2b03f1029608a86ed1aba1d040378b75064a2f246f389d318c230b4291821b1e5e16b47808e4d00d610a42198edb0c0239dc763817f034205fc219806f04362bbc052885f0ae60e4460e855e834338e42458711150e1cc42b78ef91dce28dc5668e6f1cb22c9c01585750abd05fe037865b0e821ff41d58769189904560528aef10be07440528aef10be04542a286b7076904560378741156e1cd45778c6915da1c2c0d08aef156e01bc3a087fd0e6a0294035817f041a334c0378741022905fe3768839163a31a471c88f31e0239346f386011cee05fc6ff41d183a2153c1da41d198d22bb4037870b03a210cc18e421b988211020e8c74109de06863a58ab1088221ac33a85fd0bd621b440b417f9e5e180c699897b0dee274c63087030e1a122c26b8bc116fa07f427d40a580de2dd4573406f95da01bc13c84330b1e2bbc0228b25031101be6f38d3318ce31b44bd86030dee1d0447d86011cee01ac7638edb085207442d68b511e023574213817f15ce334c0fa89d318c230b429182070e4637c45778b4719d2068442f852100be106c2d485a30866154c2a186b7143601bc54980f304ee029445b848d179a0b14324899e83433cbc0d08713150e1cc42b78ef91dce28dc5668e6f1c9a39620d0c85f0a42017c6f38433164e38e42b983910a9e068460e80ad0f5e0f7466f8ab7169d081e62b85ce82ff07442d485a300d610cc3a087e108ae3304140820715de106c02f822502fe040408184f5021614bc51e84fd08f1081e6f38d3318ce31b44bd86030dee07446ae84271982339c6778ba513a6318461685230e821f842d68f010b52168c035842908663b6c47d86011cee3b1c6688c2715de)) (q (ReplayFast.packedGroup 6 0x158e4348621112107ae04a8a98811f0e4c2c784330f6207ac0478aee87e32bac400856284572bbc289858f143e13cc21c89bb15d6006457485ad05fe106c4db89251a0e05c45b2839b008a0fc443f89ff020e2f3443a88b710f608ac04e4a1f95d600645768ae713761f843178759143e2ba467a899907832b9c2d683c1145e215a50fcb0115dd280e60889f093eb303c6ff49f19bce1b424e8c95d0e7d0916672824515d126fe588888d0fa526ee57785130886163c575801915d22004140841b008a2aa443f474586d222cc3a2442184fa10820c2caa10c0634cc575801919ca2ba46ae8c67121e2d7c46186eb1816061466949b986d21d162e9874493631d0452a46cb9db610a436546c58db628ec36249af9916393472a49978c661762375cd331816342c68b8c970dd51f1e60487c6928f112463f8a87159a1cc45ca837700921d12494cd5d18ae12921c0ce4d0c020e0436a833b07911d161a283288d8b0a04592462195d624a4310440d951e1b1420646b38e4e379a233c8c308cd111e6048bc1128d0c4e3a2899910d22ac4435867d0625023e0478272849b2ba4223824c830b2c7435987e10309252e1d7894a92ff234434d497b98122c9c4a3ca8703f62b343decedb0852081a3adcc850f561fc43de470980862b4a122cae719a20912365c8b306d2174c3ad425d96be23ec12e453f99ca2ba436588a70e121f5a26bca2f0866251c50a44419c722c9c4618e3903f6110426b853e92030b24480485795ce17c438d8857109d255e29d8a4e9293309c408494789fe21fe0a48156909f21fc573459f95de061c64b8c99163a213c2cf490d85a6339457489c3121924ce6998de715da1c9c6058ca9195924a633d867d063d243e6338bfd19ca2ba423b890d8d56243c33348e991f61a7a43fc5f110fd23165fe8ce515d22b9c668861d184e199a460cacd116b180463f487b858a18e2367cd17192e201c36748739816201c5c8485588523bda41ccb5f17be204241bcc6717d5036e58f80da87e720c41f94833866e0fca418c1b914dd205e3a78a6e902327a4016c02d19222c1a403cd1716762f423ffc74305d507065668c3903811fc630081fa8f3f2b343cf445b8836116a3e3c1fb0f791e7e1c1879e8f7b2a1c56682068eb70d1419444eb89d62ba2225cc8508962a1c39886010eb51c9e6788d0a89a318043894207972a12ec10343c9890a13441bb87270651081e1e48049040d1c9e1a2842900910e5e2198396865b0ebc393832c869b39dc5668e4d0699066639c81990f7907061c181c08f7b12243738328869b2e5472a804914f21b9c459834d1dee12223dac6e709120d323d7c5b90d8d174e77b85d28f57393438747a9923a3402363ca650d8d070639c81c08f3f30e439c837706520d1421480488eb707ec1bb8acd0eb60ca23becd1f06e617aa3adcb9500920d12150c187192e0a822eec5dd15d506e637681b905a51d3e5fe8c6d1a11130677d84c083333bec0cc45d39df6174a1d5cef907550da677c836880933be40cc40478092011a3a5ced11dc51d1e6f98b4689133c0424443779e020dda1e4cf0107911b9e78086e6889732bc225470f8e1e112a388ccaf0e211cfe38787108e271c3c38941d183a22e9a39ecc17174d1b463688b668e6f1b44721471d9846390a342c26f0d0915be2c189f11a3506ae14081ab0add0dce38e83728e47101464046e18e3a1b820d0c1a115cd173e2e78af08e4321ec575451f94721a7a004c9bf00110c5e18b8aee864b0c94575430b8a3e0c2a38ec12f17dd1c560978ce713862fbc5748c5112ae0972319ca450c651c2e68f810f130a2ed237bc905170501f676d8ed11dc63bec439807c8d8f1b1c17446f59212272c5468a1e87eb0efc5f9411f823e0fd2378caf115221d1c16746eb980a32b22d9c7190e3a16ca097c12f05a51ba659682c90a6623a42b646e1981a22fc2f546c78d82130a02bc11900ad1ab657886ad0c611ade1658b1488b7016422d44f19a0a2bb2150ce131c2a1c7c15084f1172e2bf2356cb9d0c551296376820d13a607445d38c2d164e2f04252833c8d57074469d4683917e2b9a1e0c4330b1e0f045dd467f8ca61eac5294673925a251a337c86d1425118636384608cd32d9449246638f721ef2326c00719a517964c285e48c9333445738de715da2fac36989df118232622e6cd1f19a234cc3648ae717ca1732321c2ff124918fe49986988bdf17bc51e45cf8b5a10e459c44b789fa11cc23c8121096e0baa1b7c6ed1a3e0c8c668820d0b4e349c57385cf197e0dbc087825c8c3f0b2430f82ea8c4f0ba453286c113e5187e663856c839f246c55981ce8bfb03ac2f7c4fd1725039616480e505d508e611c8ac88bd7347c668820d1a4e2b9c12e836516be261468f8cb916be179644b836e842f090c10b45dd8eae17922e8c69d14fe094410b45cf9a3e314424545c791922d7a039c85300e603da08dc11b06a501ce03b8073041d15be03186a689eb04e459543b980c60a420e5cae91a3e1bb419182d30b4e34cc6938d3b15ce3394669817b077237fc5be82dd1be2381c0e589ba8767303c27a8bc0842715fc02783b3042515966ff8b7c8a2b1d6c40345039a3e1b4c68b8b3b0d3a2f44281402f978200bc68b8b3b17a22d7a1decce5077a2ba2281c10f04bd136e5108a3f1929) (ReplayFast.packedGroup 6 0x25c3ab8401156615fc15c89c9015e0ab405a88791a3e39dc4ef8021003a34cc60a8b910e8e041473b8923104e379c2c38cf11d8e27c43d58a870f7a2b3472687f0820b116431586ad1146275c7638b61026e15bc5768de70a66083c678825913e21eac5298a8704061ef45bb8acd0c8e1184259872681c302d4055809707fa00a4574875715662c0447b89230b56042435680bb0afe113419e836b015e0ae409b8101020611e4332825711a502ae070844d016a00a457487fb0eae2acc50482930afa2b9c25080ab089a272c4de802915d22bb4201853313ae058443681d318ee291455f84a115da02d40148ae90ff61d5c5598c690ae62c2c2a1856d116e1e1c0a982cd0c6d02ae18f82f1040a0e8c63480ad0aa6150c09380ab116d038657680b500522ba43fd875701c204140b18161036e0e4c1fe82ff0b5a106c1f741b784ee254c317866f15ce31a413785330a9a07c2082c0b501c20e4c0148ae9004200742b9829308662b9c2068b2d099a209a070c757156616ea06ec23d0925030e5b9831e817709bc52b40b580522ba43fd8757156602ec04780b481771d5c0148ae9017627544eb8a2d097d02ee3ab802915d21fec200809715661d5c2bf89c9057202bc1568b54816f0cd41c787ec815f02cc057820e816b1dec5b9862f063e1ddc31a40298a421d5c1148019005215fc02f80e1016a09bc3428983028e06bc06e81b7055a02da05ac05f0452006401480bb01c21d5c2bf809706d602d40d7828101860412156c5570a9222da0dbc67b0cfa0c7c3ab8ab30b75041663e8aec816b02bc05a40e1826e1d5c00c87fb0802025c55984bf0ef62f745b9831f0faa083c1ab82590f461b043808c471421030e4ea89d7145a188a05dc0190052025c114875715662b9c1338133016a02ec3fd877b16e60c7c57687d50c2e0ae4584870109c21e8a05dcab30eae08a400c8029012e2b9c1338133016a017c19382810c4619ec33e8aed063e1f5463c8655057222b448d88a2816b0064059857f041d00a602f8757012e030c2bc85ad028e110c2fd81b704de09b41318a570052152405b81048053110c0a385790a36111451880bb01c212b425384ab016a14dc2048961005230720dbc2b9083a22da061c09704521d5c55982ad05be160c48d862a816f02dc0618536820b04140db42df80be1d5c4f382df0ff6188a16fc6850d0d0ab6114891b15661d5c114867b0cfa0c7c318422995661d5c114841b05fe12a42d6857f11ee248c08486ad089a007401084cb16c108a62bf8757156608a44e58109104e0c0c5d78aec84530ab404b83fd0eae2acc09b8aed09b621343b1853505be136c41383fd109a0ab46f38137003a008421f8ec718ce31b468f8323081e21e447d8e77089a315c76d8a1b025e14840a384a10452150c2d384931a661c0c72683391bfe212c709870d197e2df43ad88c31aba2d7a29accc3186216ea26dc7571566042422683a9009d0b7e3fe8757080215fc3ab87fd0032025c16f89c9046e04dc10782591105107629a854913910dae05b841c85bf2acc32d8019012e051c3fe87570802128445b844d0faa202c09b820f06ae09643d041b19392128409b808d0a6e203c16f408b81160dac0d8448b862a2ba4672861d12910f6e1ed868309151006137840089af008c012801f0afe235a25fcaeb0ff6188a25ac3230b4e2f0c35c8c1e886b225c25f441d8186083a1edcd1f197e17942454313841a212c3338d1f062605ea1ddc41d081e180c68f83228737001c6724387812603f4068433d87fa0342192c8fb170a319c3be833d06270064672425d99a60972186c57509690b8e05d85ca85bf02cc45b417f82fe0a4c57441219716048413a401980322baa130c439049d09362ba85ce84572e543a2408f811e2bac00c8ae9086a2b9c3fd874115da08ac76d8aef011e2bac00c8ae9191a10d466989c515ce1fec3a086031a662bb46728d5d05fe144c2d684431a0e07d4653839b18ce315c5378bc9131223ec58081d1121a38e41898c2d16be18041af8dff181e112421484f30b3e14fc2738b9116ca1acc55188b51bce1b4c36b8c8b07061cc410f8ec7172a1b2c19d8e4d0da908ae26d886916e618cc1c3862f194e1dec1cd8325098a2624219822b012a2d642b986e900863092115c7e30ff617645b6882f0c4e1d943b3899c83e32d640f8421f95da2bac00c824c83e3100c2b981ea811f023c48e411f843e040c08083db138e2ea408f408f84562bac2c7801915d22bb42b18ae715de2c2c3a6895b1522023c21989051332045468384db08360114138830d15d600645748d07008a106c3a6895b152224145768999022a21a426d867b0cfa263418f840b18f228042fb82df05f20b8c4b7815704c227fc083882f110e0a0413e88510d461a045d181f109610c365f9839b134e0efc14083bb061a2c945b68d1310fe0b243c3840b0a1a147437788dd05de31c463a408f8ef22bbc585858f0ae62bac00c8ae91a0e023c02283e310ea0e4c575801915d208ac6838045083615cc576843310d2158c26b83dd0c421ec243ac1eb15cd102e575874d063e256c2058a008f630d3c592477995d62bb4115801915d221a43bc853b139e28b4504462195d60064574822b1a0e01142b98aed10d219ec33e84c51616163c4df81eb00b22b9c25780fd09ad))))) (q (q (q (ReplayFast.packedGroup 6 0xc145774111833a030c5788173027e0e7432c811115d21fec0908905076a30741798aef025a2bb402b8bf2827f030c578843901862bc40ce865d19be04840a285830b5a0dec59c85c30aba04fc0618af103ce000431c8aee827f044457487fb03da044457487fb0d82188c0888ae90ff608743d1816702c6030c578862f028a048454d8451011e24144c48991027d07b6516862282e705140908a9b08a2160c0618af1011e16b4482819d0cba0444574817316ca337c409844f00022ce42e1855d0ff62bfc3bd862f1312264433d8a2d0d821e8c10e813f8b720a5443886c713d61a943f68c1b0fe6309429483330b2e0ad2090c1450b06030c578808f0b5a0444574830d087209d43c3812116ca204c59c85c30aba000457689990ff62bfc3178991145a0b5c36087a305aa0a545528aa70aee1fb437282688243030c578808f087204840f685ad09e604e45c581450b06099c27382a7079a0e7409f835d0c0905160618af1011e099c2d6890503da05145c584f3087209d43c3838f028a030c578808f087209d43c38575051216b40888ae902720c341338905033a05cc5b2881314a22ce4000832b15da1d643c28a230ef61fec0ff820f0c4e2da43e1438f89ce0a9c1ce835d1136288c576435d811e0c340f3863915dd0a9e23f831c828b2bb40618af1120a06744cc8aef1602051443489591326015a145c247012612b209fc03b01fe2582061c11115d2241409f8ab308b21d5c3bd80c284ef2f14164413f833a07b40888ae90b5a09dc1e6839d073e155409f87570cb21dec3c98b8b186e0a2c4584277920a044457487570ff602dc31142698dc6191a0cec19d15e21d5c0888ae90ff609a44c6862284d30674578891b034a2acc4b1829f02222ba43ab89d7145a12fa0cec35d02e205cc0888ae9011e16b41868813000209a45998a2d0ab60672134c35d011e0c34409800108722d940888ae90ff616b4127824d063a1d6455b8623192632220cec6c104d104b64c58987131a1144182841b04ce16b40f6862515da13c451380430dc62ffc58184d90a26249427684f704ee04b4208819d0b3509de1da8aa3054e0c741fb838f0b1609da1aec5ad03da13cc21c84e70a262bba134c757156632220f6c2ff15dd067e2eb846c827f13dc13441118032099c0b7811115e207b409c84f30aea10e40cf828916520d741da813f0ffd0d760888af10872006418685ad0fa233da153c82306f61fa20f6c90502222bc42d680570a9e110c5418b2906160ed418e858503da2bb44d98999132507b60f6899915d907b64c98aef08460bfc02f85d5154613b4391411182221d5c559801904ce1bd409c84f30bae33fc577841b00be01cc236411182221d5c3fe88831566175c15381ed11e62bba153c01904ce13cc09c8cff086219e414487c306ba14da0a2cbad15d904461538aef0a360114088805f04f21a3c0a242a78cf22934576429980360084011863a851703fc07e85110af611b2144c4f302722f4c4494057932226244a681d300860a24575867b0b7218b45598ab70b5a2bb4577841b088617dc18e837d073a0e7c0f380570c720bf45748ae705961f643d74289932226244a681d30c5a2bac33d85b915da289c4558043107620a44c68aef05fe2c0447585f701c61af4144831909b20b2c137826715e62f54574428995de0bdc35e80c70d6e0c62071c3af16860bb205bcaeb0cf619f418f86790b5a110c047857502d206d41f78ab30eae2a04544828b15ce099c449813909e6142c090889509360e6445883d1078e0fdc48a80b70a9228f427a853701c600f407940b795d62ba43fd862f011e2b9c18685ad1132079c1e2800101d228b45198bd70a2e1e8c1448299016d0a2e57585ad036a1d5c33d867d063e2acc5408a89150a26444c4898d05162bac0038aee85172ba45778bdd0c661fec17f85f708361f7c43b8aed145e1d444cb898109922c541a8828b00c6236415344db889a2b7a1f7ca8d15660fba266cc6711f604ba259c65b075e2af2256c60d095a083a041c08310a61834256c5830eb218aa253cc3505cd124e4b5896905962adc16484330a0911164b28636887f14842de440d945e2bb2036c2b100da0eda204c2910731097668f825c8807010c59043ef8eae23ba1edcd1f07b50e3e04c8ace87171ebc0b1823086af2a3435484c30e5610cc2518ba284632ddc1a64181830208c21a6c83d0c110a1e57486af0e2e1cac14384ea866b3b1c76d84290699097660586cf0d65092e68f82dd04960972193c75710dd0b7e21c82ff10422baa166c80115d508be11786f70ca615c213bc1010ad628f42b3423d9a3e339466889c515d22b9c30e8c1f10960cdc2d383bd069108a64348b20840b2adc559837c83e31e1c41d85750e8604c416c4159872a055a0a0c0e30282056457d41bf884a0bac0ef81370a6e2acc3fd82590f42196431341b78eba077a0d2caf115661162082c10515e1049e2e388c2820b2acc0df40e195e21d5c55989110d5902d60148aea81572bac014cd5d016a00a457487fb19ca1d5c4ef83fd0156347c04b833701c212fc200857f18ae25944e482d30b4e20546168105015600a457487570ff6025c2008ab30afe0ae44e480af055a12fc39489090c61041623b841b10220d7c08285a1012206944448059071504160148ae90ff6) (q (ReplayFast.packedGroup 6 0x101c5748a8d1396184c31e806717f21dc4520828719f9011e0608ae900122bac4b88a410b661ad43458046818303045368a670bce1a34344896881832dc45658787013211ec10a824310a100ce038826f15de16b417f856915d6110c4108ae9018611a42ac8aed1712101c096841b19c200ca038caef0b5a0bfc2b48aeb0886208457480c308d215645768b89080e04b42898ae7145e106c6708909031a03045758aef01860bfc22185ad10422ba4166880b00e21892060c0c1117622e2060cb89080a104c20d858f0842011413b847908f604c462e8059095e3324060412d95ce2bac3f088630781030e57582ff088616b406184f30cd211a2038caeb0cea10943e58a710b5a2bbc57382ff03ca15d4221858f1132208457480650826248c289807105ea091c18d812d107e234434d8aec825b2bac33a842510362bb2038c16915ce0bfc576887f10360b2c41f8507127e108c20c8651167a25fa032caeb00220fc4096876100e22bb202bca750bcd011e57587fb18c900ce50381b6802300cc575875715e2011c0088aee808f00cc57580471a3e19e40888cd118ae09fc03289c50646319c18a8d011a6632cc47d851f069235742f5881506be1d643ab84871c722bc42d68e4d0c02302421c85750abe2adc127839f07ae0f341ef867d14ca26344c78c4300021f2c3e6899113122b9c5748ce5177a27d40fd8aef0d6639544d7838300ae0674088898d131e00cc0328d3315d61f2c02387570cf2319c6ae8759090e19f4532800115e216b421c824f18860f341eb839f0aea157c55b8ae919ca1f347268e39177a315c47d85eb0d6639543008d1f19a209fc4e28323062a3404659851f069227d40fd89af102a0d7c604838300ae0f7c4c48383188627f45738ae90c3a339455b8e4d15e234cc66881e1045e28a446888bb0b6e1a9c0ee80e283c32bc42ba843903c2133c66641e188523b1c25d8dff18ae3b6c115806b0a06379a0cec19d00b200c45768043105e28bc323419d876a04c45ed89fd0a6e02cc5768aef15ce28bc0ce80430be22584071839911b2144c1dc419d9142118c0f980e280af2bbc573861d1c9a23ec5788d1f18ae1d6466881530f1a1afc3bf896912c63b6c6a483af059610a4289873117d6000c17e848f00d6012c24f822b00ae3b1a032c0650cf22baa033c9710b910196032875d15dd01960198aeb008e0194033804515dd019e2ba8a5f073210e43ac859105d602c404f8aef0b5a106c54f858f0bbd01960198aeb0eae2bc202bcae705d60e6417a870912c1011e0478cda8067379c0078ab7131e26440888cd1138a39340238d3315660eec57885ad011e110c6ae87211a3e067418e842718ce32cc1918e39079a0e7462b88fb0bd6147c300827f03a20d242918b27181207ec02b8af101fe25840198c1d06f9015e02b88fb15662bc46ae8111011e17ac2d68443033a347c76d8aed19a22b9c76382050aea10a41b08731145e01946a38985180e07bc164888b08e9019630088fb1c722bc46ae8de717221c9c4d78e55045601ac577801115d2339430e825e808f003c0f681e115d619e4218800f156e04442d6808f03ca27b42ba83cd07ae1fbc02383990eba2bba023c39f073a15d44b084af004e0ed421d80470162019c2c8875d00c907b65598af083c32bac33c804515dd02c60f080b0837f15d4476419d8af20e4c47641738dae24d20a2c8c304b904a62ba8d1f1aba379c36980bb1a2e2cec403864910c234ca05bc0ff13f501ae71c860100d500462d682de801f003c0888cd115d6315c33c8c6711f6271418a89d303a2263c33d867d027e3574616808f1a3e20542f5835f15ce26345778dff160230f471c89f5000e2ba46728bbd0d66304445a84d1002216e45058ec71db6247421483610e6239343fd86011caa227c43b8c8b163a08ac19d86d50da6379a008c17302222b9c5778aeb131e19ec33e813f000e2ba40078145016e04445738aef15d6263c33d867d027e2c040038ae90836003c0a28991131226342c1801105960a6c41f851316c62c541a880630ff6236443b80e311a21e941d68b02816f06740008aef083616b4047898f132226240888ae705960a6c4bc84430a262c541a88059183a16341e683b5009604a405b419d8dfe2bb20b9c11115ce2bbc575898f0cf619f409f800715d2003c2d68991131228b4350817302222b9c5778aeb131e19ec33e813f000e2ba451686a105e6106c0a28991131a0ed402c8aed11c61d4427f8a4506a226044b9896f075e2cfc0d0417395da28bc5ff824f049a1b041b18c890cc21f2432986df11bd04a61b68732816f0e6405d80d08097144c2218b37025216542988536802318fc4b6400f931e2bac33d867d027e0514047811115ce0c7c5408583033a05cc006800f016e0f341eb8559157200440258aef000e144c02c8ae915da06fc13781ed04ce2b9c575800715dd07b65ee8ae8837f0bf4148838705961bfc0df40b7931e02da0cec98f073a02da0b9c98f15d619ec33e813f08860c7c5408583028a023c4c88c1d02e60f5c2a383b505e628b457781310a2614dc4fe8919059621144ed893f02a6176c0a7849f196d05ce4c780b6828b263c575867b0cfa04fc18483df060e0f8c26e80b70b1904fe5638af082230444575412d8ebe179a090c59104ce2aac31d41118222) (ReplayFast.packedGroup 6 0x24245768775027231cc2ba8b5d12ee1e1c44282d88113185c27f8a410c0e25443c38433029216f443f83990d8a2c9408384af15ce09f42da82771586125c1a18ce080b701cc007803907fa2a4471c8aed134a2bac00c8ae91db633943a68dff15de379c6ae8e771a662acc25f817f0ff6180c0fa81b3001620b40988c5715ce334c5378d010e52109c7638c2d18ce10a42918b7d11f612943558b5f118613444998a87116a21ac3988acd030e229c5ca8cad00921b4c37386d706522a5c244403980e62bbc02d841b0aa20c0c01c80890bee27540398aeb0e9a006457487fb0c5e09bc20d855102fe2b9c13884bf156610cc181806109fe2d1428e83470bee275c04e849109561f9459180f6811300e4575817f00b60064574874d0ff618bc2be8ae715de10cc030809f04de01cc575801915d22bb43a6841b0aa2161c219830105f601840da895b0942127c1cc80d10fca026416481eb0112249c17380f712122a440318343133a12345208614813f12540a9876913e5027600c81d5040624aa01ccaeb00322ba43a6809d00e62bac577805b083615442c3843300c205243f08ae704e200e428e850d068e0e54257853302160e6408f88b680732bbc0a4804505f6106c2de803910fe0e641a1809f01ed02763fd862e80b72bbc030805b013a2bb4165881a813b003c575801915d22bb42198001176e1ca430b84ff0e9a202c400848d0072054c1ec405b95d6003c00c8ae9176e1ca43a6880b100226ac02d8073001e2bac3a6801915d226ac1798bb70ce216bc3518aed0e52185c51f84ff100215f451d8ae710162bbc1818bd907ce04b42c7809d00322ba40078aed15d62edc3948617147e291427f874d100215f4338880b0b5e256c46e82c5055606fa04ec09d10fe000c01d858110d624244d0840a80b7284c29981e30b1e003c575801915d22bb4219874d13560bcc51d8bb70e52185c51f8a4509fe202c13788010afa19c42d7895b15de053c1378ae715d61f944af805b007608240c9414f90fe14243fa81dd076a0bec162888d037d018603985430a8e213201ccaef15d612340a781dd10fe1f9401c8061062d078e00c8ae9156617a436083fa83bb2bac13785090fea1f4c04ec26f15d614243fa83b5013a0b9a0dfc48d02a624242ec840b0cc226843b941b580e614f429c884c8297052c1c241b395d62acc3ab842c834739343008c0082eb2b9c01d841e814713fc30b8aec80e72bac051867b001e19f418f84330aea01cc2508aed115a31e2039c0a313222bac33d800f0cfa0c7c2198575142601cc24f88ad15d901ce57580a30cf6003c33e831f00e62ba44c8898d0bba2bb41cc8a1109fe2bbc5098433011e15d44488cc3115a2b9c4588139079a0f4c1e881b5037e1fec0ba805300b20bac049874300ba083c00087c30c4d05d6577841b06a206cc07b407381462644575867b001e19f418f87570bba023c2ba81a3073207741408b1308022bb44488ae700e60f1c0ba896083bb17740d1839903ba017c57741dd81e6106c5774175870e1912039cae7027201cc175803b02ea1eda0d1c49f01462bac33d800f0cfa0c7c219857515da22b463c40a395de068c05181dd08362bac3ab84bf15d22c6a0d1c1dd0bba003c576841b10d210cc575808f05de01643ab8685097e2ba4290885f15ce188c4f3842b14c2116c03a80ff03460a440c4841d05d5078600784330aea297c2c78045095e03f40ab82c909fe22b450a40a3811e30740ee85dd083624242198aeb0aea0fbc3ab8685097e2ba402f852113ce10ac03a80ff0522028c17541dd8bba2bb420d886908662bac484808f0aea0f4418082fb183a0fbc3ab8685097e2ba402f8521014602ac5738a2f085603fc15d8b03108607c41a0808d111102ae186854f05cd028e576886913320bdc25080ab009e272445687871116028a0dbc5211c262cec34e83390592051c247419d9a3e31b4191874f0b4e30b45be8c8503f62b345ca80490f6a3bdc4598a791caa302c38e8e390da623342e6418d8662083a098ca8d139610b2007caef001e2bac00388f315cd032e32e80b68187006450e830d19ed00c660e8320801f2bac577800f01862b9a007cae900e22acc3ab800f1db6032c7638e771c9a16b4574803100e22bbc63486011c721fec3ab8c5705a634cc0bf8d1f109637fc6ae8ce5106234046168de716fa00bc0fd8acd172a10a41f9836715b6302454387310c3a144c21c88fb08d2030c2a38cd1077a05ec05888c304ba395453c88b30ba63bdc260832908e21b6436a81311a320c9c41b413199a223ec6f38c571aba06345c88389130a21e434681310965063609486d318ce061c34684b28263000c0ab412d8a2a2bd2065caeb13961d5c5468ab3085903061cf81e28163232c6728d5d02f62042038caeb0eae01963fd862280670c141da403195d62bbc17f85130b1e110c2d6841b10422ba4018808f03ca15d44f687ef00ca011403383b500b2011a018caef0b5a11a40198559018613a417f8b89080a101c576841315d6110c2b4882115d2163c210812d099e086c5978c5d00b2032c0184067829e02c412380e4808f1024257403395de0bfc2d6856915d6030c5738aed021a110c5178b89080a101c234855908363384209882115d224242c78421025a01c413787df0066011c57387df021a))) (q (q (ReplayFast.packedGroup 6 0x3b1c5438731011219746448285152a1c0450a830317b2154453d83fd080a0fdc71c844100a2097419a8543116d02265778073083610cc02a8a93016e276407e81a9034e062416482ad17b6150c2a3808718d501563008e4d00a9016e5758757156604c202acde71bfe0024573807319a200e468f8aeb001e2ba430e80b1118600dc699823d16fa2bbc6ae8ce501120e2450189c50776109c291870f03f639dc566838311f6319c62b8edb0eae02ec09487371caa29e461c805b0db21b5471c83fd012e010402a4089801e2bb45758ae9006e00245738757097e28bc272812c80af0a043fe841b00be317a004c03915de03ec072803b000610cc01c826715d600dc3ab8ab315de2bb43fd8c251212047c57587fb001e042c3ab8aed00ae022427788830012185c5448a8509660a5451f88a4823f106c07f8b69016e258404c865d134a2d0446387a1050a105c331895505662e3c2e08a6917b2138a07dcae910be046405540e5886600e409c800f061a15d41338aeb006e1d5c57680e501f62ba425f811f15d600dc3ab80fb15d212fc07280010259047e08f84330aea2bb40078aeb05e61d0c57a82c9115a139208fc2e7006a043416488ad09ca04b2086c853122503ee072843300720c34577885f0a9e148405583b511120b141e58aeb006e1ff401c81390aea099c3ab814d05d601fc2a483ff0919039601c8aef013e379c0398d5d006e34cc6338c6d0776109c01c8d1f0646003c47d842904ce2bac3ab8ab31bfe39dc5748ce517fa34044258edb18ae30b423b83730a462df4461805507fa38e4098802f1d8e1344543873100ce22d45668b9500921b9c19484891dee0274459409f90be0464055409d9c9a39543008a7880cf347c1b988c31a661bac12e8cd280ab01cc5768aef083610cc01c85750aa20e1c03082fb06020b2460e81b1115a056201bc03915de079401b8045083601542ba806704ce04e45c7821904e2048410b8249086616f4164851d0c1611d4170842e80cf00e402a800f1d8e379c0398d5d006e319c6368d1f0646103c2138aef083637fc73b8ae719a20c542d38c2d0a462df404e8ae919ca122c30e88c31db60e242148a0311aa1c4c5438731013e2bb42c78433145e00e42ba81e50fde00dc0608aef008a22241ca8066813f15441fe8e390d6622d45668b9500921b9c19484891dee22cc53c8e4d1ca9027657680390aea07943f7803715de106c02f8521008e0c0c0f0405593962a340d94037806e2bac3fe810a806f2bbc04e8ae90b1e00e40f2826f006e14e42a6809f00e600dc2d485a304de379c6ae80391a3e02746738833084e0cdc5748dff15de39dc007801b003a278c59d805516620394577809d15d200dc2a6853904de00e407d8aed144e272c41d8a8d000600dc2a6826f013a2ba457785211212178440c83af0c0e2dac02040fb95ce04e42ff814a81cb3b1c21480e515de14840f2885f0a9e0c345c780ab11120b8462d40e595ce33444658edb0b4e1804726817b185a20445be88c313a2321454381fb0e622b345ca80490dce0ca42448ef7116629e472a8c0b1c720ff404b8040813f054429081df0fde008c072403784de379c6ae80391a3e02746738833084e0cdc574815115de14844848dff15da003c575809f15ce334451784e5037205ec2d38c2d0a462df407d89e3167620444618c8509a204344e58a8d0cde1094572835715ea2eac3e2881f15c600dc04c80d4821b003c0398e771d8e10a41728a871c723934605860103f626bc72a84bb14f2121402487b51dee3b6c45940fb813a027c5738ae902a22bbc290858f0072079457584330aea1fbc68180e4813f2bbc574885f0a9e156a04ec03903ca2bbc576800f15d6200402b861709fe10cc2de8575021609bc0ef809d171e106c113822101f5027603980390aea0794575800f1002042c1378aed00ae185c27f843315de16f40ef811f013e393471c801b1676278c04e8ec70b1e052421486011db6242468f8dff1bce357473b8ae719a228bc08687df138a232c272866f14820c8c40a85a7084a2cc461685e718122df45438bc10e6207ec19a8c0b118602c41ea82cb0cb61a344b5411f87fa025c020410b95d61d5c317409f9c7201cc04e8ec7007215d4576800f00ae185c27f843315de16f42c781490852180476d81e51a3e37fc6f38d5d1cee09bc0ef801b13c62cec0448a6d14ce2a2454286ed0646103c2138b31013e2bac2f38671001e16bc2d485a3007215d4576843300ae185c51f8a4509fe24242c781e515de28bc3ef8b3f09ca290417c89ad1302125c246849b02a62cf4438409f95ce334c186820d0296169c6728c2d02f62df44088bc1118611246058a87116a1cc45668b9500921b9c19484891dee22cc53c8e4d1ca9027601c857515da003c57580570c2e13fc2198aef0b7a24240f28a8d144e14ec41d866f120e1094572826f13560d5c0ef86bb15ce000c01d813918de252a02bcaeb0e52015a044caeb0eae12fc39481b280b71d2c42a819880730064007805b15d600e41fe8ae9176e1ca43a6895b15da269408a89090c2e202c5208c7280b7003c576807315d60064574805b0b1e00e44d283fd022a2a4448483f7080a1d344ad8aef008a106c0448aeb00322ba43fd8aed00720ff4577805b008a269457586db15ce1d3431789cb089a) (ReplayFast.packedGroup 6 0x5ac05a808d05ce046205acae704ce26d2028cae704ce025c1fe88f115ce2bac0f1821b027215fc2dd805115ce00641338853067101462268051016a2bba19cc3fd15ce099c36e43359186002203dc019012601ec256807715250cce5cf8ca0866314cc456817505910cae0d182088653006467283f2864f27347638edb03e310a40f843218bb20a9a18ecc850fe10c26300871081b73b1c06d42f980320a4c57442db99a22b9c106817b05f1050654381408573347c5e885910d61075e13085a703ae111a15bcc9911aa0ada12ac9650cbd088e4008a290eb22fd42d7867115161ebc4338aec844330d41868880839f1fec31341779392152c2a080af857202bc45b411d86c204720abc01910be3074466414b803226c4574414195c20122096c10b011204b209fcb2510fd04b65168078824705b453b411d8446012208dc1a700f103ee26382c311fd03ce091811a81c307940bb40c5893e047203cc0e107f2086c072862b0b0601e457381390b76113406284730f0e052c576815701f6120c184812d14420efc3fb8622818b031410d83f90b76022408580e507461a14315858300f22bb412a8ae702722bbc20d844d027e15bc24f83990282014c07982810c450506164845501260d3c107807701e904fe299821b07f203943158aed0296055c07d8483061204b64cc866d05a20efc3fb8622818b0fe410d80e507461a14070862b0b0601e4576899915ce04e40a5831d0b76113457782f7003a008401284a1125e12dc2b788ad0a0207dc60d83af129e0264057836b057a083c06a861b116e271c0a080710a4d01e60a583f90436039431580fb0b0616ec22680e109060c240628137094224bc2b78aed0a662b644cc815700f219b416d82d1167e2ec41df40c5818a266457640c582962bbc20d83f90436039431580fb09060c24096821b07f216ec04480e50c56073c062893909bd04b64c9822115d2148402f812d064203cc4a082bb0f7e1034421813f0bda2bb2110c9a70c661f6c1df88591765052e10d83f90b760224072862b1316088426f86591272052a190c12d063f2bbc02f852101e60e6415d829106061cca18ec21b07f216ec04480e50c562bbc05a893d127625144a1807115d214840e784df0836017c18e812d01e60aec206866c863b01c4574821b15de03841fc80b50b76113457384d706390c26038830915d10c761fc80570c450c265778111000e2b9a183c8c10f790c162bf804101a2214c02842178e9610a410b42f9909620e216fc5ad05bd030e2d680c2822b268c08a422b903a2bb20fac22b03ea0eaa172c99919e50b8613780d081072adc2c787a080131d6c004844a80f701ec04142d98b3e2bb2051c513014502ae00c80aa85af1f5c57642d589622bb20c0c1630301088610d8220859b1bdc2408af0858f0e5c61f42b58dc20922156cb0515d902d605a8af08557215c57642a79a262bb214dc21b08b10a1e1638aec84ff2b5c5764277847a0482134cb3701ba14c42a282e284c3169c40a8618849f1c9c0d1423d843608f206ec0dd092d093662281a28493339457489c30ef907c65ca80498e6207c4024822b84560ca2123c1e70769090e1d08bca847b053c22c423999ce2ba400c8c4a845f339c57480191a3e0cda115c37900120d12039c00900e504c60988af0805300a45784227801208aa038c07115e1088611c8af084372acc57842198012251a10bc009137108560048380838300240e0420980121e7a0ffc0090f5101f6004807c83eb00241b441f180120dda0f7c0090791073e0e78af083db242457841eb801230620f1cac515e10786004837c83bb2a3457841d58012093a0dfc43d15e106ee00484fa836b242457841b3801216320d8c00908b906a6004873a834f002448e419d801227da0cccba115e105660048b5682af1cbc578414f8e522bc20a5cabd15e104b64f38af08253245c57841218f9e2bc208fc0090639045e004855e8217275457840fb95122bc2072c91115e1032e4e58af0816300241ee408993ae2bc2039c26115e1018618589c712c1016e00c8d1e80ab0a942ce40518afe26a201ccae70a0a15b40748117138222f201bcae704ce128402781bb0a0a03a405589c11139003e0a38a9501960baa004ce4d0c0201446738aef00122b9c02a852100e62bac01b8757001e2bb45178ab30866016c250849f093a126c02b84010c463b6c20d805f06160e6401c805515de017c20d800915ce1484576800f145e2bac55987290cb61a345098809017900e63918039152615441c380d10cba0c0c47381570132025c14288af14e6000c1d7899c80b70154577805f08360144673800915ce1484576800f145e2bac02d87cf0e521a3450988091212233a02dcedb15de106c219805515d61d5c5598039143622dc28282c300ae0e646478a94807310a457780730836016c7638e771bce357401b8d33001233444e283bb084e00e468f8323001e2b9c0dc8d01185a148c6ff8b7d1096319c613883913a22a1c39888c300aa0c2c02f88fb0a92150c2c280610e46297462b819c80a300e42ba80551bce01cc6ae80371a66002466889c50776109c68f832315da003c5738a2f15d613943ab8ab31bfe2bbc73b84bf0ff602ec30e8433025a3b6c62b8cb3119609fc21483250e7a106c18583db06be30f446189d100b6)) (q (ReplayFast.packedGroup 6 0x27141918aeb05a609840378e4d0c022b9c09c82670852069c18681ff185a01d45a98e39181215d410880990b16161403f82710ba224146ff899910ba2d040618bb913c21fa2061cec719ca334c6338c2711f62ba43008e4d15ce34cc68f8d5d18ae092c4748de7181e02bc03386d303f639541b08214815f33945748389086a2e4203acd5d011e347c66989c506462ba4169826116e633943008e4d1bfe2bbc573875903ce00ac2a086c30ef630f41398c57196623ec63389d11c722bb46f381cb00ce13140fd8e551db63b1c08e406f95da023c0188ae7061a2bbc2198575022e079c444802b1bfe347c66989c50646069c6ae8aeb08523934300885d18ce106c18a81ff1806098461e89d100de2c6c077406f91f6045c3ac8dff15de023c573826719a635745748ce516e61dec6138c57098a3b6c7638de7039607ec1b08049172a322c72a80671c72025c057816c80cb01945754031811e069c6998c570dda0eec68f832315d615d46ae843308522bb46f38869133228bc2138c951db613fc726860110ba319c47d812f03fe212c616852315de37fc5be80311bce35740478d1f034e315c376832315da2bac42e88fb18ce04bc0ff8c2d085234cc5778dff16fa106c1dd84270a46212c30089051c9a28bc64a84ff10d222444cc85750866010c2f885ed018627bc03a898d0cf61d64532806f022e310c14f8ec7156e232426480bd16be0ebc4bb865d1186274417b80cf0aea025c0ac83fd07260f8c4b083b7198a0e62067ce39164e033c0fd8e5506c2322c19340759bce35740478d1f034e315c376832315da2bac42e88fb18ce04bc0ff8c2d1a662bbc6ff8b7d08360eec2138523109618044828e4d133221a43178a5713de0a045748ce7131a19ec03a89d916de0894037865d160e03fc76384931186274460383af12ea2e4417b85bf0da21b4c18f81fb0e6e24dc1b08e551c720852018cb210c22191c7638787105e013c46e80f51072230c0918e39012e0e4c1fe83b70062106c575805f057603cc068805704de09ac09a862e80632ba45b980310eb21d4c0ac8a2d07c609ac1c380410b3500c604b841b0ef602ec174833d05e60aec02c80d9006104d63a98a2c824700bc60481fb06c201245ca8c8b04ba395207acc5708ee32cc6728cd101df217c05540cf84ba302c23b8d1718923392061caed0bda379c5be8c570dda0eec6ae84270a462bac42e88fb18ce18044828edb145e21a4047826f0fbe1f9c3718b7f19a217ac71c8cb311862744593825d03f63954645838300922e5476384c5115623e433d82d107e901be0378aec816b31ec668407b8a462c6446186d10e7e0502030c1fb0655015651e811e807300dc5738019061a14842a782670072217c4448b5101560b1447083cb08d611940ba801902720ec40a685411975014643484028073006401b8ae70bc62bb4186854f10be222405583b511c211ac20f80430452153c0ed4037806e006402884330c023b6c0d38d3315ce09c40618de71a3e334c4e28323081e357421384291d8e22fc10683130b4e30b429181231cee04d40b68e39007205740ad815f0e4a2d7c59382191816230c6ff403980322b9c0288575086601ec09a8271061a099c09c8055026a03d403d8ae700a209c400c830d086615d41338139003e05d401d84fd019e28f408f8039093a02d202ac2c9096e0bac01c80550b0a28f405583f7006a0182067c3f701de033a0b6c2670272025c1fe8304826b048c73b80191bce347c66989c50646103c6ae8427041a169c616852315ce22fc02881a71a660c4c01b86011db6030c219857508523b1c43c804f16be2c647268309150e01245ca8acd03f62c9c71c8a47044100de03d8ae700a209c400c830d086615d452d8a5d0d3a04d41288a3d006d048e669820d003201442198aed0aea01ec19886011db6069c6998ae704e2030c6ae8aeb08523b1c45f8d1f10d2266442e8cb30616204460a812302da384c70a869d15de04d412b825106e905b600c8de71a3e334c4e28323081e109c10685a7185a148c573827104ce04e43db8c250c3613f471c8725164e2e442248727116a0d840248b9502e61b4c6ff41238076240460d40f580320144219857500f62b9c138830d0a9e099c09c839d076a270401a8cb1032e048c16484b7037a00e451e858507ee018203dc01900a22b9c2ba8267027201fc03d8247006a043203dc01915ce099c09c80510aea024c107825304e201ec2c585ef07ee099c1c3407b80320144573813904ce15d403f81a70126083c03b82530036008c3e18759057a214c2198aeb023e02d403d82810ffa105407a416b8ffa196c04140b58b5209c42fe407b93e6054c28780eb07ee0342028caeb07f22b9c1338139043616ec0858089016a05ac37d805102de13cc0cd801902d2099c09c8abb033e12b412d849900f5014600c8de71a3e334c4e28323081e35742138ae715d6086c2dd810b01123b1c02886fb18ce0c5445f8cb30e7a30b42918e3910222c9c0968e771db610a43008e4d0f8d05ae05a80930592086c0b585bb089a2b9c4498583036a18aa0b5cae71aba006468f8cd315d6086c2dd810b01121bec63383151966379c4e28323081e109c2d38c2d0a4604b473b80511d8e3b6c71c8429117e006468f8811164e180472687c6816b2b9c1338cb102da) (ReplayFast.packedGroup 6 0x39343008de71aba006c66889c51db610a402e839f034e34cc1dd8427130a078403a8d1f06462f0c61685231812162c0d480311cee08344258b5f164e07ec0e081a315de37fc44488c30e86302c131826d14fd01de72686011bce006c66889c51a660eec2138323178630b42918c0915ce19c4106884b16be2c9c0fd8acd06fe14940914075803605fc573405d8376014618180311cee35742198edb003633445738b75079e347c4c280930aea069c0d4820d1a66212c5af8aed1bce22440288d5d003633444e28ae716ea347c191820d0b4e30b458c881506be39342d185a90c02098c1358a7f0ce219d406c85b91d8e2a1c0918dff08cd014653580d0806b032c568810480372bbc01a810d01fa106c00d8a9310be026c077401b99ca00d40838aed1c9a043476d80951c7201dc513805d1aba099c633810f18ae1364124847700a237fc73b8035020e379c3008e4d1c7204346ae8c6718da347c1918bfd0b4e30b459381fb07c2109c2918c0919ca3b6c1338023003610a4070807480ef379c68f8c6718da0c8c1f08d5d084e099c049898501fa1804011801b1d8e00c407081390aea226c73b8d33041e2f0c03b8c2d0a4630245438123159a07ec5778b2708362d7c0158a93017101760868ae90a9e2bbc42f83b500ba0462091cec703e1041e04a8e39006a2bbc086808f083603f421981230b1e2c942578107047609f445b8bcd017e0d0c1a3848c82473934300810d006a023c6f38d5d0652109c633801917fa339453781ff185a148c604842915d23b6c73b8be1021e34cc6468c57121e2d7c59381fb159a0dfc0248b9518723b1c0d181851bfd043655f8abb04ce00d41fc879902723b1c68f8c6718da0c8c1f08de7130a3934087860104360a6c145812d1a6639dc5e187031aba30b42918c57012a04bc71c884b16be25ea01ac035157609da01ac7fd006a00645778ae908ae01fa07fcc3d0669020e00c895715d101560dc8d5d1cee3934300802110962d7c60781fb0382257415b40358aea099c049865b0ffa008c00d80ff13f210cc138830d02720af409d8641041e214c3ac89f30106094c0a9810d006a1ff413380ff0c8227cc3608af50c4500d6574850f01aa267c01a8054821b099c00082e7006a043208ec3b519be0b9a07fc1e5053103ce3008c6281df04642a782e681d730d405640e7964e112206cce4d0611033e10480c78da61cdc0d140618c0239346ae83fd1bce38e4461802f04ba0182061c2e915de23942f680630c6e031c18b40b990ca212a052c025003a1e6c3ce875901cd02662bc865480ab0fdc1da805480ff2b9c575807f013215d42198e3907fa0e44402814b0e8230743b4816b022d02665768aeb0866341c2ba8bb70ce219d40d3874102961da40b58117005600b42628ec71aba334c4e280a51792274c0ff8c2d08523b6c73b86011bce148c5938449150e01245ca8acd1c9a07ea03fcaeb176e336c61f814f0c5101d647d8c67159a08241c181a300922e54763807511f61fec3a08a4b18ae061203acc5700cd01be08b86fd092d00b6576806f03b22bac0d3857500622e344338aef14ca01fc57487fb0c5e00b43f187dd0eee1da403a8aef06060e4c413407595d62ba43fd8a650866073c4f98a4b054e080c0a982ad12de29044b980830f420a0c45b8ab509462bf41968696805b2bbc573830d005a38e41c88a47094d00b66ae8cd3138a347c191857500fe33940bd84bd03fe30b413081a705ba37fc60780b300ea069c6ae857500fe0b746ff8cd3138a347c1918ce502f612f40ff8c2d181e34cc573813904ce02642ba806f00fe2ba443381a715d6076453289ab1db61b043388dff1aba0b740168ae715de379c4618c251c72334c4e28d1f064633940bd84bd03fe30b460780311cee1fec5328e4d0c02196c0e781fb067e1ee404e40999a8e083c04980b90d662e4460a811312ba026205ccedb006239dc45a81a3041101d60d38d5d0aea01fc5748c5705ba37fc66989c51a3e0c8c672817b097a07fc6168c0f187a09845738c6711f6379c461806709a222d403a40b38c02112204ec2b70411026676d80311cee345c60588b50346082203ac0311cee3b6c04e8208805b2b9c1868aef060604e4133857504e210cc0218035005a024c3a1885304b6094c1da82e7173e267c46e82c507ee1e1c305866b00aa296458a402d9bfe2b9c6f381a71aba15d4037803500fe2bac0ec886714ca2ba416e88c31a3e334c4e2832319ca05ec25e826103fe072c01d830d060634cc219802d0306062c67c8313074a2df4268807515de00c473b8d5d073a237444682a508d638e415c8ec70d662a1c45a8acd034607ba03ac2e7183a01d2016cae700de0c3404c817919f200d401d847d044238e416484331bce334c4e28d1f0646069c57581d910ce29946ff8aef1a6635745748ce50ff605ec60f8edb13d200b40ff826103960e9461e88c309a202e40598259116e020c1018626817300c473b869d181622d40d1820881332b9c01d847d006a069c57581d910ce29941338575086602e417582a501560b9c60e807515d10156075805480ff2bbc219803880eb0bcc14b811716ee054c55b8203191101be2ba8aeb08662bb4433886d15de2994032803915d100c6018886915d900c6018857508662bbc01c8aed1aba023c68f803119a6)))) (q (q (q (ReplayFast.packedGroup 6 0x37fc01984d5106a00bc35981fb1caa322c1c1866d0b320b0447a835b1de224b4162809b023a1d0c53c8e77002209aa01fcae708360bfc3fd8c8917021d643aa875316ee00cc4b489670e0a0b2c13d803f0a2e0bac3e1871b05ea024c17688250b32183441a883f04d619dc45040738c0239340538e391aba02542458ce5102e2ff46808c2d13ea07ec6998c6d07760d9c1af8c09070618746f387271caa018c0358c390e72085c6ff81ac80c7379c30e8d331aba315c12f403395ce0ebc0f98846802f2b9c3fd818f038a0bdc35f8a4311b21c5c1cc8a3f148a018c28b80f7059619744b38b8112de25cc1468b3f051d004e2d68aef05fe144c22181110066004c00b8c368097323410f400395de0bfc2898aeb0b5a110c05387fb0cb601cc121839f073a000c5768741191a193c0288a530eda1dac3b7899d12e230dc67e400380e60e741cf8aef05fe144c2d68443186e01cc04083cd1cee0f0c2038aef15d6000c3ac8aed00a2357404a8ce51a3e20cc6f384270eaa0e741cf82430302196c76d82ff0a26029c71c86011c9a1fec699807715ce334430e89c510ca12d44258c2d0a4630245bb8231105e37fc3368b7d11b600bc1de817b17ce07ec5c88055159a068c1c18c390e72085c36c86d50da60284505869905960d4417e80630096236464c40a18cb619b446d81f715da290c1d7888f01c6326426985830d260b8c050408195de2bb417f8aeb10ba02fa028c4430b5a02e2001c07304862bac0c0865b15de16b42218a53018a101c576808100062bac0c0865b00a21a3457a829d0179014657587fb0c45000e05c8aed00ee2bac00181f70b261f0c3c3882f04ea2bd42ba8ae7109e01441a6813d031902065758a1702a6196c529873500e6090c577851308860bfc3fd8077075e0c4426987050d1a0b2c13d803f00a209a448187c305d614c42a28080818b0bfc36180be817314cc517864316ca2b9a039c0b90b5a1d6403940b995de1b0c06440a796022bba04ac2df15dd01ee68f8d331aba0b6a03bcaef0aea025421c828900ed00ce01980c880ef025421c807b15d22bac03b82ff000a2b9c064841b04860e7c1ce87fb0a260b0c24f8c3b091e054c28b88d112ea194c38282fd014e031204dcec709763b6c11340958b5a2bbc17f8aed012a0e7c1ce883b08360b94577841b15da0bfc57585130586289c148835b05fa018c1b6812b0cda123c5068614812b01dc0648aee80f70b7c577407795d60444573865715d6004408d807700f6018c57782ff08360a4203dc077002201ec2218077156e16b408f83df07ae02540f38204812b0ed4296829080f72bac57487fb02222b9c002807b0ea61b0410e8cca80f72ba403d816102fa1fe203dc11115ce2bac03d81f915d901ee1748aef05fe0b0c20d8aed06b6266451784f9105e0db433640778a262bba03ac04301a50186575853b19b9017602c80f080ab347c408814480a309bc1874031806204b407281a4804715e42f9401b8c021122004c0230062006c66889c50012319c18a89d315ce0be468f85a7130a008c07e86011cee3574616881515de37fc56d8aed1bce28bc5be8edb034e34cc4258b5f1c9a27440288cb300c202fc1c3896111ce09bc02189e50c9501464c2801b19a2002463383151a3e212c5af84291db627144e985a7185a2054011810f0c023b1c03d8b9118ae1b22011c01b19a227140048c67062a274c0878aef18ae07446598dff081e03f4573860105ea008c010803507f2086c17c8ec70b76347c0968985012639dc1b7841b06ce2b6c6ae85eb187a014454981bf0d1e015c726865d04de0a1419e8b1d00a9014617c8ae919ca187405d8389067a280c71c84490d66014202ace3903ad0026004802680a32a1c183402787f2086c090814f0b7500266ae801b19a227140d38d330776379c2138aed00622bbc0288009130a39dc21984291db62b9c17c8d1f06462f0c616852300aa1d643aa8753004e05645bb826b1c720172013c01b15ce0be43a1800915de15d4049805108661d643aa87530352045c0ea88a914d6162c1da80d5173e03440138043109210141e1837506b101566ae801b15ce0be468f8cd1041a212c5af89c506462f0c6168e4d0ffa39dc300862310b619c471c89f5181207ec566837f024614ec1c58af519ce1af46ff805480bb19d403b40099bfe379c5768e4d00362b9c5ba8d1f16a22bbc0d38d33130a1ff40288d5d00623b6c668860100ba14ec03a8aed00362b9c3008cd11db610a40188d5d00a226140d38d3315de2d445ba8d1f1c9a379c02e853b1cee27141918bc3185a08344258b5f001213fc2ba809304de02543ac87550ea629945358b7710560b8204acaed00362b9c3008cd11db600c46ae8051130a069c6998aef16a22dd468f8e4d1bce017429d89c506462f0c616820d10962d7c58c881506be27442ba80930ffa39dc31186710cea16e41c58cdd19ce130c0bd815300c2034453588530a82114a004cde711862c645738aed145e2dd468f8d5d19a22714191820d102a0d7c30b85190e5a219c4368cdd14ca273c1328c4d1d8e285c3f387df155a304c0044075989a189433a8a6480bb27141918bc3185a08344258b5f163220541af89d1118639dc7638a8702462b340fd8b99104e38e2028c05103d2079c4448aee80a310cc02881591c72) (ReplayFast.packedGroup 6 0x23ec486869f1a02098467282490692302423b804a805b1ebc01684c48027000c01f8a3f148a2bac576802b0b1e1fec6998ab71076289c6f38aef006235745a886ed0a5e150429d87f90776299462b84270c5e09bc028816705e219643388201050a32243d08c67099a1c0437982950836274c6808ce5185a11dc2918053022a004c3d6828716f5014e6ff8de716fa339447d8c5700062bac576802b0b1e18047268a2715de00c46ae824913a2014c6f388c31c9a000c5758aed1db62bbc0188e77027a0c6c1088259012e38e4220809c80a7012c1fe80eb012e0952028caed15d6000c29d87af005a1312025cde7118639340018aeb1db62bbc0188e771aba38e422082090346019c6688932807f000c576803f000601440258aeb15da1fec5138aef00621d540298b510c4628541008303104e02fc4f0861280a7000c028804b1736000c5758aed02c227345778031060620343fc8393040202fc4f0861280a3000c5768a271431012e0018aed121600fe5138617139e31da019caeb000600c473b8429038100ae001802b00322bac6ae803f185a379c019805b084e148c21984291bfe2df43008e4d1db600c473b81a70aea323408b87fb0e820b640f481e701b2012c575800315de00c4056404b9c722f040fd82d3159a0e0c0248c390346302c02988c2805710cc2ba81170096000c5758aed1aba00fc6168de70066016c2138523086615d408b8759034e1fec2148dff0c02393441d8edb15de00c473b80091c72302403184330aea045c02984330aea045c01586ed0c3a079c0f4886518ae2bbc575800300622fc4266805103b5018e4618b2703f62b341c180491872068c6058e131c2a2cec38f85bf0d3a23f416489750ca604dc45b815313e6029412087b30f762ad42e2867280a700ac30e800315d6088c029405b87c20ca468f405395da000c29d8d5d18ae0c946688cd300a60a4c68f405384ce315c6338aef083623ec576883b144e2bac6ae837313863394290805f0232217c2a78cd701de34cc178808d10961ebc5af886d105621e422282bb066501460018aef1aba01445738cd300fe014c669820c80a7347c408817b15de106c2d185a91aba3394586852110be153c02f811901de047404680c101be34cc4cf8313079e2d7c045835480a32bb4001853b0015013642f80ee8017002c575404b95de2bac001803103d2079c056403f80662bb462b8aeb000600fc00c82d303fd00fe68f85a7041a334c29d84cd00170e2c0058a3480671bb4418832300b6339200bcaef15d6000c0188c6880270c0c151822b07d9002e33a86710f5d000e0d38aef00060b7c57440038b5a000c00587590409002e00184430b5a2adc08f839d073e2bbc17f8513186e004c73b8aeb0ff6005c4f98aef012a000c55b800b1bfe110c2d6811f0486339468f833705fe144c76d8aad156a029c71c86011c9a34cc03b8d5d15ce334430e89c502f6307c25a8c15102209846168c0f181207ec566838315da379c02a81a318721ce403e86d90daa00fc20383c300662bac3fd802119ca2bac3fd8d5d0c5e02ec14a8c130da62e443668d19112e21e45e8832f104a0e640268c9e807f004c57782ff017d00ce6ff8e1306aa1b4c029891e80432bac3f3862e802f000c22185ad156e047c1ce839f15de0bfc2898c3700061e3c0098e770c02029c71c8e4d012a33940058d1f1066357419b8d330f1635245e18c2d06ce2b6c6048dff0b5a2bac76d8aad156a1fec5738cd10c3a01ec60781fb159a0e0c0bd8c1517221acc0d18c390e7201f436c86d515da18bc3f387df18261b4c6f3401380220192005cd5d1a66025467286030016004c04785ad15de0bfc1f28de7084e2bb417283e9000601441ce839f048639dc5758c8d0e82110c2898edb156e029c71c86011c9a1fec0258ec7085230dc5738cd1055618743cb89c502f60b5416b8865058e20d441781fd0c1e1d2447d8523164e039c57a8c5703f62a1c6338acd0e6232b412782268027106c577400395da16b457782ff00262b9c517800308360b941668aeb014e025403b801700c600cc43c8d1f15d601dc57782ff012a16b4001841b059a004c5738a2f002e319c3008e4d014e38e46ae809519a22b9c2458ce5102e2ff46808c2d1a6609145c889f503f600842d6844315de0bfc289841b05ca0b3447d8edb15d61fec6f387271caa322c03981870b7e0ebc329897d12d20b2c13d8059007e123c0a98143043a082c5c083b50aba0aca031c741055619fc5f4403f8042007416440338c02029c71c8e4d1aba0254672800318ce205c5fe8d01185a34cc63683bb06ce004c6688ae71a3e122c1af8c09048a2bac03b8aef05fe16b420d82cd145e005c47d8edb193200cc01f86c10b5a106c17f82e5059a2d040318b7710ce21b410087f880c716b420d82ff05ca0b3441a8a2f1c7218047268d5d0cda236c15482c11bfe19643c48ef1181e35240fd8b910d6639544d78de7055e0e0c369831900d6026a01fcbe7172227d40fd8de700c601cc3938172806701dc1cc8601014e38e47268d5d012a3394633881717fa34046168d3318da0eec1b38cd115ce347c245835f181209145758aef05fe144c2d6841b059a28bc00b88c505ca1fec01f865d0ca602dc54f80f701f22f44175852b03562e4451f8a45141a1c6c38c88d10e8e)) (q (ReplayFast.packedGroup 6 0xcf40bb82bb088900ae5778aeb0006002417582c3093e123a011caef15d6000c0188c68801f002c5748001000b2bbc1c881568003379c6ae800b045e2ba400c8d1f000600842d38c2d16fa09840098aef15d6148467386011c9a3b6c0188e77001238e460484290866069c2ba8d33109600bc0fd8acd0706012461c81a30002379c5768cf919f6277c45f811303862b9c00282b7169a049a000c0230a9e217c05583b500020bec46e82c514ca0f2c232848f029a037402b806f156e106c00740239bce2b9c668817b00a9008667381b88027002c574801315de10cc2ba8038802700ac3ac800315da289c43685ed108620ec237882b0016339c0b081b915d60bbc0b2816315d2006457785210062002420d80bf00be0bec0098af511ca37fc019803f028e28541358021012e008c15d8b9e804300840bd8cd10a9e1c1c076811c807f2bac001800915de2bb4513883b00162ba4290802b0eb2004c0198d5d045e006468f8ce702c206e42d38c2d1bce17b40b1886d02ca37fc5be88e50d22196c02f841b108620ac11c84270a4618047268edb006239dc34e82bb01860c244b082cb058602f417587910f0200ec6998d4919a20b6c0bd88c3182a32145c881fb0da61cdc0d1820880672bb40b0816310da05944ef81130586030a010cd5d1bce002c11c8427045e2ba400c8d1f0b4e30b42918e4d0c0238e4604881113d2230c010401395de002c574805f00062bac576830b10da20ac01880bf083623ec51385ed108635746f38239084e08bc00c8d1f19ce315c0dc85a7185a148c29086011c9a002463384770e2a0ad458c80330b46136c0d48dff06e2230c4e8835300420b0c2bc809701ae004a019cd5d11f6000c62b800b19ce11dc574801918ce0ad46f38239084e08bc68f81b90b4e30b429182ef0c0239345758edb15de00c473b80090362213471c839f076a302459387c10a9e07ec668803303461c9c1c485cd1006044a015c00315da289c43685ed108620ac6ae8de7001608e4213822f15d2006468f8ce718ae06e42d38c2d0a462bac177816502c62bbc29086011c9a00c426d86fb18ce11dc6ff88fb083602fc185805f02320ad45be8715183a230c4e88021012e004c4cf809902660aea010cd5d001608bc57480191a3e169c6168de716fa000c3008e4d15d63b6c57780311cee002471c802f03f608240d181b71815004e0058ae90032000c57581a91aba08bc68f8ce70372169c6168de716fa393476d80311cee0e4c0ce83eb0b9a016c031400b9c9a000c576883b144e2bac76d8de7006239dc6ae802b156e163c69987fb1bfe00fc5228a3f0026058c0b0816518ae1bb41dd84270016012c4e98d01185a2df456d802100062bac576802b00262adc01f800b00a221b451f8a450ff6289c02989a3126201942a086230c5e19bc0e98843119a277414387dd0d2a1712032c39307fa2bbc575800300622132029c00b002605840b18aeb0ff613c40e9862280432b9c668827f0c3a008423782311a3e26840298325196630542fc830911862e44031c31d019d002e02883fd00260584576886d02c6025c0318aeb15da00ac2c78d330e82347c009816518ae019410684cd0016334a032c84b007e28fc5228d5d1346268465a8d5d1bce000c5758aed0056163c69980130dda0eec21387411a3e0c8c01f8a3f148a268c4d085f9178630b456d8dff16fa01442c585850eb206c42d1805b012e15e43008e4d1db600c473b88c313a20c7410481a30e3a1b4c5c8806504de099c13583bd03a61be44ca4065842204f409c8ae7077a17b437c834a80c70afc2788ae70086099c066405b95d6000c004869d14fe098c01140518006004c0b08c570dda05940b1803f147e29146ff8aeb15da00ac2c78d330c02393476d8de715de00c473b8d5d1c7201442d289a3134217e4031874100b6347c118832318ce13345e188fb017e212c1308c2d05f62d7c6048b2703f608240d180f50059018e001803f147e2bac576802b0b1e291402889a3134217e471c8d5d1bce34cc0098c570dda0eec2138dff0ff62adc3008e4d1db600c473b804b13a634046168b7d15b630240298bc103f62b341c1806316be230c60581a3085230e402440638b1e34cc55b8aeb000600244258d1f003219fc13f87a719ca17d40b584770ccd014e00189a113462bac57780090b7e0a84687405195da004c43682bf00a2016c2d740519c72393400186011aba379c5758aed0056163c699801318ae1bb41dd842710da0afc669820d13a634046168adb181237fc5be8ae7156e3b6c0188e7718ce32cc47d86ab00a623ec63387fb1a660142029c1a300c61d041d9805280c7004c575816102c613c40e987fb0c45016e71c8e4d000618046ae8de715d600ac2c78d330dda0eec2138cd3041a274c6808c2d15b630246ff8b7d15ce16142c58b5b1db62bbc0188e7700121d643a08d1f109600bc0fd8acd070610a413885750272012401c85d118720b74126405383f60822028c02d0e8220b40c2401395d6000c57680130a762992025c2d3099a1c0450b402d9a3e147c15a88c310e61aca009c013000600fc51f8a4515d62bb4015858f156e2bbc018853b0ff2315c634802d022a2a844ad8321010500b601686ed1a3e0c8c71c8dff15d61fec69986011c9a357432c8671050a322463384cd0e02) (ReplayFast.packedGroup 6 0x340461680131c72379c01a8d3305f2347c42588150a4618047268ec715d6004473b8d5d00a22d7c403856500a5004e00a8c6718da357402f8aeb004e004c01c805a80bf0be400f8d1f13a6340440a8c2d15d6379c2918aef00522bac00b80551bfe006c6f38c5705f200d4214844d1db63b1c004801111f639dc6ae869d02da17ac72680fe8027004c013caef15d600441fe857f002e015417f8827021211345c485ab005205a4013839901520ac4265847a804f017c0138ae880bf025c00b80bb0679007e62b84cc802b005400f404180ca006a00fcaeb00be007a018c57f012e21f4020803105d5019e2c484b8806316440924027800e2bba008c067002200c2000c001004d00d6000803480d700040da4067800201e2032c0010111018e000810a80c30004098405f800208f2014c0010051016e000810480af000403840558002086a029c001088d0146000897a809b0004103404b80021bc2024c00103d900fe00082ce807300040ee403380020692017c001074500ae00081988047000455f4021800204a200fc001024100760008840803700042dd401780020fe200ac0011575004e00080ca801f0004568400d800218aa005c8fb18ce0d9423b839b19a500160028191015d001662b8c6719ca0e2438585f480072ff4326831480032bbc5758003000a1ff4000801915d2115c03f40019aba000c5758aed0002005c68f801319a2271419181ff185a09840068037145e069c69980051bfe10cc2148ec71db6379c0188e771c9a003c71c83fd0726008c04b85a90b46002c0018aeb15da000400b8d1f002633444e28323001e38e401185a30b5239346ae81ff185a09840068037034e34cc4258575000a1ff46ff843308523b1c76d8de7006239dc17981e71242045c0d48c4d0c4a2adc02d87550cea2bd407f8b77185e0e3414f8b5f0342134c68c83ae801700540f480870352016c07f800b19ce1d8c06f8519067a01d437c8b34802b000c5758aef002e347c0098cd1138a0c8c0078e39006202b2009c013001b35740018aeb0002005c68f8ce5066e07fc6168261034e34cc6ff843308523b1c76d8de7006239dc00d801d001a00540f4839f036606a4726800f0b52168c71c805b05b603fa00ec01b15de106c6ae800315d6000400b8d1f19ca0cdc0ff8c2d04c2069c6998dff086610a47638edb1bce00c473b8e4d001e38e41c98b7907d602b42d481e703520b6c02d80fe8037347c6728337002e2bac0018aef00620c340758e39001d005e169801319a20832009c09f15dd00166ae8de7034e34cc6338c6d0776109c0018aeb00020014672881717fa07fc616852315d21fec57780171c720e4c018882706020e442b98dff086610a47638edb1cee002460e80b11c9a2adc00d874102fe323416c8ae719a6004c07f401b802e38e41c9800315d600045778031104e0c041c88c1d1c9a10cc0d48dff1bce3574633800519ca205c5fe81ff185a069c6998c6d0776109c291841b16f216a41f584291d8e3b6c73b802b00b603fa002caef002e38e41c98aeb000600c441380011aba379c0d38d3318ce31b41dd842711f637fc2148ec71db639dc0048019000a06dc68f8cd10e1a0c8c18a81ff1c9a30b407f8c570bd5005e6338c6d15de106c0018aeb086600c400b8d1f064600bc00b8d1f1aba069c6998c6718da16a42d18033003e00845758003001235746f381a71a66319c63683bb084e00745988b3b1bfe00047638edb15de00c473b801b18ce31b468f83230b4e2f0c18a808b0169006e6168b7d1782006c543812301e62b32010cce5096a30b401580208067319c63680171a3e0c8c000857515de106c0d38d3300062bac21980091aba00cc61685a717860c545fe887919a2148402f861e8067000457580030012168c2d480171aba379c0d38d3318ce31b41dd842715de106c6ff84331d8e3b6c0188e770a462df4010802b0312161468880d9006500be0f5839f001e0c545fe804d19a1003e00186011c9a069c6998dff00023b1c5758edb1bce00c473b8d5d03fe09844258c2d18122df4543802f001d00ce5e08a87001f03cc007402b91f6319c6ae8c57049100866ff8de716fa35740d38d3318ce31b41dd84270a460004763800315d63b6c0188e7711862c9c2688a8702462b343008e4d03f5005e6ae8de7034e34cc6338c6d0776109c47d8dff00023b1c0018aeb1db600c473b80190c0605fc5748ce517fa2b9c669881703fe315c616890f0a462df45af8929118613443758a87116a003a009cd330c061d040bd867f16be17d4333400f959a048a005ccd1041a2b9c0bd800b0032180c5748b5f0c3a199a005cd1f05b500066ff800b15d2000c575800900020ff41c98579012e003c67c8cfb010a044c0e680170b52168c036400f95d6000c0048021003a2bb40058ae9028e0094019826f001e2b9c000839300262bbc29080310a7629943178281104e017c47381af13ca0722010c00b15d200cc1378003001e2bac5738aef0a42002434e8021139e1d4c35486610c5e015c0a9801f005500866f3800b15d2006468f800315da00846ae8ce7001e3344575817b1022230c11785a7185a2df4726831d0c0209844e880131db600c473b806104120e24063403380162ba400c8aed1076000404b857907260ff45778521144e008c20d805f0ec6))) (q (q (ReplayFast.packedGroup 4 0x319c6368c57099a274c47d801904f227640a88d1f0b4e205461680070bd608d42b087eb10be071a007c04b001b31b44e98c571a3e09242d38815185a001e0038e4d0c023b1c1af80511bcd002e3c18002800f39dc002c01115d5000e57580170006003c01f400395d6000c002843115ce04e42798267000e26d401d8195007a02340c981710f2a204c034801301d2117a003caeb00062b9c0028017086204e427980070f0e00ac01f400780aa2bac00b800315ce0014003801b00822bb44d2803715d2015c133800b001a160c23684d90086283c50286468027005c015803e8017008415181d3140a191a003c267070e11b42c1806b001900160118d330006334c4e283bb1aba08344e98d01185a0d9c5738aeb002239dc00b8055006a01047638edb003600dc214844d00c60b7437d835f15de0014014816c800b38e400289f501662a1c0268acd08c21c9c6f340059a3e315c47d8c670d3e001457440038006009c00a8d5d1a660be400f8d1f109620e45758aef18ae002a001caeb002a004c0138aef1aba319c636800313a6340461680071a660eec1b3835f1c7237fc60780b305f2339447d8c5717da00e40168de6807310a476d8aeb002239dc00b805508c22b341c181a30e6230e40fa806101b5009e6ae801518ce31b4575801f13a6) (ReplayFast.packedGroup 3 0x52455b802f0006106c1c882130b6208cc02e400980060114004800d000a0bac21f87fb15d100360248560800f0124003844d0065001e0018007029208fc0018049006a001c0a48ab7005e00141408c57099a23ec63389d91aba0032003c003000a002402282eb087e1fec57440058006005c0048045006a0b2420080071c720e442bf8097067a0404081800f16c214cc002830306020e5407d85b1133500160028003008a2d8420d882709520e9c1d48155009e0bac2de80670c15003e0018e3907fa0244024841b089a10dc4078ad51112016401880250146011a003cd5d006a319c62b84cd11f6003c00180350092)) (q (ReplayFast.packedGroup 1 0x5c0018017000a02ec00540038046000c28980070006011411b822d027d001e3ae804503be160c00e40058012000c00680071c72001414080350092) (ReplayFast.packedGroup 0 0x5778aeb0002001421880050092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084000a040000080040010000000000000a00840100004200000a4000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084000a040000080040010000000000000a00840100004200000a4000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084000a040000080040010000000000000a00840100004200000a4000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 31, 53, 58, 76, 86, 91, 101, 103, 156, 170, 183, 206, 213, 215, 230, 235, 250] 0x400084000a040000080040010000000000000a00840100004200000a4000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
