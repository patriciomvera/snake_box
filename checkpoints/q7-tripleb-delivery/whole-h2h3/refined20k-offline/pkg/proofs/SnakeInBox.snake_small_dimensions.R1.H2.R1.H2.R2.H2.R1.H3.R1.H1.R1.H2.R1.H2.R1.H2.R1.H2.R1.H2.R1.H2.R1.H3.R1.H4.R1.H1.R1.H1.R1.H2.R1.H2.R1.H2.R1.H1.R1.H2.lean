import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1aa15429815) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e22c4568a9)) (.fork (leaf 0xf617c2d84b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2744d88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c634c61883)) (.fork (leaf 0xd619431823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x11018f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5d64234)) (leaf 0x1ca2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10c15f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2444788b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x14227c48821) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4778b1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61b43582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1101c7)) (.fork (leaf 0x1ca1d432863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1a625c49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39863) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11d88a)) (leaf 0x1622a453889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da39462865)) (.fork (leaf 0xf21d432835) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762d459893)) (.fork (leaf 0xf616c2981b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d875) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c69853)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10f1c5)) (.fork (leaf 0x1c61cc33863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1a224446889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb9d6c236)) (leaf 0x1ca2b452825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x118a2f)) (.fork (leaf 0x10218428821) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e23c4580f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb1d5c2b6)) (leaf 0x14e29451883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742d81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61ac3182b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4d897) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1a432825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x79072)) (.fork (leaf 0x1aa25449815) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc2d7e23c)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2c45782f)) (.fork (leaf 0x1aa15422815) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1cc32835) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e22c456891)) (.fork (leaf 0x1b617c2d81b) (leaf 0x124818))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc70881)) (.fork (leaf 0x14224447889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c434831) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1ca2d4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822c4578ad)) (.fork (leaf 0xf617c2e85b) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467891)) (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4207c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842f821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6604c)) (.fork (leaf 0x16a2644a893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc0d7a2f2)) (leaf 0x1622b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d42a835) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1bc34867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2d81f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43282d) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12589a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21a432829) (leaf 0x133836))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba15426845)) (.fork (leaf 0x13a2544681d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda19431825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x13625449883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbcd722e2)) (leaf 0x10d1a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e22c457891)) (.fork (leaf 0xbe16c2984b) (leaf 0x123816))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43a839) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19416825)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xce19431843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11a804)) (leaf 0x1c62cc51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x13224444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61ac2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744a815) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc4581300)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1742a815) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4781f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822c456891)) (.fork (leaf 0xf617c2d81b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433829) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431823) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc778bf)) (.fork (leaf 0x11518f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c437851) (leaf 0x139842))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6d66234)) (leaf 0x1ca2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b21642a819) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21dc33837) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xee19c31847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1422744c821) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4768b1)) (.fork (leaf 0x2022043e841) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x17a2c4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de2fc5788f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea39452865)) (.fork (leaf 0xfa1d432855) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1a433863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x13e2744d893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762d459833)) (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x1a228448889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbbd702de)) (leaf 0x34c3985b0ae15029c43026))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 3 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1622bc54831)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x18e31461883)) (.fork (leaf 0xd619c32863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6585b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x16629c51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x18624c41803) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd219c32863)) (.fork (leaf 0x17e2844f897) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219422825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc357f2fc)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120810))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3b472865)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de33c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc217c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e22c456831)) (.fork (leaf 0xb614c2581b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc678af)) (.fork (leaf 0xf61cc3585b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe619c31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e478881)) (.fork (leaf 0x1a224447889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb8d6a236)) (leaf 0x1ca2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xf61742d853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1161bf)) (.fork (leaf 0x1021842e851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e27c4788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb0d5a2b2)) (leaf 0x1822844e821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742d855) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11e80c)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xc21642a819) (leaf 0x121892))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d893) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b859)) (.fork (leaf 0x1da1b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1181ef)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235462895)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c63847)) (.fork (leaf 0xea19431845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x13625c49883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbdd742e6)) (leaf 0x1111a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e22c457831)) (.fork (leaf 0xbe16c2981b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e42c839) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32849) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744d895) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac32863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f4768bd)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4d62234)) (leaf 0x15a2a4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d636c6588b)) (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11f80e)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1642a845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ca1d432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742681d) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1622b454831)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635469893)) (.fork (leaf 0xe21a433849) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x13a26c4681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431843) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x11218f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6565234)) (leaf 0x16a2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xf21642a819) (leaf 0xce595242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21dc39837) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde19c31827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x102145) (leaf 0xea1541a815)) (.fork (leaf 0x1b62744d88b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842f85d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1c22844e899) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722d44c839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x2022043f841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0xca18c22825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5702e)) (.fork (leaf 0x16626c49883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbf57723a)) (leaf 0x1622a452889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2844e81d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x16228448889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61d439863) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba56d236)) (leaf 0x15e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf61742d81b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b859) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x131832))) (.fork (.fork (leaf 0x101147) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023045f8b1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb255d2b8)) (leaf 0x16629451883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda14426845) (leaf 0x20238440861)) (.fork (leaf 0x1be2844f89b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1d434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744c895) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc357f23c)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc4782f)) (.fork (leaf 0x1aa1d42a815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x10d197) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13623c45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1622b448831)) (.fork (leaf 0xf616c2984b) (leaf 0x124898))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a433849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2844e88d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023f470881)) (.fork (leaf 0x16224447889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c428831) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8569236)) (leaf 0x16a2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1b617c2e85b) (leaf 0x122894))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1021842e859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc728e3)) (leaf 0x14227448821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x20220430841) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x6704e)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc157b2f4)) (leaf 0x1da2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xc21642a849) (leaf 0x121812))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0xea1942a835) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde13c1780f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744680d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0xda1942682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2581b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1121ef)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1b43582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda19426845)) (.fork (leaf 0x17a2744a81d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1b432863) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x16625449883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbd5732e4)) (leaf 0x1101a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1622bc48831)) (.fork (leaf 0xf617c2d853) (leaf 0x123896))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e434839) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212423809) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c631461883)) (.fork (leaf 0xce19431823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4561234)) (leaf 0x388590aa14c29051822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e634c59873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da39471865)) (.fork (leaf 0xea1cc32855) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822c456831)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10e1ed)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12223c46889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c436851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11b806)) (leaf 0x15a29451825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe1742d853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xce18c23827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822844e891) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043c841) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61bc35863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b232463889)) (.fork (leaf 0xea1b434865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61cc31853) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1da2f4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1d432835) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x12581a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021fc3d877) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d21a432849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x20230440841)) (.fork (leaf 0x17a2744a88d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b432863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x1a22c448889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61d439833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbc5712e0)) (leaf 0x34c3985b0a814e28843026))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822c457831)) (.fork (leaf 0x1b61742d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a859) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744d895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x19631461883)) (.fork (leaf 0xe619c32863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e27c4780f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb355f2bc)) (leaf 0x1c629c51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e638c69873)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63897)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2844f88f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de2fc578a7)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x120890))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da394628a5)) (.fork (leaf 0xf21d432855) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644b889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19626c45883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x102a03) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744681d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10e1c5)) (.fork (leaf 0xe619c31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e470881)) (.fork (leaf 0x16224446889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb956b236)) (leaf 0x1ca2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2981b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1171bf)) (.fork (leaf 0x1021842c851) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x112a23)) (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb155b2b4)) (leaf 0x1c22844e821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742d84d) (leaf 0x12689c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134838))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xba16c2a853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1a432845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11e88c)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1a433847) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1be35c678c7)) (.fork (leaf 0x14227c4c821) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235462855)) (.fork (leaf 0x1d61b435863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x17a2744681d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xea19431825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4f01e)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc31833) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d80a)) (leaf 0x15229c52889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b617c2d853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x13a26c4a81d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5563234)) (leaf 0x16a2a4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca1b432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x10e195) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb64437425185022c74142423f8b3a2ba211ec81d15c508ee29a8b410a5d018603086bb15d508e66b782bd1ae108de423884d15f907664aa81d8846b2b9c42d886e8467073c572423195ce07bc43a422995ce222411441f59eca3d9c0fa8a9b15d908b6444886e8457267c4cd80c884532b9c38c889f10e1089e30d840e8447260457742219a4634e210fcd6f055e35c210ec987171e260210cc96f15d9081625b820481272bbc46c80931309085e3e287ba81eb3d3c07a8f50842b0b8c09a421391122b9a107cb25025d083672e8e7084173b4c0788ed48413294c51942079ee2081a081c1031ef5081e0818f7883fb07f457642058c0e17da101c5f716a217b2100caf10c5607820fec41316ba10520fcca53145907de78c85411e3507d67b2861d1ecd07ce4908b8b123d040e7ba81031eed07c65b8846683df217442d80c683db2b9c444889f0e3221c20f5c7f515c107a646c891683c32bc412281e083cf2bbc4c28ba712fd07966b782b51ae1078e43a8ae6815702ac57641e18c1217d20efc89f10e107664a980c683ab040c31f40b381662b920e9c5f115e107461a8834b0189073e57181990b5a04b20d5c35d035507360cc852a83972bc442b81c9953229fa0e3ca99153a103a0e2c62b0bd9070e4c681ac8383271c4e18afc836311840d7c3e907d60312055c0ab12d606b64c880c883570d5406241a995ca18ac0588298834f2d5442f41a595ca0a8c5a1829e834702c457241a1923a2baa055caed12ce02ac4b5419f87c20f74062419d9f2e3e9a0a2c1451ba1066e0a28dce832305146e6418f828a372a0c6c1451b9103b60768ce6831703b4672418981da338a0c1c0ed19c106060768cde8227044c66c417f8226335a0bbc11319a905d60898cd282e7044c6684115822a32ea0b7c115197105b608a8cb682d7045465a4169822a32ca0b3c00b195505960a38c5282c7051c6284161828e313a0afc1471899057603c8c30827704ec610415b8276307a001c003182505260018c10822f300c0a4811717e905660a48bf082a324dc577414f95c620945c58822829b209c3e587fa828b37140008dc6825b083c57141279402280c063411b83b21ff208ccae10ff62e143fc40a98df202a45764115995e03946584113999a333c087c19b15c9043665e8b3b197d03b666d80ed19b9042664d8c99166631ba03dc1091909002e0058c95190a0434005811d028e325403d8c4318a63194005814700f2325403d8c9718f631f46378c6118a20534620410d98ae2cc462c407b990a30e45938c3a8017053c03d814718aa04746238145186e04ec6138113021e045408c811b021a002c7d28fa3176d002e0058bc4821b04345e9411b824e2f7208cc11b17d5045608a8bfa821f043c6054113825a306203dc147023a01e409d800318d231ac62b8c5918a6310c6228c39186630846098119022e044c5f98bf517de2f8c03d8be08233300c5fe8118829f051c08e807918fe3204637814b18ca314c622814d986230a45908c2a829731bc62b8b2d18b105260a48bdf01962f820a4c11317c5051e0738c4a823b01e40a28c3480f3051c0a4811d022e044c6028c0717fe2fcc5fa8bef17c601e45f04149800630520a3c13b184505160a28003025a305a0a2c13b1849000e6068003181d04ee60d80e3183904b6087811d1811043e08a810f17f1045608d811517d1046e093811b17b5049e093812d1f463e845da412d80162f0a093c10d17a10476087811717ed043e08a810f17cd045608d811517b1046e08d811d1f423e7c5d9411d80162f0208dc10d179d045e087811317c9043e08a810f17ad045608a81171f3e3e745d8411780162efa08ac10d1799044e0878bd5022604547cd8f99175904560058bba822704345e4410f821e044c7ce8f9b175d044e0058bbc821f2f2c086cad9178d002e56a8bb8801300245c1800a821700245c0800a820700245bf800a81eb00245be800a81e300245b9800a800f00245ab800a800b0014586800681db0014585800681cf0014584800680070014583800680030004582800281cb0004581800281c7000458080028197000457f800281932b6c56b8af8818f2b5c56d8af4818b2b5456c8af28187002c56980088183002c5688008817f002c5678008817b002c564800881772b1400540b9956e002a05bca61001502d64768006815723ac00340a791ca001a04ac8bd0005024e45c8002811b22cc005408b8fc2001a044c7df000d021e3888006810b1b8c00140838dba000a040c6d7000d01fe368800680fb1a3c001407b8d0e000a03cc685000501de0038683000901d60038681000901ce0018677000101c60018675000101be0018673000101b60018671000101ae001866f000101a6001866d0001019e004866b0015019632e800880c7196c00440558cae0022029c6510011014631b8008809f18cc004404d8b8a0022025c4af001101262528008808f0c1c0004041860a000201fc2fd000100f60658004806b03240024031818e0012017c0c5000900b60618004805703040024029817e0012013c0bd0009009605d8004804702e400240218116000200fc031000100760178000803700b400040198052000200bc0250001005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x160028df4858b0b1470141459b4e05120bacda502e905ae6d1816a8597367c0af418d87a206341658d9d05f236b2165c2cb1b750f466c383cf9ae60f366ae83cb9a8e0f2669b83c79a420f16686818182d233e20b9cc9f02b105a615f83c5030205cc6608c9d02d10f166748cea857f321c15ecc5b18e105265f78148833b2fb40a44165833a059415e8f8c82cb05947ca419d833a0afc15e8f8a857f05947c940f581ea3d3415f8f4281eb03d47ab42d385a63d2c15f8f4085a703d47aa42bb85763d2415f8f3e857703d47a942b7856e0b0c76842b784163b7a0cdc19b05863b3a0cdc20b1db906460c882c31d9506461058ed8831f063c0c882b91bdd06460028dfc831f0b1470541898312063c15c8dec831f00146fd4189858a38220c1c18303120ae46f54189800a37e20c1c2c51c0d05de0bb8183057237a20c1c0051bed05de1628e04828b05140bb82f91b6905de1658dc282eb066c0ba82f91b6505d61658dc082d706440b582f91b6105ae1658dbe82bf063c0af82f91b5d057e1658dbc82b7056c0c480d5198a05da0adcce919dd05660ac818302ea05ac661415999d233b20a4c15f056e0aec0ad814902b20b4a131c49d15d6279c57741158c12187c30d811484bf097c57240e381c602c4131417181ca06f40c98170811f038c04b808e85df2b9c44f82ee8783039425d817b02e10abe570882b055d0eee07180cf0162023a0e2ca970389085e07282168617000418984b906150ee64ed89e701a6119a004c009158d0ede55681cd15c905360a68ae0876b041c45543b38b620024249864b0cc10ec657885f516e217c2107c20f026507ce0f98aea875f21c457340cd81ce03321d6c81f15c50ea64128ae2874f17d457843a38bda2bc21cfc82115c50e764118ae287371ff45704399881e2bb21cbc00111850e5648b8aea8217042c32a439390e62b9a1c8c86f15cd0e364c28aee8717261c577438592d22bb21c1c001061503c607889f487032484575437f92322baa1bec91b15d50dee072817086f310345764377882e2bb21bac0f109650dce20a8aec86e3038c047436f86f22ba21b3c0cb00650d561bb8ae88423084457141db83b62b821a8c10f15b61f5217dc0e50f750a7614e8ae4853f0a7c572429b85362b92003c00705f50a861508ae486930ebc575434787022ba21a2c37f15d10d0e1bd8ae886831fe4570433f8ff62b8219ec7f515c10cee0858abe86730eb4575433793062bba19ac97d15dd0cce5418af0866329f4578432990ea2b9a193ca8515e10c965408af0864729fc57843218bde2bc218dc0e30dc905b64388ae682c321b4573413b80121982022c04515d103560b680d51946326c64c814081ab0c6c0b080d5027631d462d815f056e0aec0ad814905a605645f68b1317dd0c6e0b08c6f18e604ec06acc5701aa3162115ce8b04563a3218cc86f15cd08d65738889046907760ee8ae0862f037c06e80c4861f34744178d1e861b130406242d385a630020fac1f51ed50c260fa8f6882c3058464742bb857630b215bc2b71879058e1ab835b069a058c51443079e8a16f47a3430585062cf414343038b6e169457d43019c720f0c71d42b581c60f8415a42ff9d16264c74642fd833e119a17ccdab020e36a217bcd7f1ab6358a17acaf1144a29fa07cc0fb165203e2179caad065614d2178c89f10d90bbe398886c85db220443742eb833214ca174cae907010b860d785f885ab2b941508299004d080e51d82a8838b2a6454e8aed063a14220b3ca5300c228a20b1ca5315d5057618e861b0a11052e4c7898b15f9051e0e28af0823b0c743038508822b2a0449b8aec82272b9415382a0821b16d40db8580820f2b9c17588a315c503b61018af081c3061c128407b897a1624284407981961a42005c10d05aa03b40898117199604540b1815d001601e408e8147195632646568c57029601ec62b8c991852038203dcc31188a01ec62b8c991872041a03dcc53188231446338c7b00f632420aec15d18c2059c0848c7682c7059c084816318f6324c0058cac85ab33a4679410d9a0e341416a8cf5021a33da16ac117198e05fc0c5816f99d233c208bc16f05aa0584649811702c631f216acca902c232346428ca719362cd464c4161822e31e463b814b0277000c62e411780060574631400382c20b54170813b00060b4c08b42e1857630ba16ac2b7187d0b4e5fe805f17fd0b2e6db80071b7100166f880051be50b165748dff06b63802161cec509323b1a15fcf3b047e3cf20fac1f51ece182c7b241f583ea2bc215ecf8702163e220b2cf8f00123e420b1c15d18ce059415b811d188505760b182bd0576057215ec2b718810aee61480a518550ae657782b91bca0cbc6f142b995d6378c46e8de485330a6457242b7987202cc61d42b58136023a158c0c901cd0abe34c87fc855328bc5d08a2a85470f64574429791e623e4230408195c6207c14a808101910a56571823d0116207a147caf114fa2e94541428b85462b9213dc03d005e0a0213cc5f315e109de4fc89fb018d09d63fb8ae084e3090412180c484d716142c68afa84d3220c440888715c2010c07e426781fe0414444804315c109960cb829884c7090c047406191e223dc063405f80c2017c571426192ce2bb212fc29f0555096651f831d06f1095605180fa84a7)) (q (ReplayFast.packedGroup 6 0xb4a161c18b0585107e0ce841e8837067420d419b9d6a066a15bceb51d660ada2dfc19d1dd516e60ce8eec892f1c7439080c6827718bc2d4849705ce192c09d45b78e3a1c8409345b3832e0dea178c2f115cd16c60cc82a08b3f087c6be42af95c20abc34c882b0b3d16be43188610191169e0808b0f01fd169606981308b432b841cd859f972e09d2236cae100860b44236459d9c720ac471d4595807203ea2c9cae900720d122c7cd6f059235c22c6c35306b203122c2caed0146186c1bc458399361e7464c457f829214fc0c08221057e0c3c68543bf877a0efc57d440993b62702054c31f081202a4130457981fa2c7408045378a6e2bba143c09d05560a1a12ac04304a9155e573816d06521cb40f743f982060fbc103857a801714fc1fc85571a120c1c2bc800a8aaf056c0054307844a33d20cecee109363b8a0c5c30715d63d1c0c5855682930524022819c8af73e140b24579822e03522bbc025004603fa2b9c5ab0b0115c61878cf68ad316ac295403795c200dc2c580b5830a0772053c0a7016a0e321c1cc9b02823262196c3830aa60cb45758a530729158601b83668abf2bb418f86f704c1156e5c682188ab316b42c0455794a62b8a2aac3150aa513f606387d309f9154e19583828aa300ec1b3454f8b5e0df22a6c62b0bf10246056809080132aac004454b904e03222a4c8c5072d151e30b810a82b33c347904109861e342c1624003800604240ac44f989f214ca2a2ce430a87385c71645419a3a210c68f42259a3a089468f453f997e061c65e44fd824e13f210ec21d15dd14f6318862b064914be2978b5f0a6514de4c88703066d14b677c8f0c8583027416083048a5329cc51445238c1217e2004ca4f0011146e2df8ae28a2f0d941af80c48a2b02bc06645139e0a07dc2108f111e4a05ba285cdd3063e3752271c53b09c5021e1c580870669055e64d8c9902ad13fe17d80c689fb031c3df82fa86e33a0c74c409181220dc227bce991d5911d602d847483173d142df8f4682df10b4161810307de05bc103818a89c714e457d44df88ca2d9c23044dd9a9a358a26ccaeb0d56294c1be44d791ae032226ac5390b4e14ca269caef0386032446b838a89a31834190410d8b160432259c705063512c64448878895f24bc4958afc81af035c06c80c4895b00c4016810089572ba42c8804306dd12a614e8b3f053d11be06b80d908dd129e127824d0885129603c8126890b181c24244a38496092422144a195c216440c284a103760772250cae10b22061418981dd093f06e40624081872a0df40538080893b12ec25c80c4892303141388490893728142688af0893305e40ca837a892305e40d9837a8917294c514434586862d6c1a24489952e0c8a243c60d090b18741914483947628ca240c35701b21122186c4bf06190956168825488ff0b741728afa88fb06142cd831d02ba11ee5ba850688f3226c43e83ae88ef0c441c14475806e03640da8366840b08145784473849e09340624471862a0e0a0c9c19306f511be26784cd018911b6570859b030a117e0ed8b4503b91176051839888af2ba418e859b06dd11365788a9513ee0c8a224c039037e0d9a222c7290635110e1b4836b018910f64fe89ff018d10e64fe843791b20e5a18fc31f15d110d65738881065110ce0cb852a8863027c07f442f9dea3c3a0c8cee71d7606421face911d490f967328e8087b7399473d43d99c7e39521ebc0051c510f4e7098e288597384c71742b985960ae21e8cd751b110f3e6ba8d8e85db0bb46af43cd9a92357a1e5cd491ac90afe15f8d3882d305a468a43c999f6345217cc1691a1d0b1667d8d0e831b06341f28ea6831b06341ed8e92831b06341ec8e7c831b06341eb8e66831b05dc1e98e5682ef057c17c8e4082bf00141628e2a800b00140af8177031a376a002c0051c29057e1e4815f07a236821e4c3c7079e362a1e3c3c5079a35da1e2c2ed07963582176c2ed0792352a176c2bf078e34ea15fc181078a34920c0c169030234420b4c17302d233f20e8cae7036e0bb45704033801e0034065805903a200ca158c92712620ac215ec8b1115d07d655787dc8007000c1fa4159800632240ac82bf194105ce0018173057a322a07ac0f503e90f9e1f381f487e303d41f8442d87ce0fc2215cf171e5510a678a8f2a884f3c5c79444219e2a3ca220fceef1e05106e7778f00882f3ac415b44159d123a7a209ce871d3d10467448e9c881f3a1c74e440d9cba39ca205ce351c95101e71b8e4a880b38dc7264403831e387a0a2cd95028910066cb814487ff35ac6c043fd9ada360a1fdcd411aa9002e0058d3087f3002c69743f5991205ca001c3f50006317a1facc5b18e905967bf816483173df40b2417f9efe3e0a0b7cf7d1f05035606a8d1882b7035468b400b81aa002c68d411782b633fa06ac3f502de062c0bf80d5022e33221fac15b1a050fce0ad8d0082cb3e040b241039ee6040a0facf6303e90fc67b081f486133d7c18443ef9eba0c2207acf3901e90f9e79b80f485a73cd416942c39e660b4a15dcf2f05750ade76182b683373b040cd420b9d7e082c1618ecc8417082c76d43e59d1e0f6e73c83d99cc60f5e72983d39c7a0be671382c5800a38420c7cde1031d06266ef8188830737740c142b99bb205da002c18d058a00146eb82b91bcd) (q (ReplayFast.packedGroup 6 0x125406984628ddf125406984668dc31c943704639818e18e41cb46ed8d3a251c23346eb82fa05c22e4caeb0b6a0d8c19c428b85560a2a0b9c6e702e61722373cc5701b63162372cd4f1ac61b1a371c5bf1c6109e65bb82788b07213c42880c682e705cc001858319091b86444816c83e72bac15881f28dbf06f40df81ae8dbb06ec0dc81ae8db72bc4263863a8db32b9c44183188daf2b9c42983188dab05ac6bc8d8c86ef05ec284402f873200bc1bb46d3832e0f020b5c20b02d5052610581488573082c15c4175841605d2200c20b08010516105814482bf082c0af43d784160f5a0bbc20b02ed1b4630d81850a0e2dd4284454f8b56153a367c0df00ae0d9a0e4caf1127a0722366c2ff1ced09fe30d827e8d5708fc503849b0a110e7e57186ab073d1b2e68e884b1a3d0a5657186b5113e0a52364ce39126238ea363c21f1af11b1639e873b0b411816302810a8a6f14dc26946c390fa222c57e43ad8d5620ac1d640ab81562bb2015c02b0ccd041604e81048c4303a41b740ab8c4202aa32dc09d0cb518d6576898d0c691b064ff82168c3b066430e42ad855a0a9c57d46bf802a00440d746bd815e19aa35dc87b11320ca235cc85710b2031a35bcaeb0b76017419c46b38272199a358c5bb03991ab6578869d0661082e6cd82d91b31035610580d50d52344a06ac0d51a551aa668e8d1f1a162d3468444cb8482132c2d946a781460b4413f86a5969e09f22e7cae11102173a0e6c62b039903e602180f88cd31ca439680c68cbb00ac32e86690199089667b83c915c2349c69482251a120b12351ce951d2e0bfc73b83da8d43294c519469f95c2209c3e6833e865f0cbc577469d92a22bba31ac8cb0a2516e603086348a7f1ac4357833887fb0ff46ad8d668a1723f4515441f8c3e2a5431d441b8e521cb4093419d8272199a0c8c19d03210ade15b819083070adc20d416b82d6060a0adc15b1a55082e06a8d2c832316e420f418f8b723bfa0c6c20b1d223aaa0a4c1910a16052429f818c83130624285818f1c411a6e0c48e1c8b7f062470d420b841616fa0cdceaf0335046e022811a8b7b18c4572451b8b7a2bac52b851a8caf01c432b455580e62804030831f072d0d7e1af83dd0aa91176576861b08b901ee464807a8d332b9431885b08aa7162411f82a88873253421c444590a21bbc22244998366126223cc47915cd11261ae844885d718ac175436186c2154a2b0c0570ac100264f18008868b0d1457443c987e60f22098c0af02611a5e46489708d2b23f447d80c68d272a64192469190a60c8a347c54b0b411a3654a8af08aa713242a9468b9d5a066a344c631064d072e5788a03039508f635a823c8d0f00e40804685824e0cc2341c9f7152a0c9a340c04506dd19fe49b8af085f71f2417d467d877e0d1a1cfc82b073d19ee02c81328987130c26280c48cf31254235467782622c5c0994675833a106a339c2ab0bf9158606881b50ac119c632a82a315f519be0c082bf0442089468446598cb22bbc17f8aec8cdb2724576466b82622c6409a46698046009c1414667813a03fa332ce950cc716fc754820a8cc305b4083825f015e2b92254cae5055602bc25442379a3a08dc68f465f89522b9232ec02f007a0a0a015c02b00620a0a2a5c82b0a95196e15585148c7f02cc31f46599d161094746433b95420cea27bc4f703350a8e71c82a31c75195e13b88c9072d195671d8e3907aa2ba2329ce3916da38ea1fac3f5032119464a58aee8c9f05b4083829e8c9727244e0464795ce05845c9832886b70d6c574415589c60552320cd631af1172663785c88473276c57741e58472079457d45158272145231fc0cd05562b9231ec3df0c1a17e231dcaf10c5609141d84639928a2524063463780720dba31ac6b30d2e01e2319c2d903bf077c57345af9ade16bc6b840cf819e0344062462d9d323c947568f11033618a62dc8efc8c4f065c29746218de6032230ec5ad0a5518562d685328c271cd439980c68c072b9c39a86028c170294080460395ce22041c8407b863e01ec57445fd95ca0a84592829c8bef098c1c545f585a209fa2f9c17d0a1117c646d852a8bdf2b9c4298881063117b616c827e8bbf236c29a45db85c604b22ecc12f004a04aa0ecc73503b1175e7118e451c1e0f4a2e9c0fb005603f209fcae9063a16241b7413d827a04fc57d45cf95c21f3c51d833c8b9b16240ae457b9e0a108421681031e223c9416183ef040e15ea2e5c7c50f8e182403d432f91ba0cbc57545c982e60e0a2e3c6090a9917160cf846083bf1cc40ef455b95da2a642af451395da156c1c2441795ce1c9418c41178a7e342c5718ae119ee089408b8d131a4d062e0c5851282df062c0b743e783160f9a0ceceb5082d06460ce8eb503210aee0c582ba84173ad410543f38a7e0fca15cc50b0571001629f850b0292001471741838a16060a1e3c53f02920f1c6c741898a160622201c50b0805056e29f815a8b8714fc08b4169829214fc0b440d58a7e03520afc53f0a1605240af43d7829214fc28583d685db14fc0a482ec878b14fc0a483c482ef052429f850b02ee395217cc1490a7e0be22e0c1490a7e0f1c6c442bf8a7e052415f41818a7e05240c041738a7e05240b940038a7e052400143fb80160fea216c18b085903d60c580f487e3062c1f842d38316) (ReplayFast.packedGroup 6 0x62a3a5c49b096e05422ccc7330d2901460288afa85bb103c74182dc85b7166430082db02151c360d9870c8e83220c24b83908dcf1b9c15c45ff836617fa095c2e302551b1e3638ae48e7b063c788473b9c7224ac71d46e78a3a0f42337ce0f15d22bac712830103d5194e71c8e3b0d9219ba2ebc7530ca6175a355ce2d0ad51a7e572821f1af10776570804303b91a4620a82dd9d3219d434586290af5044e57282dd022519f66c881748c5b2ba4021836e8c47349c3a745cb945a2ea451445a9896e10222b6c35b06dd15ae72187528acf0b14110424b8492092c062455d969e0a6a0b7ce47081e1d3433a8e6d08423a0c0b7454f85022cdc14145478442353a2a2c6ab1459147611083cc86130aec103c309040d146670c8e2c89b30f3437f44d79c861d4c73444cb9a3a347c07384ca82df18b40b744d19cfe19921fccd8d02d50e761108d4f1ac50ac616183f884032bc435c81c883e7151c09ecae9069a19f2076c5450ea502ae16f829a811315b404484ab15c1022604485ad15c62b9c2b68aef073a12ac0558ae5113e041c2ae82e90ace135c076804506dd03b6122856b0aba172c31585ab15d6276c47985ad15c616a42d185670a3628ec24181f3040203b4158813d0a9e017c069843f041d0eb6575893109b102ae2d58aeb15de0e744ed88f30b5a02ac2ae856d0a3614721cec56b0ada157404480d309a20924572862b032e0aac2fe41f3904e1f341a0408995de16ac575808911e61464311408995ce2bc42d58aeb0ace157428d8089020e14645138a230e76113426b40898156034c5738af10b562bac28d8089144e288c39d81e305b20672044c56d0aba02ac1b7804501a612ac2d68ae30a3607cc413839d01120e6c16c86b283e7146c2d685ab15d62b8c1d6856d0ad6034c23182630aba0ba457781f28c47146c2d58aeb11e6276c2d680ab0aba15b428ec2e909560dbc02280d315d60eb457181f3033a209c16c839d01120e6a28cc1070aba2bc42b3851b0906135e572850d0a321474155874a890727dc24141f395d6039c26b81f2875b0eb4571460580ae034422445ff849a1c32019c039006517ce01c83668b970b5c30245b98c1217ca268cae906de00e40d844458cd2085a118c7050889085e44f82f1173205b2109c3011c19080631185ff074d07ae1e9820a82a32bc454c8690823304e410740ab82322bc42b3856b01560fb4076862b15c902ae2b5856d0ade159c2ae80ab0ab22b8a055c11915e202ac1228ae4815702ac2b581190ace1574373841f15c902ae08c8af10156091457240ab8ad6046457385670aba1344373873d15c2146c10087210e3a09dc51d8a3304260abc34f8aef015616ac3a081eb15d61f1403041198e7a2b8457388890ace157457285b904022b9c0a8851b0e7a2b842d58aeb0b5a2b8c2db8ae90e3a22243908a3b152a120c478876500c2142411882170b9604622dcc50d0a32147415585fd048e078c083829b015d04664008118846b2b9c429839084031cf4570820115ce22241c8885d048e08d42b3855d0a3616ac2d68aeb15c601842dc81270906143428c866086f705f41bd47658a36289c511873b15cd1d8e71c84af1c751a7e5708a3b0d3d14de57789e50a6d16e603485b88dcf2bc430486e7074d0806572856b0ace08023b0c24707211d5e684875715c51d7e13088c9092d15167128aeb15d2383c18085448eaf0be43ab475d9392118a21bc8c9086d1d6616983f88eaf08842b8857e82ef24cc0bb40ab8c6a02aa265c835107603220bcc17909951d56318862b064d0b266b782c91ae11c4634a89df1381134657883df09a11c3e07380c88a13289c19143d7830a14221c0c3d70415068657581a117120e02373c5190a2119be49380c887df0fbc10345fb95e217ec31183a68b3f17ec3008afa8a13187c54a85088aff167c373866e82931c3c373859f029115ee388857a87b3167c373857e83171c440c5416f8e2205ba105c70f07b100162cf86e7041600121e3c6e70b3e0f1a206c70f08190836387820c82d31b9c0b443d78dce167c1eb42ed8dce167c17643c58dce167c1e242f98dce0be22e0c6e70b3e170215fc6e70b3e0afa0c0c6e70301000e37380028443167c11043fb8b3e0fea005c59f001635046ab41038e22040a103c711040d1d4e3878e588ea3167c69f474f8b3e34f23a6c70f1cb51d2e057829a8e93187c30483228e7b15b4255473b90b621740308a3282ef23cc0bb446988c22cbc2344739848e0c62367c17b06f500ee01d86ce88130614304850882870b7c0a1813082ef2724392840882bf167c38786e702be0f64389817687f31c441f883f88e6f126c2ac472f843e3562395c24515c91c9e51d8a2a8e472a540518aec8e3f2bc449e844c879f0f3c0b5471595c2010c38a471795e22a5c348471595c205ec0eec59b03b90d56574859b06a909fe0c2827e8e27388c3298e248e233db42de8f6e8e1f393c3878e4f15de24ec728470f95da0f8c72842f79ad20bda386c17b0325167e69982471a690e8e5728d5b1ace167a123c24715c909e65788279074514362888b3d0a191c2e15583048e130c1408382d9075d1c1e083816c8e0718a4788449f8376127a37fc3d105711bf618e83468a0f0c7428346fb9a8a087c6a686408df3061437ac2d1050d1bce49b8aee8de3)))) (q (q (ReplayFast.packedGroup 6 0x8601080d303e62b92033c89f0961008625a8ae503320b94074810b0042091c03386310c2a044c29d813d0b122ba2033c79715e20084123810b096a2b94577893705ca03a4033858915d1019e1d9850d0a760b04033813c8043054c5728161113e041c3cb8af1096a2bbc37585b5004218c41db832b09ea090c150402195ca054c3cb8af10f1a22240b0889f096a2bbc49b844d04a6041c08582e501d20cc408a841f0a1a023c074879715e212d45728aef126e0c940a9849502c2113444f841f0a1a0cc412981070b6a008402e8a2715de17244f284b300d214fc252804506dd023e0e7873700b6197404e827106c211440aa80fe804306fc0cc84b50dd6147c19580d704e213d4010808e883f162457442c189c60b34160410b8b0e191416b810a82a712d40a94291830a17d20a9c0db02a62b940f9c49500ba0b8c2ec415381d2054c0f982470f2e2bc439681ef00022b9437585b515d216243c882e90b02031432280970ee20b3420f41f395ca1e5c5788aef126e2e542da841b03c60a3c3a482d9076e0cac574865d0f2209c20a9c72d0f2e2bc40748ae90b120ba40a9824703de2b9400082ab0f26025c18282cd05ae1dc20a9cae901d21c642c482e9077a1ca439680db0f2e2bc43c682d915ca2bbc49b82e50522143429d866702a61eb432281f28ee32b941de82e503320efc3128770883f0c14155429195e2107c146c43d064505560a98154811f06640df83610f2609c404b808f060a0a3414882d48f7f05f412847bd82fa03123cbc4bd0b6a19343cb85810b122ba23ddc05d0ed204ba275c4eb04a11ee677c81588f2f12f432686df0c121e5c2a68ae48f1322243c440d181a20d9a3dbc323064e091c34c41a383460a623dac1ef06451ece168869e8f63083420747a981ae1182064c5410d960322010c021053104262e181090c4605cc3d48d128bdb0b642f641d58c4a0752190c24b06411ebe38c8c6e8f5b0efc135834681d30d8c07447ab95e2214c0e447a99a1608a4637465d85561972375c2410dd51e9e06282710dd51c2644484e88e0b066430a44f58f26031402d81ce89d3125c1c840e995ca1c1425a84e915e21e3c2748af115d20c4c572879103322bbc49b82710dd6031438483130f2209c437580c5012e16d4172819915de24dc30f80ad05560c1412882d9059a0b5c27a878d0f4e1854533832f0c4a08741df899301d20d12384c7a90c2a1d5404b841b015a0aac38481a48f5313d42778251055503a607480cc8ee314bc08984e28d272bc442986928e0b0b8c02e80d3092a1dc22f6c6a50bd91a0e06b846689672bbc49b812708361c142598961066d0ece3418af085cb18bc17283b28f4f066429847a591121c641d747a3946e28ca3cdc2e3039d056678281f702b11e4e0df879289332b94171879a8493092424c47a182120c1c311479f8d2a270232ec09d0cb91e7616c888901f518fe5778335043a264c31f479b95ca18ac0cc82988b632b9431585b08f3322042c183908f2f091457246419a9a19041fc41098792188c08486b886f706f4124819506f51af609c86bc85432b940cc82a105551e56056825e89d312f432683630b6a1e5436f84e90b011e56572864d048a18242a644e995ca16d427482ea8f2706f4062479180b612023c7c85311021e3217dcaa50f920bec37b8883021e069c1504131827204c23c6c391172a0ca21dcc58d07711e2e44187898e4a0e42355cd7902e9185e24d8a2881fb010c07e458b9c8e10322a2c545145105965758e2506021aaa05ac2d10169042e30b810a8207040c0b24223866e2e7c1114409849a1b4a028cae100a212f42c584088c7b091431e46799ab605aa2b6c0d30cf106e634d8e3082f33a5c0cd4089837205e2028c0890ad9012e02580508f0f2ba41ab84aa8f0b036c359478193b627023bccae710a6220c20b443793f210da3bbc00305891dd6723874e8ecf39d41ed46c9835e051a34fc04301f515b65748ae10086146c2e5859b0ad916be2b587530d920f4c2d786fe879735146a683cb0d3d1d367428e988c7712dc304863a8857214c2db86d884df2b9431582450c7609bc2fe44039a8a0f1437f872f0b8106a6572803b018a093c0d444018c1a18ea158c0af04bd06a657282e30351063e0c78f1103ee3c9421582b083e327240f84189880206220a2c145031105fe0a284028207040c0bf440d8e9a10323a8c74d1cdd1d3e3a68e6c82b7056c3a840d581aa1d420bacd9302e91ae6694874e888b111457344fd8d7213f2372c2470721099e16c82668caf1d9c5734217842e2b9a21bc935086d18de31b8ae880db01b432b455580e215522ffc4b5036e162c2ac44b9898a17fa16dc64305b500ce06880328237061c08d435f89720d7a1e8c6e515c90ae61e882b886eb264c1ba43bb812e0eea190c60906411dce74c8e751d051dc609c812e8edf0b641c8403b86b200ea071c09b01c51db6126824f0b1906d60da81b3018917062e082b88ebb0d343778b710de100ee0da803a89870fac26140278532009c15041f183e21d72261c1af098617fa3b5c3df08cd1b966ad86e4878f39d473f416b878e05aa38dc22107950f46176821f07a11c464e4871b0e21045e08b874e844b08943a747539c8a1d4a134c26906511da608383288ecf1c6410b476595e2049c0a8418b8c52) (ReplayFast.packedGroup 6 0x23f40f783308733067c1cc44bf8d922bc2259c8f3091512063e58af088af12cc74641dd95c206140ee423d847a2b8a1cac5890ae50d1e2c4855885cb08fc2c48a2e84af187c303833284672ba40218456845b3bc4314422595da183c211837884432b940cc82d4841705f42d941ab898e1f320d0caef1cea0bfc73f8e991d2a1a2c33182b702a905ae1168ae6808315ac2d78e3a802f2ba43eb8ae308da2ba412082430082031418987d715c62b9c00b8aed00422bac4f08731127a1e1c67a825715d20b942c48241048606ac02080c506260d1c1868e0f1b0a087c3eb8d0b02b6002c57387311ab60ffc0bf8ae3002e2bb40108aeb1c46091c0b0889b114a24f472f8ef1048a3d644d789c71392270c63781730fb20b1433e85bf1c62101410681a115322a2c4ac8225095e08dc74683f91c76088470b8e4702d638b43a783d30ad610441058e6907ca1a8c7428e9b0336060c3148f0503ee10847888e75046506865758247064a16f4577861d15520cbc25782f50341095e47989c084673c941ed8759031a1ee2020c7d715c62ba42408056802f2ba417285890fae2b8c120824303562b9c3988247063a005c49e8161020e18dc5748241048606ac30d80c5061a067c2e6847104ae0cbc19d84250466087200bc01704822ba412181ab0fae2b8c172849b0b9a095c02042338b7a066401440418c362ba42c4813f072a006439784530e6d005e57482e50fae2b8c1228247002e12fc2e682570e5e010435685bd0c39005e57387310fae2b8c12182710f262ba41238161020e090412181ab027e005c11942e5848a091c4fb82e515da090c12086fb018a27dc5748245048e067c57789470666121c54a839901451bee3eb879a844b08946ad86fa8fb3342c0ad82251aa60e8a3ebc24705dd1e6e57181bf00ae1e6a2d1c5a30a7214c20f4c8ef03d11f5625b84e30a1d1f4e49b8aee8fa309141284025804a00c414d470f8a821c3a3e7c2470f1915164798a530a89080647d88fd040107a60f48aea828f091c42981468f9727dc3e5422384462bba274c4e915cd1f362c8834f0ae51f2e54b83328f8f049c57847c386ae03a2367c0c5061a1b3a3e0caf10c0e12dc047429d81660a72104c8f304111ade34c83348abb009432f43c381a615e21cacae915da0c740cf802e8533157414c407995d20e54491807907861ada2f4c2470bd116be2b585af124e38e23ddc6630ecf1d9c74b45e98bd20cc221bc8f1086d1546008800f00be0c5c2a847b580422b822b6c3df0ad9086e171805d04350f4609c83d08aff2ba41ab813e89b305cc26c42818c360a021ecc3d90afe2b823d6c51b0b5628a2388c31f06dd056e0ad8d1d01aa170c67b8cf51696347a17dc84f05f509be1378af08c7b24cc38845c7848a171a18dc4c70c790afe15f831a88a30afc228432186422bc2384c70915cd1e6e3cd8ae28f1f1e3c57340678e32019a3c4c78915cd1e963d28ae68f171e2c573437b899e0dea3c2c7250f0910ae2158ae68803100457845c18a362962199caf106662e9c19144758b822b9a1a5ca8515e10c2e1a5830a86cb0d9423a478d8f1a2b9a1ddc243077518ee31d8af0846324e411847a795ca09c414547a1896e0baa283c1070531071630f8a99038a2bb45ba850683173bc40c540fb808a03ea35dc6bb15cd1c5e4fb87168f332b94158445f88be2b823cbc19b1d2a3a5c17f8e6107b50e661cc8aec8f231e6457347578d46066a26cc75709b1053e2a5814e8ee31ed4578472f95da0c7411346278c4e2ba236ccae710a61b6229acf211eb21d62298c535168614c2396c3630ddd1ca625e810c8dfb00b4011829a805300f4014829a84ff061430d86a504fd18f6326862b0c7906de0db8ae08dd7214c54b83328d032b84444868106791ade02283428c4f1a7449b86268c632bb418e845c8c4f2bb418e845c87330c441cc45f5892a01742ec4431827210c204ccaed01320e62140c0a10501172657388830b061e32152c03d00520a922e0c16d173205820edcae105a2061405a8b4503b508465a282108b6b28ec570804315d10d2657585bb00ba0d2435b458781ae165406243cb93ee1c9a112c3cb04490abe5708889055d0a2e1458ae485cb2a54172456795d2162437e430b86560c2a2a7ce85082a19d4210842d02060fbc1618f251e2218a4345853f878e3a6a27ac2e315c913666848ae315c233d41878566896726644ce8afc896318ac31344a595ce214c21a445186360fe20f4c9db03d1107e01a868688330b8c35e440380be0e521e8c09f0b4d0f3e44c88a10295054e5208152811f023c578434996c20d221e5c3f315c6342c68987a0878b0b64123839086770c7420c4337869a2ba218dc17307e6344c31183d085cb2bc449e83228583214418d42a1947628aa146c0b3066d04ae6ad85c0816302c4095428584e20a12129cc8507060be20f9c30d0f4d074e12388530a9d02d605a8ae0806f2b841688036839f24dc57740f981460b4407c418f98de32141c1840282d735145728d5b043e13620aacf05031d054e4e3833a822b0914572411382e60fcc6898623058a08841e58d45078a05ac39783ce81d3127c2c8858080430d8c010408f8c56074a010c79715e20084440823501b61e5c57880210f1e1e5c578802110a6220424a87bb027101a65788a950519)) (q (ReplayFast.packedGroup 6 0x36c572841880271cc442d885d0e6a049c06d8ae502ce2bac0098d090831004e3928c6f0e6239d46c288531a8a32143f480d50fca19f442d885d0e6a049c0b38e2515ca087c6ad87e10fee35346b186d503720fec1ff818906e62bac34a83830c2600040ec80db048e3cb4181800d00260eec06e81af08a62bb472f8f5905fe08342078ae901da0c04113867915c233d474182a1061e0e040c54303824e059c575849515ca0aac18187550c3e09441c3805902fa03121c3c20f02710c0e57282ab092a17f409c8197015e031406fc0df0cf50bce29385250ce501be037807110ba1c22175c10702d90afe25a850c854f0d345744293848e041c0b0417382e6188c35c86a905890a1672f8aed1cd23a1420a81a0825f0d640d7858d077504b60968ae280cf0d640d785c680c718ec574859b15c2162451d850109da13ec26d89f7145e1f8c28d8aeb0a620cac03180450072173c155827104a1018e574859b15c216243f18aeb09b613b44fb8a3b145e146c2988aef06561c9c19b8345070e019c03185e30bca12c4341850b137e251c47d879100a5018e0338ae90b362b842c487e315d6136c27689f7147628bc28d8531066e0d141c4838715de0cac2cb850109f6018c2de80550c4a1bac1df82a7059a09443e6828480c714cc0cc819715c6035c37681b300a604e4123829300c604ba142c2470665019e574859b15c216243f18aeb09b613b44fb8a3b145e146c2988337068a0e1c19587270b2e140427d806705d616f4312862f057e1bac1df8463054e0b3406c828485d72ba42c489f70b362b8451d8a2f0a361c9c3f18aeb066e0d1426d84ed0a620e1c1958533032e035c231850b11f607bc09c87890af1019e2cd8ae10b121f8c57584db09da14c41c4838706560cdc27d862b05d612c43958ae301ae0b8423180cb11f607bc09c86cf00c7019c2bc405393ee014c27d850104a20aaa029c05300c6141412882aa80c7014c574834d0c5a0dbc570865d05560b640708a3b0335014e574834d00a6140c3ee8b3d0c22138427984d905d216f401c83bd0a5e065c14382cd06060efc17980630f2a03123fdcaeb15c617d23fcc21f0fd915a631183070005132628e830707990996264832b0ad1042600181091909093612682648fef000c2b886228feb0fcc1d142b385be0acc3f9c0af053d183631582450c191fc6162851c8fdb356428e47679ac61aaa3a8c35b11e611a2001c0030c461ae435487768e9f1fa468986b90e6e33dc3bb472f87f61cba38bc3d907e60ff41d187ec82d31fa40b446a39c921d3a34dce490ea11036724840c8cf3391c3a844058d3610122dfc69b1c6515ce2df84048aa316fc71941759af605d21fccd7b07f1056e0ad8d508a3f056c6a9400b82b6002a06ac0d51aa10fce06a8d5287b3035400543cd87b20f321e4c3d91a9d05ce0b983c886a305cc1f9400380060f220ffc6a3018d07ee0ff81fa868f12d41a342bf8ae62bc20fac3590aa1022e15f8678808f200c05b808b0b820d440fa8a5a807f011c01f851f0a211bae3758af08417090410545af93ee16ba2e3c4b70b8d06ce38b8af0832b06cc0ca4235846a2b9a06ec0dd0ecd17a624d85e88f5f1ebc6424515805214523f7ce0f02fd1cbe1fe872e8fdb19f40a2472f8e5e05123f5c1cb1402184a1ffcae51ab6087c1ff423d847a2b8a3f4c00307e51f9e576819f0c611f8e4fb820282ff36140bf87e315ce03540ad85c307e6342c67b800302e63214637889f0e3222240b647e595ca356c10f860e8fc7356c572800b043e0ffa3f0cc85070605a23efcaed07be18c23eec61f0c120d2a3edc695146506de01081b68fb324dc57743c185b21e320cac19507811ed62c980c4846b220411a476787c2038a058c49501611d4e1a6876a8d9f083c57245b986ae118a086c10d0f69131626285b88bcf2ba418e86368bc3119c2f184628baf17842f384608163017405840e9893e1b3a028cae100a203a219ec2450a450806513820084232b8c2dd81990fae0b8c02e821083370114021833c819f033c09c809f0d0d062e73a8aef1de239ac73f8e9b0306062c0cd85d705fe3a522ebce6107ca1d9a0e4caf1024e07220b2c1650bae15aa336c69d15e1023e5788609096e0914047465191e619441ef866d13811836306864d098e17e21e9c56b0ea61c4c1e947d795c601742dd85da8ab72bb449b855a8d630cac35847cd8c3e2a5c391827c84532b9c114802115c5089e04b87b281372bb404d82268f730d5c32685808d27326c64c814089332bc449b869282432b9428d8a5315c60b8c24c8199024204b6108812c86e7389457584050816084c2df402d807a00b41b9426595ca18ac13241a38b7a068a08bcae711122b94441811715c21be208bc745048e2b9c0b587b9022d1f2e1a686f08f73227c323475993ee0aa2082c13902091cde5718d09061e1c3a397c3a30cf9136627d850306dd115e26c83cc880f115c7454249899e0922202c405080e1c4c71842c582e60b122edcae30332176a0b7c5bf081638c4106816e8d8f1b1c1fc464b9266192a0fdc1fb0bb11c3e68986228de71bcc3aa46fb95d20d7431b46c995da24cc10c439594a623cc516434f869e0e52351c8d5118e18e2307cd671af9055615b866502a908f6529823c8b671b2c38745af947628ba2b9c9bb11f6) (q (ReplayFast.packedGroup 6 0x39d47418f590cb21a420acc0c5093a05f40ae40f595c6015c00c85da8153214c572821f1b0a356c6a2802b0e3232140318cf5000635346b186d50fd203543f2867d1c1e385c2df8ae107f60ffc0c4857310b6125c4a685b700263a8406d824715da397c17f820d01ea1f8c1508a9511922bac71280ed06b618d43798513092a38b434d8e691322104474280a9095207c40c58ae281eb214c6a2802b0e3232143f480d50fca0fec1ff8d850cfa062470785731cbe083457682ff15ca087c6ad806319ea000c6a68d630daa385c2df885b0b6e004c75080db10ba091c7968ef103ee03d40b38ae309ea066473a840f0cea17d47118e2d0d463a0c74c868b0c5215ec7ac862b05a903d60fb8ef10fd203543f283fb07fe19f40c48e0f0ae6397c1068f0515ca087c6ad80031a9a358c36a8e170b7e3cb471280ed1c5a1a6c73484111d0a19d474c84210d1618a47888f25058603d408182070576056477c86631d2a39d473f418b84c2152c3624087861e1ddc28e406390a62b941238063030a0aac140406380c63894707885315ca087c6c28d5b1a8a00ac38c8c85048e036c009885b092e0004574818b15d62b9405880868317024c6a68d630daa385c71687e901aa1f9433e86e301da1a6c575830107f60ffc0c485730b16125419b8ea115da397c17f8e6908223a142f080a99e5a3d640d0408795d61254572803b03320d24179849080c7018c015885b092e16dc42e80610552284421c406395d2216c0158497129a00042db8ae510ba091c2cd818500c6059c46c8ae30aaa13d401d8195033206a436880c515da068c04383d70fba11ea043c3270332068a031cae915d60c044298d4500561c6464287e901aa1f941fd83ff1b0a19f40c48e0f0ae63894371858b00260d3424a859b1de2216c24b894d1d42036c57282470cb20aac0318aed1cbe1dd40c58f5903e229bc30485a90152074a031c2ab030a0a02029ccf5079900ae0158383190a214c6a28c6f06a203543f283fb07fe361433e81891c1e15cc57480131d42036c572821f1ab6217442d82471e5a07dc0298ef1010e018c06d81da80c72b8467a8173079a353437f8d630daa385c2df82cb081a059434d806305c639d474182031eb216c415540639e5a2b8c6848167061e29e40af8062844f2ba416880430ba5080e20a867503ee3cb42bd86290cb213da031cf5900c5076e574804305a2174a0c5c4110cea07dc796857b0c521a2c74c8e751d05024e684874e810f07dc1c18d4518de0d4406a87e507f60ffc33e81891c1e15cc5748ea115ca087c6ad8aeb1c4a0c043ae86e30b163d640438cf505a2010c2e9408795d22bac1808173079a353437f8d630cde1b54076867900c739ac043405395d2004c06d885315ca217442d824713ee018c0498aeb069a12543e586ed00a5024e0b382a904062b8c2da81da810f3c142a7402b90a63614009886910d6036c42e885b0aae106c0c5829d048e2b946ad8ea11a8a31bc1a880d50fca19f45748e0f07f60ffc0c48573044e08fc4a6821f15c233d451d81731de235346b186d51c2e16fc0498f5914ea18ac25b860905561f44015817d05ae0b3409785e104c6021c04e894d11b21554310863e810f2bac0438493091a025427187ad0bbd024e707821f1a8a31bc0b98d4d1ac61b5470b894d15d23cb412a81f705fe25345748f2d1cea0a144a6830115d60aac030816713ca23641cb8ae312be258c0cc8092850b162c20786750af618a43458e991d0619e4076806102ce279446c839715c6257c4b181990556024a12ace5f041a0c0c71c8e3b0e260c047168aeb0d46059c49382851a1616cc12a81648607397c7078c6f02e635346b186d51c2e3cb43ba828501da15ac030816711b20b2c2a48d0b0dfe0b14116429d95d2010c16885d284ab0b14373422d8b661472049c0930eaa0a72113cc6f043e35147968aed1cc209541068ae119ea28ec0b98ef11a9a1f7c0fb8d631cea3d6432c86d5081e385c33a85bf0af618a43458e991d0607663ba86a303371c4c716418b83162ba402180db05a2174a0c5cae908360aa4575830110a63514637835101aa1f941fd83ff1b0a19f40c48e0f0ae63894371858b10d228ac1ad80131d422b9410f8d5b048e33d40b98d4d1ac61b54076867903162ba420d82a915d60c046c288531a8a31bc1a880d50fca19f47078e250dc62b9410f8d5b19ea05cc6a68d630daa03b433c83fb07fe06242b9858b03b221ac4348557129a1d545708a2b012a0d6c0098ea101b6091c79682ab010e3d64113819b01c2186c142422781b621ac0098ae910d2155c4a6841b14560d6c04a82a915d62b840ec8ae50eaa214c15580871eb20c046c28d4518de0d4406a87e50cfa383c71286e3043e356c67a81731a9a358c36a80ed0cf20fec1ff81890ae6162c17f84111d423cb41138e691cbe0c7473a836f1d063a6434582b70459062e5768e611cd23a1429f84150d160adc30d87df1eb2062c116cf2d00c607dc116857a844f3a147508f590341021e12385e114ea098c19a838b010e02cc3bd829d131a197c0878ae30a960ea20eccae910a62b9443480db048e187c15580e1033615e409c418b95d22bb415580e103360c741b74013848e216c0098ae315ca0b8c30981d903162bac4ed88d903320aac14580b30d6d062e0098ae30e62) (ReplayFast.packedGroup 6 0x91c013403b95de09b413b81a7036a2bbc1eb8277034e08c401d8ae504da086c38c824915d62ba41b282cb0972019a124caef086e23dc06341a780760d6c572819915de0f5c10d826d04ee02c4069856115d605dc14b8ae9082e0fac1f4849080772b94136827704362bbc1eb803b01621c640d389df0c95069e01d8ae5071e0d1a01dcaeb04ee2bbc136817715d22b941eb821b01a600ec12482f2818f1bdc4418aa515de0f5c2c180c707261f2408381a681630b2c1b280b1062d0e3e577821b07ae0b2c25c80d683b7041c013402383b612b42d380230cbd07362dd84b703990ac6334844508ea041c158838f06890d1e57783d704360d1c26f40b181a602c2136cae904362b940698aef07ae066431582450f6609b42fe44818dfa12b428a4417899a133c03342ed841a1042058c4cf01610b2e26686b084ef2bbc1eb8ae915da0f7c176421b82e22b841658277109e214434a821a85972bbc1eb82cb15d21d720a5c14b071909de44083910c0626fc39982770e4d0b2e0b88ae515d62b843f1863a845708ac41f82ca82e32bbc0b8864d07ad0246261809082e305c41eb8aee82e312f457285ad0f4205c420b86df09da156220bc245082d05c62d6862b0332129c1b58369082e06bc16e8170882f16b43d0862b09e617e2145c73101b61af2112c3bf013e089210dcae505c62bbc1eb862b03322b84440872713f227ec3098761004d03e639888a508e902b6056828a8083388c7168c6f15d62ba407c804084230d3423341fb886e172447b85ca836b08c420b863c816316ec24a86b1033202c410881fb036a086a074cae9063a1bea048cae1033211cc074809088f705443f58234845b08b437f44778b3e1f520cdc67903361a6a03bcae900ed11be06983d08873294c2e54417909e1e2a20ac3530086166c189836e87ff0d6c11942dd89ca13e20b2c1f71de23cb420283f7041a0b72092ce191c5a059203bcae100861c5406b85d280eb01d403b812487ef383c0ec43d795e2214c24043cd848e036c1c842c18e021ba41604067835e019a1aacae900860c741198b6106a90d261a48d62877712dc36f83b58b5a16243dc406780ce1ea21d4c1af0b8d0e261e98e68870f344c2b4438190a62bc205ccd5b01722b921a4c3c9060e151a1a3c365098505be3fa87170cfa05ba19dc3630c9a1ca218bc3170162031219cce610ee90cde2b5869a866b036c1c841fd806a07f2181c35308ed0a76572874113f60a7209ac08d0769009657280af004a04d20d3c1a7048a16c213cc76d04f10bee00e83c91ac50b2e165822a83b3385c0ec42f380ce06c2176caed063a181c01740b98a8e02e216ac5470e350b2e4208406857735343b342b1833216ec09642a18f1e2bc20ecc5bf03b10a7e5248a37145901067078c8519ea2b842b580411c7238ec34982ed124e16ca14ec24505f50a1605781390269098657282ab0d31096657282b0847308e4328425595c2031424f803684132b8c0db87d6837f162411f8a2a8377186c19d40f792822a5434b40f381e603dc18241a995ca356c10f86e683471ddc0cac89f1909050610f864081e30c3c2a38d8515ca356c05ccd63003b087c36a4019803a2b9c0dd8ae100322224392841715ca091c3158660803f06a457240198032065200ec1bf15c6007412a81df15ca068c1948107003e2bac35e401f819609540d18ae715e206fc57181bb15c21e241948aef072226c44db89bd0e662264450801d0032007c5748565024e08241a183310646096451b80b915522bb40a58afd095e03c40a08578834706fc5718af115ce095406581ef12a6007400d8019003e09841428aeb053a068c577429d803200742bc8138850b125457281df041e04e2130c13f15d9095657381bb15c2007400c82d91112174a127c2ff1cee39fa10bcae70e62085a103c107053d080e16c88810cb907c622a8ea083b700c42ae41d39c2e15420d4c38318de32146c28ae1061e33d46ad82b880a3014457441a391de27243928780832b04e41e1405195ca2bac0d487d900a2155446c8aee80a32b94315858906ae131c32680010fb2068c3dc8051098e162457281a30f7218ac3268001032a2bac263858903461ee447883570c9a294c241862b067a13140d7801906dd065657181950dbe11cc291405195c2014436e824f0a4506a618d8aec834716241ab856f06de00e400084730c56131c326860904160b820b8c00f08e605c20d0ce19059506561ae81bf068d062e2448af082bb2b94057828a82ab0d5c23441258ca62ba41808aea81eb162c0cd840c81db11bc2eb401380262bba054c1730e6e33da031c125067100ae18e83590c6d004e6c280db10a635141fd83ff15ca087c6ad885d10b63cb40098ea100561c642db8497190a00043f480d50fca19f40c48ae91c1e15cc0318ae119ea000c6a68d630daa385c2df80a901ea2ba400980a910a62b9410f8d851ab635140158719190a018c67a80031a9a358c36a87e901aa1f9433e8e0f1c2e16fc57083fb07fe06242b985b71d42036c79687e305422bac71280ed06b612541808e2d0d361dac233858b1cea3d64741841502aa2b941fb865a82ab3984734853f1cfe1a2c32c815481eb3bc40fb815d01ba01840b382a90aa628a428d815906b203d412c415d95d638940768495060238b434d87530b16))))) (q (q (q (ReplayFast.packedGroup 6 0x52e684814b15c506d630d847c82eb01d426541698d561fe40ba414b95c233d418787f080db01b473440f593ee03d20a3c2ab050101de7928076826f294c4fb88f3024b28ec51940f5947628ba063c6650cb1026e57683e1013501e6381807881530d4405440918d1639fc381866500f101fe28f83a280f33c9477c8f0d00ef07ec29a402b80562ba2036c12515d1019e059822280bb017409b40418326040a016cf2d058500a6576831d044900961ed818c80472bbc01280290046010439889df005a2bac0db802100ce008c014802d15d6008419d8ae080cf2bc44298ae5093216f4100819904ca192c1e08076805b00a45778041046200944ef8731004624cc033802500460104398802c80cf1eac24d8ae509322ba42de858906ae187419788f30eca28943578078805b12f4033802c808301b40118ae505c616b4014802515de24cc3a580d300821934048404195e21eac1008499076e2894197804080db008c014802115ca01fc57480230c9a2b941dd85c680cf091c4298af115ca1934315814700da0e9a016c1d1076a2ba2011c029004a2bbc0168ae903fa10540218ae5046224cc3a58067048e214c427870d15e218f406b862b0045019e0338029004a2bbc0da802c80cf019c0168ae903fa1054021859b0782117c0bd80d70ba5019e57281990052009457789330e9600b457481fd0086166c11889df0e62019c1238853109e1c3457886950f3e04bc16d862b06de271c1a2847501ea0ec40b484ef018e226c059823b15d60cbc14f814a80cf019c01641fd804a00b45728731033207f45708067005907f6123885315e218ac0ed847482d31cc42838474813f2bc45548498805b00b4069841915c900b6016802515d62bbc01480d302ee04e404e85a6805b00945708029005a2bbc499847b15e100b6012813915ca02bc17185a5087e111c2e3402995de027c25b8af110a600a45708aed15d208cc18e83590059027e012816910a61e2c0128aed00522b8404f845b0465027e014802515da2b8404f844f0465027e0148ae1013e2bb20b4caed08022b9204fc09f03fa169a014c23910a6009444081e304ae041c5728199004a2bbc11c894710a62bb42428ae9063a00a40b4862b0bd6093212bc8530c0608d43998126849b2bb404f82a506f109260b2810280d7000c183806a84732bc43ef8ae88443041c19441cd9df2073210dce0f0ae5063674a818c8417344c35c41fb8c52109a0e6c6291e25071e7428e9a838b3a0c20941bd87b20ff2005c00b07f906b61fd83fc834f3d64216419b9eb20fc20c9cf5907dd05c67ad842c82df3d6c1f841659eb60fba067c011019d010635e8040825b1c9411c406780ce2b9a090c6e115cd01be0378ae681f312d41a740f581f22b9a071c3dd060502c614c8ae4814f0acc5724099849a2b92046c4bb041500ee0b983c8804b02c457880250f1e11b4574402995da0c74578885304ae00ec2de809f00520de201dc6ad02d1009657480b115e22bbc01d893702a2072c046802500862b940cc80b115de00ec24c85bd05c6034c240408d9106280442984e880772ba4012803b15da0c742cd86d0805b2bb424d849d04ae0f8404c402595ca034c20c802515ca02c403f802d15d101fe2d684b505c6034c578885315de126449b8a99076e142417a832f008304c41428263080500b65768025096a2b940cc82e301a602c4578885315de0c74302858906ae027c0968131015e10ec313802d038e14f414d4025990a1fa467a80030fea2b846ad838315ca02c45788f5900762bbc6c282350cfa1c5c07a8ae501a6106402083dd01622b940cc803b05c62bbc03f84990b7a0094053407f9c1e2ba47118aeb1cea0f841ee8c850fd233d40018d850e2e1fd433e8af115c2220442981e3046a3cb46ad81f71e0a0e0c7ac8ea11de23984090807f0b6e1d0c19986ad0552154c5498a8d155628dc0e2818707360234203876302de112c07140f595da397c49b81510b6e01fc17f8ea11cea0592071c5e702b101fe6428cf5000631bc17d404180820a9c37740419b0a02c45788ae11102214c0f182351e5a2b9401d8f591de22bbc07a8499126e072c0a8874b0b6e01046858817101216f40cc82e301a600940718ae915c208d4171807f002a029a07ac63115d1009606980570049029e138826080ff2bac5298937063a0ee42c680c508e20cb41978061143e0dfc041814d04ea029c0f3807f0359010664287e919ea000c38b87f50cfa383c2b98e230dc6356c1c18c6f0792358c00e8e1701ea0bfc0fb8ea10082066c20886750af618a43458e991cea3a0a0b4caed063a095c017412d8ab206f42e241219cc2059432c40c7833214bc29d84d5077a11fc110409195c217fc1b58369012101b61f5862b096e1c1436f84e700d902c6572862b048a12a2036c4f10ab2064c221406b82d2188a033c8810f1900ee10d8aef07ae09dc136888315ca00ec5b8806704621c6432b81b500d60d6c1248aeb071e119c0b685bb0332041c09683a1039901ae57783d704362b9413682770076019c0da8b71033218ac0588aeb0b760e3c5748043069a119c035893500da12dc2f8406b8e322bbc11880c700d60ac2058c26d00ce1c640b88aef07ae086c13b888303f61b940904067843609dc1368ae515de0f5c315819901620b8c5758437053a) (ReplayFast.packedGroup 6 0x9e0488ae700462b8c57481c90eba2bac52983a715c2009c1ad812f0c2e07e414f8197147a019c1374027811e2ba40e4875d1c46383c6c28ae7004634246428359012633d43bb8ae315c20c3c17a867d0dc60e9c57782ff0122036c0e78d5b038e1fbc2b986430c9239d40958467091e098c00e888115d6294c1c1862b1e0a3a843f180ed094a17942e88ef1020e07dc33a8421004e2b9c57587e31de236140118d0906b2024c3bb8ae3061e0bd433e8ae9063a397c1fb83710d161c0c016831102060c24790852d018e0ae41d28c6e804f029c11f82e503f2053403e8083073e043c013406795ce22040118ae314a6214c3ec81e30a52041c57783cf00ce0262053c0a70a21073e573888100462b8c3ae8aeb14a618ac230846504f21d44097826315de214c3ec8a2d03c614a414f8a3d020e0f3c14680988123034c57481c906ae118404883a70c9a2bc457381cf02a210ac1134091874e07243268af115ce214c0118ae31e0a2ba41ab8ea10fde383c6848d8515c233d418788810f1e062c2e1870f1ab601fc6428ef10cfa0e0c37781cf003a07dc2b98aeb1c462bbc73a815103a6150c17f8a2108560bec0a68c6f0cea167415c81e503d60dc41658090874b1d1c2ad41c98392023a1d0c3a5075610ca134c13915ce034c134837f820e1af20e4c1c915ce008c571821710a604e4145cae915ce12540698269020e04c212bcae715c212942f781070515072657781c9074e081404741d7859e075c23b420595ce008c5718aeb02ee034c2598ae910a60b4c5008a0315c2184c021876f0ba507260478ae906ae2bbc573885315d21de4102804306fe0e9c0e4825702710dfe3b780d30ba5095e57588f315ce1cd439989db15d21644021893d1532008c57184ab06860ed418f83ad014a0dfc12b420595ce0e9c49e885315c217bc30187330eca19342e341c9840a072412387c0839307241d081c915ce220421a8319020e0a2a1d0c35515c108160e4820506aa2b82102cae7094a17bc083828a83932ba40e4820504660e84578876d0f810ed606d87250b4d081657481c9008615fa0e4cae700462b8c570888115d608140478ae715c20e9c42985ef0c061ccc30681c8840b12cc10b82d315e21f043158247079a08141948107088e04c2169cae705a617ba13ccaf104f211a21d3c63115d10e865758ae700462b8c42987790966280450180d30c260c6416c8430872f14641c7c2f70426135a136ce6107ee09b21c6c68b03ca0dc2112caed044a18c2136c20d0cea09b41514387827203f21bfc4fd024e23644788396827b18ac25b83b10bf62ba41a683bf0b2612fc25884e709de04f2160c26313b616e2041caef03861f64539812709a6088c04182c08327064c0fb802c8093012457d40fb85b203ea1bcc7b103b219d41b8868b05473c140fb804084930cdc0b78249054507a60f48aea86cb0114347408795c233d4043423d821e08f200ecd5b15ca071c00e432d8eee0d3a11dc0a91a122b8c17c823a85a71ccc39a8126849f32140498d0915c6094c11dc23b0ae20e720e3c0931a122b8c5708cf5061e1ddc1ce40cf8e9a093c0e340c9819e0322164c3710cb1095e0e18296839b073412b422d9c4606e418b406180c2120a03ac075059208b20cdc32d0852066c1698102818f397c0368e7f018d0b4e0c982d303ee3c82005c15b00150d8628f800a86b30cc428f434f85aa00743f683f884930dc411882ff04910d2e16582311cfe1e5a1a4c37105450d1e15b8164862f388c17d8e0f0a850c1e711851906750a8e33a868b0081095e18b81f700ed07966ad8ae5066e095c19d412b85f60c0c2a186550546079436a408b866e071409586751cc2108417f808a85ef06841c441fb85ee1b3418340418e0607ec020406d9c4601b2020c1a7005a010214aca5305290d1673a8e7e8677383c179412b866e135c0b782310255092673084d680132294004423780d60d220b8c993071905be73a830682d30b540b4412b8cea1a2c09541658e7a10a40b8810302ca07dc016408b86e205c4345808b020504ae38181fb02de00b412440cf932a08da045c703005a0592002c08b02563864002400f801e033a198c0930fd20e1a0cdcf2703350b4e79382d282df3c940b7402d9e4a00b2196cefb1e190c5e77c842e86133cb418441719e5a05c20d3cf2d034d0c4679683e6838b162c0e24307881a0712106c20d03890c0e2c5840e85f7103420742f7881a104201dc03b05ed0bd62a382f685e70f4c34d42cb8ad639aa163c2d907210b0e26484568403080457342b3882a2ba210dc18904350ac633e872f043506ae24f81aa84db09b434540a7814e138a153caf115122aa419342a5946a292c3ed403195ca02bc33580310349095e12b82b8853b2bc44a689fd06950a662dd83b6819308dc4cb80c8852f1c441c2426586220992035c06b0151062e57889f70fa6062a140c89915f909de57889f7066109b632c837084cb0f741b0425780ea16ca126c77503b201d426580b882eb0d440b983f300760bdc33e81d90eea05d4228423b8076358a11cc3e50f7508c61e381c6844b0f740ac419f833e11aa04dcaed063a026a108c19f08cd080642d8390819b067c10840ad95ca02b2050c0a1058e108c06641bb833e06ea0fec24702d50746330825900261da20dbc93715dd)) (q (ReplayFast.packedGroup 6 0x7e5728ae700462b8c574802716e200743e5821701a6007c3928475020e1af200fc02d00822b9c0118ae315d2009c5b8801d0f96085c64280d3092a0e0c57783df15da0bfc72f8e751a1231bc17c801f00fa0b6c35e814304d20b9c123813c80fb009c5748b71003a1f2c573802315c6085c4298268803f2b9c57487ef003a0c04712840b0f62008c6848ae3042e32141ac80931e0a383c6c28ae104ae007c1d180f1034219bc1c4867d03b20f941ed80cf02f206341a3402d95ce008c5718ae9004e2dc400e87cb042e034c1f483eb03562b840168121020e1af2016c02d01a61b6c139819c80832b94574802716e200743e588f315ce008c5718a53042e034c24a862b008218ac573802315c62ba40138b71003a1f2c10b80d3092a0fa4263813b005a03e400c814308e604f430083b08083185c09c80af01be04cc1d081ae805b2ba40138b7107d20fac00e81ab15c2034c041401d95de2b9c048802715e21a740d98f05005a00740118ae31a12361402080d315ce0244578801d00462b8c575802d07fe122c21583d080832bb403e820502a2072c6378ea1140202a4222807f0cfa0102048cae5004e0f7c1f680910c7601f600e8ae700462b8c574859b085601f40b1862c8123034c574801d0086174c168801c805b2b94573801d005a2bc4013869d01222bb40a8842b01a6089a048cae9003a010c2bf402d95d2009c00e85910dba00b4574801d008602d203ecaed153201f436c404d85b20882016caef004e00b4576893b15ce220400e804d15e20544429842b066a089a026c63b004e2dc4574835701a60134231801d0dba2b9c440804310a6078c2ee85eb020e1b4c0d780d1023e097a026caeb15d2009c5b880d30582007425e802d15da2b9c0118ae314a623cc096804d15d623cc573888115d20074021802315c6294c0138437026e04944fd862b0c261ce404c404d95d21644021835706860fa425e8b7107d61f0c02680d305b61b7409d8409035e07d41be83d503ae174a016cae9003a010c2bf401d95c200743c7863b15c9007657380231a1233d42e18ae315c20c3c387851f1c46009c3f78e0f1b0a32141c1877705ea19f42b986e30122027c578869d02a23c14169801d03ee3a842a1802d15de0244574858905fe39d4573809f15e2214c0488ae103163bc40118ae3004e1a740a882d31d4233d41c18d091ab60c3c5728c851b0a10ac63782b91c46383c2e1870f0a3e1ddc17a867d0dc600742a182f315d21fbc2b981fb0cea07dc78283710d161c0c03b852d018e0f741f0802b02b1027e04f863b15c9027e5738ae11102009c42981e3020e17ac2ee82588133113c26c83b08123383c6c28ae70046342467a85c315c62b84187870f0a3e32143bb82f50cfa2ba43f78573004e2bb41f1809103663bc400e809f15da388c7078d8515ce008c6848cf50b862b8c570830f0e1e147c642877705ea19f43718e6101222bc400e81d90fde15cc2a1816f1102214c0f188a10d76009c1f181b31de22bac52988f305a61de435087a30646007c51e8a8d05ee1d8c11881eb03060f9404c409f9d420f741f08e7504da1624074815881332bbc73a840706960f6c782818d03ee01e2048caed07be009a041c4a50f1e0dfa03ec7470abd019e0838258804f2b94573802315c60724574802715e2214c0338ae9039201f41a686ee80fb2b9c1d3802715e22a64429807d08360ccc577406785e2019c03ecae70122009c5788ae900fa008c5718aeb1c46020c67b83a71e0a07247508d091b0a32141c1835901320d6c0b18439085631bc01d867d008102665738023190a024c1c1808319ee01f41d3802715e22a6404888531e0a072475087ef1c1e34245718d8515de39d417f83d7066601fc778842b0cfa07dc1198c6f0ae61b8c72f8175011d01067118e0f0dc62b9c3f7857303ee31bc7788023070636145778e7505fe356c12786c7062e19d4020868b06e20fdc72f846e811f1ec41a4408383922ba40338e0f15ce2ba43f78d850122009c578802315c634243c78c85012601fc33e857310a60e9c0c581f700fa22040f188a11de20c3c78281c915d6388c52986e301060d6c0b18a2d085628f463782530172150c573802315c62bc442986bb1d422bbc73a809f0ec60922041ce0f15ce1fbc6c28091004e2bc40118ae31a121e3c642809300fe19f42b98853074e062c0fb8ef115323c140e48ea104662bbc73a8e5f05fe0ccc3d8842b0cea31bc02082530d1609341b8407d83922ba40338ae700463614048802715e22b843c78c8515c600747078d0919ea170c187870f00fe19f40e987ef0ae60e9c0fb83831e0a07247508e230a8600b2033c34d0ddd00b65738af110a6062c778878f190a2a646c28aef1cea0bfc1998317085619d4637838d0081009e013802d011e2ba40218ae701a6214c36c876f0ba500b657085ef011d009e047802715d21e3c570804315ce036c0118ae3113e214c19482d90e32174a013c0db004e00b4033808e805b009c57783a7005a023a033caef01220d6c5738ae903921d74575802315c6122c2cd812f087205ec267811d05b610ac1d387d91532010c315833d0c9211042e883770a1e04e418f836d01fa040416780a509c60dd41c2402d95d2010c06d8a990fb2166c316831f046604e401689930cb500b614b85130c15) (q (ReplayFast.packedGroup 6 0xd2045c29515c50036124800d011504460888aee81eb03d457841bb8c561bcc57841b78c561a220b2c0a5001a05920d9c237047506c62528af0835f1b5c57841ab871e01b2013c027060d069e1cb806c834708d4578404195d22b840208786833b028c0dd40e189b2038415541978e3207f2068ccf501a1064e02d8448831b342c57180231a8a056a088c11115e100260048af083170a64578417b84022bc20bcc1b715e105d61e58af082d31d64578401380262bc2037c06f15e1058e3f18af082ab16bc57841518bd22bc20a7c00d0c750536006840082871c8c578413d8d822bc209bc55515e104ce2db8af0825f079c578412795522bc2092ca0115e1048e5458af0822b2e9c578410f95562bc2086ca6715e103f642e8af0816b24f457840a993ee2bc2050ca8f15e102165018af080f7216c578406986a21fd43f280a901aa008c6a2401980322bba02fcae7034601f2028cae906ae007457082d10956010404b82430e15005657584950029012e3848c6e801b007404e8609001a2b9412282830555003616c800d15ce2b94122862b03a1006673a82ff09a1004632e8131020e02e2006c00d15c9003e0848d0915c6361457380d1069e321444f807c801b2b9c00683630c56131c326856d01a61254576810d15c604ac5708011003a0914304833d001e00640d78059041e04e200cc04d0555005609c820e8023003432687cb15d1003e57381df0405003606982ab06362bb4577800d003a0054122860904a2061457384c70c56193429183eb0d7e013406280cb00d2038402880110fb22bac007801915ce29cc2fe810f09fe1c740254019844602cc10383290c8e0b6407e400f95c62b9c4c8898d0a96003c433839b0e86012a007c98d1322003c08785fc8023004400ac2450c56131c3268ae10112148c35f83eb04a9004600a81970bde2b9c008864d15d20d5c0aa81b10baa032c0348245058e197200ac2450c5617f415540118c56091400881970bfa0aaa008c0110c9a0ea2008c2450c56131c32685230032003400e8ae700022bac5778ae90baa03641b580cb15c6091452985f300be07a40f782c70cb90036326800d002200541d4400d86f6193403d800d075101ee01182450b5a18ac263864d0f26110c2c0870505561824275402f8b7a18ac1d9400180022b92007c14f15c50006000873115cd00060178ae7003a000439a8609027212f43268ae7048e0aac02680af00f6193424a80df001d01ee034862b03c101a602881ee809712f43268ae90c120aac09c804d0af200e4007c62b05c10006017824700022b8c092400180d204ac57080db137e26f4017824715ce1cd4392886915de007457881ef00022bb409d82ab021626c409c80e70cb6020c2bc8993059a01140078aed11aa23142a48a6b0431003e2a582750736046c11f80e1016a1b2418f82bf15d214e41ab804b05d100060178ae7003a0aac39a8af103de0004392861b01ba0134062800f15d101a65738735005e2bc442d8aef10d21c9404289bf01b604ac21e81ff00d22b8c171802f15ce2bbc39a8af103de091c4de89b701b6098414e8a9515da1fec46c865b084a0e2a034cae10272039c1b2857880cf07bc578402f805e2ba2026c2410f7d00be0348aed063a04540338af115ca01a457680dd15ce1c9439a8733027626f406d8139086202bc32d800f083a0b34050826b044a013421e843f090e00ba034c0db022a019c5728ae70e6a1ccc09d84b5137a01a42c4810b02460b64166812f00f62b94573812305b2027406d87250b7a0c4c09c868704e2049c12c412f8a1a138c2478131024f041c194412395ce1e1208ac73115cd019e573807b0b7a1e1416c811500ce0ca207cc3e50ead0136218804d026100965768e5f05fe009203dc07b0c762b9203dc13315ce26f43998735025e049c03d80db024600642ee85eb0c9a2b9457482ab01f21fca093c3e9024501ee4de8ae70e661cd409784c7024e2a1c30f89bf026e0f7c2ee81af15de2bb4072861300a205f42d5807b0c7217c40cb8ae4826f092c263864d0a9a2b92099c9bd15ce1ccc39a812f06d6113c1b484590aea128c0998321150e187c2a68ae48267049c190412f8d0a2bc2096c01d09b21972095cae905a2034c0218104824b0aac17180af0349005e00b8af0824719342e38ae4823f32141c1806a823b0c1413e861f048e0c92088c9370a6d040e4a38af082030c3c57140fd95d200e42e940f995ce00cc01c85f315d6044409183c3025a118a053cae5043e356c6a287e901aa1f9405340f187460ac2030caf1152a0184241885d12861422076cae91c1e0c040bf840a81a3000c5718d09061e0cb2063c68b1cfe0adc33280a481730b640f140b58c3e2a6413d40a780060aea052c73d0852069c0c98102813f2bb418a845c813335143f480d501260e8c6848ae315c233d4187877702d101fe0b984dd073a351403f82c48123034c082408780423422032c0a900ca024a041c09d027203fa03fc0231a1101f6162877700cb31bc3d28c84809f028c16b86190505008e0118ae68093013c032804880832b841688043094100b614986bc804f146419b821305e5007e684808715c50076572801d15ce007c0138af10d3a214c0118ae3005a2b841aa8aed02a2072c500844502720a2a016cae710a6007444083350105) (ReplayFast.packedGroup 6 0x2bb473a83df1d423bc47308659008a1374355857306f2361436a404595ca170c39b819909ea057201ecaed07ba027a00bc7df15d1005604d8ae9002a19b43184015802e2b8c576802315d22b9400a80d9007a186c576403d863a1f9c2c2804d00790056576861b018e2ba400b8ae300462b9457680c3017a2ba457280c70186036c00b8ae300fe2b94575805b002a026c57380c7002e2b8c01182c7006a2b8403f8aeb15da028c574804515de0b641d7810701c205d40658067012a055405d8ae5060239847078e251b0a06343f2867d0dc61dd46ad8d451a16087c73a82c901da0834750868b056e11e478280a501522bbc1538e7515c228ec67a85c30142043410e80c90e1e137436a854309ae39fc3328407016e011a070cae301521edc193825d01d2091c571802315ca05d41ad8ae900720382074cae300462b94074824715d200e407a80cb15c6019c06c8ae906ba00e40c98aeb086e04fc57640f582ea0d6c26c82ab04a103a60548a3b15c6008c572810f022a11341998aed0c3e050c2f686a7067e1e6c0b48155016e170452e878d06520af409a40db802e2b8c0118ae9055609440be87e6818700d45708aed01460f1406140c780fe2ba400b8ae30046026c0548ae715ca2bb40518013090e031c38c8b950172165415580c10505031e5718aeb0831030612080c0808f285419f404595c205540ba8a3b0036036c4dc80130b3209dc09e87c515de043c023833f008a0d0205ec61b0cb902d6398801a80ff026c01a816315c1005e04d80a9006a2b8451d82a9006a2b8404d807f03462b9410f8cf50b86351406a87e51ab6005c1878108802f13743558e6115d62ba41808e251c1e1b8c3ba80ed006a2b8404d807f03462b9410f80171d4235141878cf515ce36140aa86d514962944782854302de135c118868b056e029457782390cde06a402f8d0910320ebc43e888b080e199473a8e7e802f026c03f801715cd01fe01a8ae1013602a451d8a2b137e00d4570809b01ea01fc3a287430b42201c57380130c8d01fe04d80a9006a2b8451d8e6115da3a8406d82a915de39d400e80a315ca356c10f8cf50b86351406a87e5061e31bc03f86ab035a06241b980b515ce004c50a8332816b2b841878cf518de01fc00e821f1a8a02a451d82a91c4a3c1407a8ae700260ccc0508d850daa0fdc10680b5068203ec19f40b595c20c3c67a807f0daa2944415880d0456052c37f83710a3206ac063409b829e2b9203cc125010a184c00d403595da007416880a304fe2b92018cd850da9006e572803515d6006c16c816d020e00c431980d30d7900c6572801b05b205b408383c515c606640ae402d805a1be200dcae5006a2bac574801d0556006c03c803515d62b9400b8ae90036026c67a801d055600c405a8ef10c3e186c07482470482090c12d81fd0e920c942c3849b06562bbc73a818b017a2b8a074cb3d15ca00741434079809a197412181fd013a01e42c384550615026e574801d056603a404d86f881d30614155827d0139026e120825b03fa035c34f401b95d22b842368ae30566077400e8ae50df22b941238241052609c406b82ef00360a1203cc0ff027100c6576809b0146186c13f835f060a01340908ae0802f2b9400b80a915d2007401880e9006a2b94575803100f103a657081751476034c28588fb13761dc430f868d0286030c14182aa81872bb412081fd0b2a03061cc827080f32ba4021834d046604b457682470e3d00c600b82d9058e0b440bd80fd15c21a540ba4017802e03a45714017806202a45748ae5002e01e40518aef02060a9c060816d072205ec08388991142091c07e8799054a06dc0508afc80f304ac5708031147602a400b8aed016a1c7c03d80fd0fb60a945288079054e2bba060c0d304ce04e205fc2d9111216542c3857704e20ad203cc6c302a60a040b6403182562b840d1803515d62ba4572821f19ea170c6a280d50fca356c1808e2501da383c7828ef103ee03a439b8aef1cea137401886ab15da397c37182ff0f621dd41b88183004b2bb417f8e0f1c4a2b9410f85c301aa1f946ad873709ba1aac3718aeb15d20c0472f877506e234241878d8500be003c0d4866f034e0f9407c802500f102f657682ff15d638940768e5f0f62383c0d18ae5043e170c6a280d50fca356c39b84dd0d561b8c57483010eea0dc40c18d09061e361402f800f02d60bc40d48c6f190a19bc0d38383068a03e401281490399005e57280e915c600d457580c1017e02f4061812b15c2068c577810313aa00c457681c1138223f447d8a2701a6019c16387490cba005c01640e995d2162401a8aeb02562b840108aed01362b9413280e903e504860fe8586806300d4575835f02562b840d180a30c360aac02680d700620f140fe80ff027100c630d865d05b218cc3838030808b01143ce4113990a0e0c089403595de04ac57080d3006a041c09083af05b21aca01ac03515ca0aac12381a5015d00d608180350e9202a457481b501a500d657281c703460b1c57480350391049e155827c806b034c0be81870256071c16381270e3e00d40bb82c70105049e576803501361f9c051831d0a0228ec2c686810b29048e091812706490726155809d04f9071e570812a836b00d40bb82c7010500d61638aed0c620c7405181b508aa1614570816b01fe)))) (q (q (ReplayFast.packedGroup 6 0x2160278084818f013c0924061809e0182061c04f02390306027844c817f013c0cd40bd809e062a05cc04f02f101de0278076816f013c1eb40ad809e03dc57840a9809e0a82053c04f02c5029602787708143013c0d84099809e0eca04ac04f035d023e02781368117013c0994087809e113203ec04f025d019e027806680f7013c33f4079809e02a203ac04f0d190196027807a80c7013c1c040458ae6074c022405f95da397c0ec8054802b35145728d5b043e005202ec383190a0604129808719ed015e1ae803906dd01560508aee809f053c572403b892a0462013c0d115c1007e18685cd01c61ef2009cae31a120cc40ca8064801f0aac026400d8252018a004cae5029e004400f8ae30012006c03c8013051e2b942de80af03320aac171829a80130024052801d1a8a33d464280031b0a008c0528cf50b860024642800307e62b84007801d1a8a00346c280f1074619f400f8e7515de3a8468587771c46058c77881f71e0a19640dc822d0cea0a8c3458371060e009c707805e804f361400e8d451ab601d200fc0a515c2003c00e800d0b1e35140b18ef10012034c67a85c3190a000c1f981390cb200441878ae91c1e2b946ad80af0556196c6c2801f00f212ca00fcea1003e029c0cc8215004603c433b82e315de39d4058805704c6069433f899306f216f43d3838b1cbe05441a9832f07ba11c200fce2319ea170c00183f3003a35141d181bd0022342404c877704361b8c16a8031003e150c37f833b03f619d4151868b1cea0dc2006cae50012003406981390d7a041c0618666801f0024069813915d6003457286bd020e003c00d80130172199a007c0a519ea002464280030b86361438b83f302ae2bac0068c6f007619f41b9801115c2034c57286bd020e106457181b1061e34240898e250372063c013851903f60aac04e8179015e04e4750800f0cb239d41b8400f8d1606441518ef101521a3422681bb048e004c57482670c9d00360528ae11112034c57286bd020e03043234009814a2b8457282ab0012065c3d28107034a02ba004c0b715ca0aac00482d90f1a091c00983af020e06940574009814a2b8405b82a115ca003404a809d0e16090c120804f014a2b8405b82a1013a2b9438582470f1a21f4445801115de19fc2268ef1024609041218d451b0a33d463781730046170c06a87e50cfa06b40c48405012a3a8478280c900121d8c0078e5e809f2bac28b86f0801f07dc5748e0f0b0e0d7c73a8e2300bd003657780b700ba00240528ae1054236140078e5f0c362b94155809d0022003471c8e3b0e761674497808b0332023c123870b009e031c16680550caa19c4271842303a900360528ae1016e0a846c2800f1cbe027430d8ae91cea33d42e18d4501aa1f9433e805d017a383c0e981ad028a10140b18ef115ca0aac02680951d4207dc782800d00be068471180bb06be0d340cc80d700fa02fc1238013075e1c2c02780c7020e0b343128055015a0efc3da408f8cfe1e3409186c280bb029457080b705422b941558d85001e397c30d804d15d60d7c03e82470026080c1d7889f15c6017203ec0a515c22b9406b809d0f1a02fc574400f814a2b8405b82a119ea170c6a280d50fca19f40528ae1016e0a846a28cf50b8603540d6814501920dcc0528ae1016e0a846a28cf515d601f402e800e80fb0fdc03e808f15c901f632c82ed1c4a02dc0528ae1054202547508d451e0a33d40088ae31a12227c187807d0352069c067868b032200640b240c9814a2b8405b82a11a8a33d42e180d5035a051406480bd080903260528ae1016e058c77880bd016e025475086591c1e39d41bc40c7814a2b8405b8ae50542027438581db01870b6405c80c180260eba05ec0a515c20a846a28cf50022003c0118173021231bc365854109ea065c1308110801f0404007405d95ca13d409c80d3092a02bc02e408f816e029457082a1012a3a8404e81f71e0a196400882ab15de39d433f808f1de202a4346844d0f6e091c00981070e160b641d740bb95c22b8c187889f1a120a846a28cf500fa06a205bc14f15c902d61c086f915c902960528ae880bf06e402f40a580860b4404840a185fe1dca022caef1cea011204fc18505a21a94148409b813a049a04ac731003501fe1688185051101be2368ae880d305cc08b8c6e80bf150c006405b865e1872023c0690fca31bc0f6818c808b0c0c0e282ff067100d65708cf500bd008e5728d5b0281005e16287af0eed005626e803080230054571802315da2b94008817d0482051a008c03515c22bb4574831d0b0a00f4051801700222bac06b87e7019600ac2a987c700de107a00acd8515da00d4570801500222bac00e8ae9063a11740228e7519ea170c6a280d5035a2b9410f830f002e3bc46ad87e50cfa086c13686d502121372022c61b15d20c7475081f1072a15142278453087e08fc0be802b033d005e57684b7029a2b92008c017008e01145748aed0c36028c0088ae515ce006c06089bf037e00aa008c045002202d45734011808a2ba457686310c360074573801b08aa10fc0098ae50021011e022807915cd0116022863115d10116573803515da2ba4570803d01a6028c5728045048e09c401c879d0f1a0ca4083849500b21762022cae5043e00d467a85c3003a351406a87e51ab6383c0bf801515c2) (ReplayFast.packedGroup 5 0x41b186f10ac615f439683dd0c3600dc0548ae500020d8c24a80d3001e00ac17e400d800201cc572800d1de21254069800515d2383c00e805106021f2c0bf8d45004215f47828d85002608a4046803303ee011c01180cd0cfa011472f805f0cea1a2c38180770a5a006417b804f044d00361b18aef00f600140438099048e16f42d580d5113e12d400a832f0a5602f411e800c802b2bbc03d8087048e2b945748aef00f6034c065865b0efe1df40b8400d801a0962002c07315ca009c576800900523bc4782821f004a31bc08f8c850fd21fd41c1805d1ab606cc355801d002a397c6a282c307ee01543458aef05fe39d41f981bd031210143d8867503ee1c0c03b852d003203540698d850dfe0bdc0d58e0d01a200841878d09000a33d416883868053356c572802518de00240138aed00ba087c1c18c85036600c40148cf515ca009c57680b915de021c05b8185048e1bd2014ce0f15ca01cc0128009004e2bb406a8aef0052087c64287e918de047c1f9860f070601740d986ab1cbe02dc6a282c307ee015473a81bd0312101417f87b10d160adc782807315ca2bbc17f8e7501a60e0c6428d850dfe0bdc00c873d017e0fd41ed815f1a121062014c0d3061e2b841688082804f007457280d30556186c02680cf00b200ea012c00900fe041c3238ae50002009439683e107ba01fc592824700c6028c30d82ab15ca12540268283018a03bc06f402595ca01cc642807f05c6024c684836106b22b8c0838029005a010c1878089006a0bd46c2867d031233d43908e5f15da3bc41b18f0503ee02e45778e7505fe02846a282ab004e10143d8867515d216243238025048e019c46c808f01e60dba044c07f020e191c12380b480872b94028402d805a220c04a402d80fe041c05d8ae115ca034c016402995de0004572807f05c6034c24a836315c60b7c173810701c2035c021846305fa1914072808915c20abc44480bb01b61d1c24b874315d2168441380ad0052159a021caed00f6010a044c08915c9010e03f8107008602ec323806501b1010e57480d315c20b44021810481c300041b1857d0de1036e3ad873f075d036657680750e7e1d1c3af40ad838602b206bcae5092a034c02c820f01d60d9a06ac20915c901fe57280d30d7900de5728ae1014600dc13882ab00fd01ce750800180022b9a038c07300e2031c0b340d195c20b44359409b830a0b4437c809b048e1d22067c35f01ba031200dcae1061e35146c280350351000600d80010011032e09c82ab015e02740d2826705d503260be84c10b9902ee5738889075d013e02780ba816b013c05a4025809e009200dc04f0035)) (q (ReplayFast.packedGroup 4 0x227c0278081144e026a009cc8501a6099c0098ae5003a342457182470df2006a009c3191ab6006c009808b0135005e00c852d0fca001400880731cea19f410d83f7045a015433a8016800f2b94573800703322ba406982e3027202740ae82670f9d004e0078024800f2ba40088ae515ce007417180d3096a01bc085807b0272001c57282e3033216f405880ae800f004c197805b0b460aac04e865b0262099c02482cd000e08bc061811b0121005e345870300ed004e572801105c6034c03d865b0262264c2fb4003801e00745728ae71b0a000c642801f15c6342444f801315c233dc2e1802300d2082c37c8017048e0e4a009c00f15ce36140098022803f2b94008800d0006321403d82e30332196c0578993016205742de824704461e0c3be81608007003c0088d8500f60084011801d15ca000c67b815701361be40358085018e091c025400195ce0024000801115ca2ba418e858901920d5c06980dd0216186c09d82bf0a72015c0ce8211003e05644c98263091e0cbc290803f00fa138c15680b301550046572801115da03740138443007a0314576801115d200e409f4027803a2b94576861b009a0aaa012cc6f0f66014a010c00f19ea000c6c28022802b087c572400f803a3512006caeb000b2b9c002800f001a0022007caed0022) (q (ReplayFast.packedGroup 3 0x2e47b800c8003001400080a70019000e00180a515cd002603d8010800f01e4000400595ca00040088aef00f600bc060824700022b9400e80050b5a066425a861505ba13cc1558250800b00345718a5300222bbc03d8007000a0102003cae5003a000404b8007013e140c3c34007802200345718aef00f62b845298005800200440068ae7018201940304003800201d4008400195de2b9c00481391e0a01cc008800f03ee001c684800b02b6000c0008e5f1b0a0bfc77880170022001400a801d15ca2b9c04e815715c634246c2807b15d201b437f8013002200345738005003a2b945718a5301ce361403d89e50d6a) (ReplayFast.packedGroup 1 0x300022ba2001cae3000e0014005800300122bba002c00500e20032003c005000e122c0064001800211b2001c0070005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000010000040040000000000000000a01840000004200000a2000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000010000040040000000000000000a01840000004200000a2000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000010000040040000000000000000a01840000004200000a2000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 29, 31, 53, 58, 86, 91, 92, 101, 103, 170, 182, 204, 230, 235, 250] 0x4000840000010000040040000000000000000a01840000004200000a2000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j9.mp hpred)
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
