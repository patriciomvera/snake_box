import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xd4012826284df27e460e89f284db27745b940e396f2142413340e181c60382135c7db0fa909a65068b8684cf168c5bc42659f7e046c7e0426396da063c100414b961230b458740a18142052c5b442619dda3c0a12dcf5902263d6a127cfe1049d095e05482558baa0daa08ec11d1fd5093e08e8fe8849b29cc5ba424b8bf22f7c2f7422596de0b5c5ee822484931d3c3ab879c848f2dac41480e5104d091639186ea848328445c3411d9fca04747f3423b84762da211fc851109e03ea11bc9b1046d08f64488c2d112d08ee3cb8c1f0f3108e65ba8a6513ed03860708826846f26bc07d423596622ccc5c3423391f625ba118cb7513ee30f44f840ef81de2dca112c2d316dd088e3f38b76842b2db40c7815483b70e540ed40ed93de03b44fa4205831e15620ffc183053107ee0ff8b6c83f31dbc5b341f58a1207ce31685ee83c327fc0f041f1947228c45c341ef883a107c07c40ef81de27640f0ca030205077e3b98b6683b70e3407c41d78c5a075604f828e83a72f9442b41d185322f3414a40ef96e6275407789d8839b071c0e4c415082203e20e3c38f02b1071620d841901f106fe1f083e7020106de803901682af055c73141a782ae39820d1c1571cbd06860ab8e5c833f055c72d40ff81fe35ea0cec0ff1af1066e07f8d76833303fc6ba419781fe35ca09dc13b1ad9065609d8d6a832704ec6b441918276359a0c0c13b1ac905160a28d4e82ff05146a6417d828a352a0bdc1451a9105e60a28d4682ef05346734175829a33920b8c14d19c505be0a68ce082db030c6624147828e32d20b4c147196505260a48ca682a305246524133992e05440998c8882cf0544642416396c60d9a051cb63014505864778b7682bb2c94380885682b726745ba41598962127a092c12516d1055e72b80011cb105560fd8b6c82a72dac4168c0f1055053e65e8cbf012f1c0c04b8b7282971c445ba41459a8604246a2413b9ac2358c09ac19116d904c66a88bc71aa504be6be8d7f025b06fc5b640ff9ade043c6b840db8e6a036c5b740c59a2e03fc68c400b801634a468b8d190256002c09b814d1a52031466b8ce719f2002c6958d0f1a0104ae6758bbb19d9031668c8d17199a2ebc667400b82a603140a68ce9026e336c0a58ccb028e32ec097812d026204d409d812b001640548098c4a8017002c62c412b8256319a09dc13b18e104d609a8c7e826304c4647412d825a327a097c145195903160a681370186051c0a48cfd19fe33ac6768ce719ae33646668ccf198e32d4653814f026604bc6438c89190631dc0628c74829f325c6488c930222053a0a9cd131a0105460a88c73020a31d20a8c12f18ed053e3c28b68829b33740868cde826f030c0a58cc8818705340a78137026604bc64c8c9b1926321c6448c8318ee030c63a414f829232a20a6c147196d052e0a58149028a32aa0a5c1471971052665080031945051e6578107196105160968137193904b6098812d191904c609a813118f904d609d813518dd04ee09d81452026404462441458016315a09dc12b18c904de0968133191504b6098812d18f504c609a813118d904d609a81372022403c62341378016315209ac12b18c504ce096812f18f104b6098812d18d504c60988133201e403462241338016314a098c12b18c104be0968c69025e04c48059009188104c60058c4e825f04ac62e412d825a04bc806900b188504be0058c50825b317c095cb6318b5002e5af8c4c80130024606800a82530024605800a823b0024604800a82370024603800a822700245fe800a800f00245f3800a800b00145cb8006821f00145ca8006821b00145c98006800700145c88006800300045c78002821300045c68002820f00045c58002820b00045c4800282072d945b08b8282032d8c5af8b8081f72d845b28b7e81f32d7c5b18b7c81ef2d5400540f5969e002a079cadb001503c6486800681df242c00340ed920a001a075c8c1001503a6400800681cf1ffc00340e58ff2001a071c7d1000503863e4800281b31c5400340d38dba001a068c6d9000d033e36b8006819b1b5400340cb8d9e001a064c6cd000d031e3658006818b1a4c00140c38d22000a060c0070d1e001205fc0070d1a001205ec0070d16001205dc0070d12001205cc0070d0e001205bc0070d0a001205ac0030d020002059c0030cfe0002058c0030cf60002057c0030cf20002056c665001102962ee80088133175c004409589de0022049c4e70011023e1c08004811b0dfc002408986fa0012043c37b000902161bc800481070ddc002407f86ea001203ec373000901ee1b8800480f30dbc00240778656000203ac327000101ce192800080df0c8c000406d86420002035c1a3000901a60d0800480cf067c002406583320012031c197000901860ca800480bf064c002405d817e001202dc0bb00090166059800480af02c40024055815e0012024c07d0001011603d8000807b01e4000403b80de001201cc06b000900d603380048067018c002402f80c20012016c05f000900a602e8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x33bc682414f9906053a0dacc81029d05de0db8177036a3ff20bbc177200906de0db82ef036a3fea177c177200509961328fbd05f63ed2132c2651f8d069e0d38fbb05f63eca0d3c2651f89068e0d1824d1ead068e12d8f62834306841268f548343096c7b0419b8336068417b8e8083430c04747419b85fe3a720ccc19903360bdc73f419b86023a320ccc2ff1d35064e0c9819905ee39f20ccc3011d15064e17f8e98832306440c982f71cf5064e1808e8883230bfc74b415782ae06441888e468323001c72a417b834e05ec1888e4482f7001c729416f834605bc1888e4282df001c7284169834205a41888e4082d3001c727416782ce066c0958d590325059e0978d8482a305440cc819102f6355a0a8c12f1b05053e0b782ef029e05a40a8816706110f4e3598b6685673d0c25d8f40850729bc5ba4189826e0a0a0afc107013e0aca084c109037206240af43d1820e1bc437542dd820e0b7215ec1070e460b7215bc29d02d60af415b42e5820a0b92135c10904d50a9e0c182a68797041c12243c9966a0812124c24916d107d60fa8b7a83d305d45bc40098012135c324866c83bf2d9c3b68c1903bd04a625b81290b7e191433440a3808a028405141e796d6079c5e181e8878b2dec2fb8bfb0be503860708b6a81db03b45ba423d847a2dba1e1c5f916f50f064178b6a877f11145b943bd8002235a1ddcaa116ed0ee60948668876f224c5b743b3911e2dba1d8c10d0e410eb64f88b74875327e45ba43a793ae2dca1cfc0a101450cb6000832c873b04240af439388862dca1c2c44716e50e0e2248b72870311345b94113822613ca1bfc44b16e50df61de8b7080570414015420184022db21bdc3bb16e10de60028382834b043c0d241fd83fa2db20f6c1ed16d50dde0f38b6a80e3000c03841e383c62daa0f5c1eb16d50dd62d48b7886e7169c5bc4371878a2dc21b7c3c316e10db61df8b7086d716b45bc4367954a2dda1b2c82516d50d8e4168b6a86b7209c5b54359954e2dda1abc12916990d564fa8b7486a727bc5ba435196122dea1a7cb0d16f50d365828b7a869722545b74349953a2dda1a3cb0f16f50d165858b7a86832c1c5bd412382462da2090c12116d10cfe2f88b7a867b1e745b44339820e1baa19bc7a116d10cce3cb8b6886631e7c5b4432b8f322da2194c89716dd0c763cd8b6882fb22445b74171911a2dba0a4c0090cd904ae0be8b67025634dc6808d2d1a5e34e43d68b691a323474683814919d6036c676412b863a05c468c8d171a02341c0958148850f3c741438f1e864f2dbc453828a83cb07945b5432581ae035407c432396da06e40c4815486432d1c5a2849c824f049c5b44309861232520b8c1711a410be617c8fda863f0be47ec431d82e2348a0a7c14f19810bbe1778cd086373b241f48eca8103041c20a808086333c745028f1e862f29a45b4408396e20ef404183be8627001408043119c7a04dc71d430787822dc2125c8a1111d088e0c7856080a7014c3628b6884072de4286817483e7080c5b641758b562fbc2d14173933a26840b6c1f316f5053614d8296828b12ac26884a6827706b42d74137826e04ec1898b6c827722f45b44137860e2dba098c24b16f503fe22c8a0516e503f6082869c818b05cc1118b6a81872dd42b0855900fe23fc0b1400b82620c4407f813b028e357c0a2817502da002c0618137029a34fc6968d4119d634040628ced1a5e32fc3a58b66818b331466c80c519da33ac6978d2d199a333c07e877716d103166738cd519ca33ec68780c51a4905b60b68cf51a02342a0bacd0102ea343c693800b1a810c460978d88826336746cd83111b1604c46c64311828e356c0ca819d02ff04bc6c3414782fe0c440b88d27028e05d468843119a7a05c46908d171a3234ec6978bc11a5905c60a38d0b1a0105260998cf0828f04cc0b68cf6826705c41888317028e05241848132862f053c661431185de334a184c30916d232443628c92861332440298c92800f39240038e4a86033a0c0028e8485ff2dc474883931d2509361268b691e9a13747a7424d9e9a09347a742fb96e20bec5bb8fad15963eba17dcb6b1f5a172c7d742f996ee3f5c1638fd4836b3fdc0948ff882ef3ffc004900082eb05b467d817705de04dc66b416d82ea06d40a7816c836b0bbc66a414f829e2d9a097cd7d036a35f40978b6f101635fa0dacb6b1afe06d45bc42f796ea39d447f8e7685eb0614104820285df33340508cce85db34b469787c30f82040a175cec31dae3b647648ecb1d7a2fd475a408181160202174c103021a040213acb67097612c413a81f885cb1c94351869c85bb269c37a86ea85b71dec0fc42d9880a2dc216bcf910aea3e4a16acb77154630cc55242d3880e0ff408042cf830e0a9a165c2c716ed0b264148b6a825b04b44058b6e858f2c8c3068b7a85632da43cd82b1058b1e9c08142c3845208ac07c42c18b6616fc5c242bf8ee22d9a15ecbab04f90ade14e816b04fd0ace115808080a7014c5b642b196d21e6c06c8796855f06fc1df42ad953e2dda153c29d052d0186147829500c20a9614f8100851b229c5b3428b96de201c427888e8513229c4474287942a283c081428597960802141c727168e0b1c449428193e62dd213ac6fd16e509ce6dc8dce84e338041518e0284c729ac51740258046) (ReplayFast.packedGroup 6 0xacc214424d856609321f7c1b507dd067e245819e800f06d4245814f000e3afa0c9c48b032506662458198880b122c2024167836a059a0a3c1b5028d04be0a781b5025d04ae0da812a82d306d4245814f02d10bbe0da814f05dd0be60da814f05f10c060a7848b036a0c020c8c14f036a122c0c88ee4862b053c0da831485f706d40a782fa832f06d40a78196830306d40a7818082f306d40a78178826706d40a7813287e7002c1f942f7836a122c0a782f684b73edc12d42659f6e09920d3cfb7034d10be26b842e8857135c21541a1856606820d1c2b31e7e068a26dc4d71ed50e7626b8f6c861f1cb439780fa829318c426d830f0c9205220c6c18d073913fe0c7829689fb09c470644fb90c6217c081418b831605521e0cb6b0782309c16442459d92091476544f996f2070413342bb9c020aec701438b87160e4407c44f79a5e1eb469644f599d633b43958b6689e7194c0e344f1886e0fc407d44ef9f363e0c7c344ed96d61a8c458835a89d73e442668f9287cb053c0da8da1032d06c62e181b106e50f8e1f183e5170913a64928a65145d128e2518b7489cf2de42e181ad06e913965b6830309c3063c0f9417d96de05f41a5873b047d137e6d9821110762daa267c11d063e093c26a43f196ee2c7c47082ac801706d41f884df1b3e1374267800a89bf059c00544dd8422362a26bcb791eca143c7b341b59aa203146a9414f89ae053c1e981b489af2dac5b881b5007e053a245c48b16e10ace1598b7089ab3fd40bb44cf828e04aa266cab7156a040a265c04d14d62da2064c33d01920cca264c7a90f562e1a136cc1904d9131e5b481030d820ac20ddcb6d009e2db40c781bb02a913161b0832c8987130c2648b70898729545b944c1806200aa25fc62d0bf512f66d9821f1b6912ee6d083108267340409944b99b6620dc6da42e58d860b9225acf91156e3e4a108cdb3042236d2137c26f16e912be5b587df095720dc1b144a394061c341aa44999de63bea24bc04703f912460968b6a891f3c54794448d96f20e6c238448b9cca058473340cd86b603341b144879ef612167c48f9881ff03fc080448384b6069c08e831f02fe093c0ce448189462fc424f447f800203ea23ecb7503c2040c47c83a888f71bcc19c447796d21e94386833c88e311c45bc44758e1e0ce2239cb79037a099a238c1bd04cd0d9e4c48987170d0d0e5bb85c316d61f94565836684eb2d9c3d2827482c305841a18b72852b0a4c5e5829486ef2dac041843b06ed11be0d6826685b72d9c37a82db079505c60b88c2b076d11b60d780f888d7236c47a83bc85bf0c0c16f44699012201c07d4467826e1196050833288c7062c1ce41f996ce1bf43d281f888c31cfc5b38a3b0dfa1e9445381f881e30d9c07882ac889f03e41618108889b06f40d68b6b025a0a22225c50f0a122ddc5908340858f178c1634097812e2d9a224c13706060eda142cb6b041a00dc0f341fb96da0a140fd44478c160b1e1638340888b0bf41868b84888722e444e823c887b0cd419641e58a26144407c41e383c62f3c0f2443b8412083408042c7858e2dda1d1c73706710e861d083a301f110de53d8a7d01f5101e53d88fb07790bde17b8f1287fb3bdc78943ed9dee3c321f5cecf1dc90fa67528eb885ff3a9475f419f833e0bfa1eece071c350f6e7038e2085df0bbc6f843d99bba37c21ebcddd1bed065e0cb8dce825f04bc6d543d59b2236aa18ac12f1b490c466c88da486130c041f68f2286030bdc1f58f0e85ef0bdc1f48ef885ef06441ee8ee6832305a41888ed082d3001c1808eba800f0bdc0b48191000e39b217bc2f71d4d05a617d816907b638ca17dc2fb07b2387217dc2f907ae382217cc2ef07aa37ca177c2ef0612377a177c19705f637420cbc181032e36ea0c0c12f0302369a097c179025e364a125c1bd16de06b40e1824b16d50ba614184de848b101c4c2898b07fa0ba20dbc9b10de6041c426870f048902ae18a80aa814f18d405341518cb2163a099c1331a3a05441778d3482f304cc0bc81b71a3d099613282f884b7096c17c44359f1e3e7a219cf8d1f3d10c67c68f9c885f3dbc7c0442b9ede3dfa214cf3d0345109e78d8f2e884b3c6479744239e363cb2210cf191e59106e7768f0488333bbc781440d9d8e3b6a205cec71db910160cd8eb082af389c0ab43f79c52055a1facdff1c250fce6eb8de88017002c6e343f180163712099c3f1026633ca1f8ccef1a1105de7f78176833b3fb40bb41959fde3fca0bfcfed1fe504ae0958dae82cf04ac6d6400b8256002c6d8414782ce3652095c3f102fe06740ca812b028e35721f8c1671b310fbe0b38d9682ef3fc40bb411d9fc6047217ccfd105f10c7e7e6831e84cb3eac132425b9f5209920d3cfa5034d068e7a581a283433d240d0424d9e8e096c1268f5284b7096c7af43ed9e160fae77a83e99dc60f7676683119d6e0c0617b8ea2833739cc0cd41999ce206620c9ce6f03250bfe735819085ef001c17f83011cd20bdc73c430186023a1a17fc2ff1d29055e71c815682f738dc0bd416f9c6a05ba0cfce3102d1001e1ed819f000e38bc1888e3e800f001c72643db9c320f6670283d79bde0f566ed83099b9a0bee6db81979b4606060978d8e82f334cc0a8412f85de04bc0cb81811aaa34c40bc412f825e3602177cd1b036f))) (q (ReplayFast.packedGroup 6 0x4340814025804a010218fc9850205093e18f824e829f105c2dc841881b7105c2db80db029d10d62dc843487cb16dc06d83e4885316e421443eb882e0faa003c5b701b61624003441b882e106a130c41704c104be06d812e85df036c2db82ee85f3036c2db82f88603105c2db80db0b120c0218ac0db06290bee06d85b705f5065e06d85b7032d04ce06d813284e716dc13943f38b6e0fca005c5b70016375c6f542f7882e16dc06d858905ed04762dc811c849f16e412745c9882e3ba22e3c5b71ba917162db8dd28787105c7754041808200aa19fcb7b07862f8c19f45bd96d2136424e44a7893e2ee42534123813a048a267c03101ad09f6192849c83232da43938a6d08ee131a0b4c5b7082e036c0b483eb0b7606420f5c5b904ca133a033cb6b02d607ac033827c88cf168408684cc830f061c14e82cf08ce0a4a1edc3db02dd15965bd8b210ac901ae03581008b77150c75a45b99fba18cc7ef44179dbe105c76f8b7513423b8220bcb73082e3b822dbcdc9045e372a27ecded1bf213f201cc039020114f6794853c8b6b14bc7c445b19246249407d446d807e0df215bc1b308d909fe15b827e8b5b0fa42d5c3dd033d00fe1e9803f16d509fe1528101012209fa154ce010552380a29fcdd904e2378429f45a7933a2dd229ac4a306e50ef607d85350779060606d8b691a2e13dc0c044f5854a0a620bcc0db02f22d9a06dcceb19da13d406d8b688a57378c6fa852a8b4b136c760453d8aaa14f20bcc179026613dc68c44b78b860dca245c1bd05bd03260f089e513d20322184c1b9038207ba09ec13d07fe044a169c4ad096d093676482d31d9506d60b78e0b1c3d053e2c4824d036a122c0a783091e6d05be2c4816e833f16240cf417b8b1205ea1fbc58907ed055e2c4815682d316240b441918b1206420f6c72903d9035e06b804d0055012601e8049051d0b8e17182de890f2dec592899d06a110667548ec305d6102c77584191dfe108478a82b31e5210c42aa84870851168e5bd8b4513560d3213bc2cb164209da2d0c57d0afe0402287c50f16f1167625182d48b2f36cc41f8db48b273b244c58eca8a5709c470545278afe149a074c0cd01d20d8a251c5c516e111f6251847c81df03bc5b945278afa149a077c52b01dd15d65b989ff0ae909ae53e826a8b23063c2ac458f85420a6c5c243d18e160f42292c29d030e14922c5c84b109a03ea15fcb6d060606f410a41f996ce0afc60781f88b1338b41798e2a825704ac6d08da88b0f0b2c58f838286ff1c9c5b4418d845214340c6407d80f201f41bf435d811e021c1bf432d86ba0cb2102c62d0409161639b873b01f5160e107820b1709160637a8338875b2dd41a98c39075900b6016803903f90b7e11382de8ae72dac355857284832824120457b963e2dda2bcc8ff16e915de4d98b748aeb239c136457381960f0225bc4b717090afe5b386fd0f4a0afa2b8c50b0a1a037a29bc27d175609fa246c09102010e065b9837f17560e02217cb790ca612321fac3f51bda37e2215cb7716420ab21cec2cb163e14da0d1c1a30739064e0d1842a82df05bc0c9416782ce3702095c12b1b850e761ce842e8adf0e747be419b849a3c8479b41998332122c0cd8eb28adb066475744db83323ab2126c24d09b5068679d81a081bf037406f42f385e62dac45b8b668ad7036c3a08b6883cb004c0f244f189e22dda283c62d0a0d140e2e185028abb18cc27f41b183622de20c5c1b9031514c639388b90f520c72288c12d01c511be2378b78880f26bc203444388862dba111c62d04450e661cc855c88c726b428842d79f223e4c16b853082e31434231408d82e22dba03dc07b011a156a26fc4df1b690f561f783d4824f2da404e81268ad3142c2b3c50d01f1159642383408ac72c7c5bd455d8a1613122aacf390341154e17382e1170907960f284c481bf037c07c455187a60df22a6c6f507950c1618281d081b7036c5b342b3856610aa200cea11d510b6620082d91709117e22f8b7506322dca2a5cf250a93136c79a824c8a8f007c00b82a5013a0a522a2caaf1f2504e609c87ad16d103a6074810288bf3c7422f8f1e89ab34bc696813916ce13dc5b444359ee23ddc7c5843504b6047426a824f063e13be27781a686af2cac1ab42d99d920b6476544019d963b242008b708a873b245fa8eca83db29ac51d8a2e83d72dac0f68b9f03d5150604481008a7f37d4705453d834e121e1ce84868a773e640d342f585ea2db2152c29d0549104e209860b0bf501fe2ac807f0ac114e65bb87e1055914de5bd862d045a0f1229ac9a9135a03ea299c6a301f914c62bd8b8489f7380427d8e0286db2dc41838be906d914be1ce8f7a8a5b2fa41c1452b8dfa040a231c1b908c514a6050833882c305845b8428996de11a414443bb87762dda293c4cd0006040228ec51d16d90eee1dd8c2706b10abe5b88389055d011e02381fc8a4b0a5c5d682928a472db41008ba103e5148609683748a3f00d401482008a3b011c28dc30b02a91466048838280ab049402a81208a273ad476a8ea107d1144639c84748a0f2dec3198b7513560d12162c7a5058914165b8833b06e1140e5b58b770fca2b2c1ad450195960dcc1c48b7089af194c5bc437b96e20dec5f7836e89072db40c28209040109b65b9826d074d10a67db84828567) (q (ReplayFast.packedGroup 6 0x2dec5ba899d16ee2c7c0c7802506b22dd40158b77031e2dec58f8b6716e226740b08567007a143c1a08417045e021c068402596d20c2c14c850f00e614341a38341082e08bc043855d051e0a9404f82c905720c94012429986b22ddc30f8b69061601440c78b7b133a136409183c900da048410a421d96f62c7c1a0842f14fa29ec10bc30f0765048e5b484d9061601445bd8b1f16ce229c1a3834509ce29f453d830f047e1a8c1e081df024607f410f80df842e0402068c18f052e0a9402582a1053e0a9c0a68009075616640fe821d006a0b4c1574087810e188201ecb7b16ce159c39388a707ba2dd45bb818f163e00f4117806f0c662bd42ae8561051e0eec15180a1099a280c3d285d880df2dec5ba899d16ce229c5bb803d10a21c9c1ee8b1f068e139c21784370c3a110c35188bb0782077c3d287ab0f021dec3c1835501da28040f080d1106a183201ec42f069500ae5b88b7506b22dec6168b67133a2ddc58f818f007a143c28683510c6600ac115806f001a0d645bd8b77163e26746168351166218cc0c78b4316822d142f78b67114e058439383dd0ace01240e6826d0c0a27f455f8501170e06f4221406f83aa2da2015c50d00e617bc16482b9009e0dcc1d780d700562da406f861d026e085201ec35916f62ddc004818f16ce2c7c2f784b7114e26740b081e909f211c41b586070b7e16cc1a4803d16ce229c0b0806f066a133c301826c807b1184161844f168a17bc5b388a7133a058439383dd0c3a078409b826d085a05140e3858f007a0a620eac30b03a9159e09b83030c39113e5b4805106161364090425f84be113a164c0730acd0a6e17e829a81a30d2408182c90d7a0344198462180f2156a109c2131709187e04380790c3d15ee2bd8340801318c418680088c3f063c2af461d914e1c9c11e46038c220782291c30b04290ae60e0860280c7018c0348522856b0ae415a810082df38540b7461b8976186626e85e4830b061430ac21703f9184635581df01a20f02306cac5170d15162a28f9086b30d64037841f0a12192c1cd846086b314241ac864b0c5a04c20a7cfa104ce053c0d6860d0bad183e04282a48c1b14fc6c584ba8667014c0288332896f06b425b46098c5a063c14744ff8c5a13fa09dc5c3027512ee1ea84bb0a79181e565836a89d3070407c44bf825a099a230c4f90c06099a1d5c18f052e085402582a486b314245b383ab0e6628ec4d18b45114e192c1cd847104ce0dac096844d047a2c0c577813709d2128c5b38733114e058423083dd16ee12fc1ac44e996d22dd426c805102420004274823e82432da40e081b901f20c9409044bf899a088a1d5c5090c960e6c133836b06120eac325839b16ce229c133812d0612133c1b584a3035a05841ee8b77163e0d2425f43ab96d2129c1d58b7084fb136413e434996ee02f406087e101d20d22302c26d0a720782301c1b901f112fe5ba822d02c226740f0826d087e12fa1a5c3b318460d2a300c8a30e660eca2ffce0b02f517be32a8b7887ef3b5c1e14397839217ba0bbc39707ed047608e817685030d5461a828084c71cfc13141a19e4a06820fac56d1d8106be79381a0831b06bc0c6419d848607d20bfc17f033917f609983108bf33b5c2c445f79e0e0fb22f7c4b1094d05b60f7816c8bd72cbc20c45c78b560bfa2a1cf250a863e622c9c5e10b92164c1f484fb0b5517166ec8de107ae17aa293cf171e5110d66ec82f904e216aa1ffc24308690f1631185ff07890fe62c783ff07f110d618581d688373e442938f92880b15bc21a43f7883a13120ccc3f70331055e0ab8198832b055c202411d823a06520bfc11d02fd0f0e1e1841a8b7b0f0c780458987863bfa0b3c1670b8d04ae09585c682f738940bd453d9b7e1712298c5ef16f5133e2b5858887bb16f45b341e5801e0792163c50f058d062e0c58b6c872314c45b441638af2058a0cfc3dd033d0d5e78a853c82df37b427e852b1c46387c0bd816e8243027c0904139872204e20afc08b02bd06ae5298356835306a417141398356133a091cb690272048a12ec25d052d015e1478057052d17d670583da8be737b429543f987f20a92242cf071e210ec67948484866f1c341d842b196d20b1419b82b08be309cc1eb43dd85de09c41ee45ef8b16121a2e4ced50b9104fe697813f1a5917b60cf85ad07b90c7e7648ecb0b260c7a2a1cf89034214ba289c5c90a86144a2f5c2711c1517a60878100829b0bf40a645a19c4605ea292cf910b423e4a0c3c525030d150601d85408bcb36f42e245e387c214122f0ced30b910fe61fc858e82df136c0b7814e8bbf0f841bc45dd97b60a42242c555090909ee13c8bc304f5176e1398de28bb31bf41d845ad84e60f621f5c5ad07d5175e70f816e8bab34045b38b691a2e13dc17745d38ba62dc21c3cb71070e0b4c1f1836e8ba70dc45cf836e85f70bec0cf4485886214bc24284288ba33e442338f9281fb161407d86c301f9173e1f483ea855738041558e028b9b027408045cb9d920d9c76545bd8d561e9c0ef45b98992077a23ecb7514da11f22dbc2c503bd130e26984ad0941127e2618a3b093d162639387330b79131e2618a3b09410e8e37a870f074502ee05d84c685370a6c14c44198aea03ba0c6c1650319105e319862d068d019e17988a700cd0cde60e83368083) (ReplayFast.packedGroup 6 0x942ae82a7053e0a840df806f03be046c453872707ba2ddc0ef87a50992133455f83bb05aa239c3f08216823713242ad811b06be0b4c152837106f6012c2cc8035040d01be1e9830706f612b4160405582762dec4ce8b74807b07bc5b38727008a2ddc453819d02762dec58f8b7116ea05dc037857906be07e43198b31166600f409688090a4212fc1d584a30312214457a80ee807b04ec5bd8b75008a2dc45b381ef00de15e40fc8b3316622ddc1af8b1f0e4e05dc0c788a7033a015401e8567109e214447088e70aba03ec14f82a50d46012c0ef8217029e132455f824683f32ddc5bd8b1f16ea0d1c1a2826f09ce29ec428823f13fe11a435182ad151200f2037c13b16ee01145ba81ef16ce229c5bd8b1f16e205bc1e488090d460d1c03784e715122a341ad41ef82762dec4ce8b7483cb08bc113828881333e4c5428098813f027c14741c7847e0d020bbc227038e003c027817683af189c14b41c796f608bc161834506c20f2209dc64b027506ae53285b1145d067656281aa827704ec5b4830b045a14240c7820503ae0d84230413b96ee2dc45ba8b67045a00942848511031e00240b9862d073a181c09d8205029a104c2ba83cd055a0f4c183837b0b7e16cc25683870b1e0f142b384fe82f7026c14a4177845e0b0c04681c1026e08520b7cb7b0b220f2420b834510a210da0a7c1ad0876081a092c4b90b2e040a056c8a10fca0d8a03bc051062d01ce1858322808b05dc5bd80730aee30b45a18b410bde2ddc58f80450a1e0d445ba863300ee2cc4092818f0a1a01dc2878b6716ee15dc1cd83a316e212dc0ce850106e602b40e48415020a03bc2b3802a815b2ddc2808b67114e1c9c1ee850f16e22c7c1cd80250aea181447084690ace0ab405683d30d4603ec3ed859d01d207e413a8215038e131a092cb6900a213641858121042901160bb8b7b16ee2c7c7b88f831a0205e41f7812b00162d9c45380730aee2d147988c2d1f920e6c2f784bf048610bc27c826708de38540dc8d8b039212ec7788b751e0e379c18c857507ea049423784f9097e2d9c5bd8b1f0aee18741d182ad026e1a8c21b818f06a20f24319807508c20b0c022412596d2014426c812506a229f453d830f047a184409b816f0d463a8421b819505ba37b427e870b031e1684275810309b605ec0a740ef96ce1c9c5bb8b1f114e201c0778468838f0f3c1bd419d838204b415c82c30ace01120bdc4af03f905be123835b03c22a34136412596d20f2403a81e4808b011414740999f26174454380cc80e701cc2f7839b02ee2dec7d08c2d16862d045a28f8316e212dc5b3839b0a1a00941cc827d16d213dc68b8d011b160f945bd88a7099e143c5b8821d07de04bc30d83dd16ee2c7c7e48b751e0e26741d18351166218cc04c812d1012201c234850101dd026610e83ef0256379c27e800b07ea37b4295817b0332267418c839b0a1a00941cc827d16d22ddc58f8f710a1e133c4538f310ace02b424081c7013209d4778850109d606f4750816e81df13c447087e110220eec10b812503bd02b60c7850d009200aa04ccb770736120424f81c704ea15d407787e101d20b52039cb7716ce05dc5bd8c2d163e10bc45385ef0736133c25f8329026e099c0dc81ad09f2090c5a28025098a118413e810716d20b0c5ba817300e6063c004839b0bde0dac5a286330aba01242b083210902026426880ad0b1d01ce1a884370d460ab40ef89ff00e505de2848177073617bc13383090bde099c5a2802503390796185812082ef07945b484d9073617bc0bb85150a2e0c9413e84a1061207bc06b8b71076a0dca0bbc39b0bde05dc20e841f08c1090e251836a82ef07945b485ef0736136424e80d5004a05dc23041e58a122d9c39388a703ca2bfc5798c2d073617bc01284bf085e099c1948309026e090c0bb862d031e0a0c23080490939090e1cd820502ee15e423083530486028430441e58a120792156cb670e4e229c123821683cb0e6c2f781e50612099a14cc0cd08cd07962f7862d026106760f2819d057108760bc8d00842f2d9c45385b6804b0e6c01241458ca60dca068c33118460caa064c8a7042d0156453821c804b01545b48051004a04b41858214810f0c2c10a405581a2143c5b8802510120d645bd8055108e21bc428887f185a08bc403812d18562dd44ce8b77163e0d1c5988b330c66063c04383ab06160c345b3829916ee2c7c287899d02c2165425185bf0b6613c429c80c5019209b421f842d088209e42c781ed02890a6614c8ac5157e205426481de85332ddc58f899d02c213c429c80c5019209b421f8439088209e414e829f054a147c15741ed8b6207b2068c35916f60154012880910de2144616822f100e04b45ba899d02c214842518b7709e22c7c21b87e1068e0eec30f8633031e0eac2b0830b156a06445b34055804a201c404812d18560d645bd8b75133a0154012812d18560d645bd8b75133a05842f7888516822d0c25f83730a1e2ddc2518b1f077614e41a882ad166220445b381df024a0b1202ac0d100aa2dda092caab09910346287857a80f3063c2b0405596f6267458f834506820f243198a7b086e01b403c8585020e11241d58229005500e65b4830b00a213641928121024a015401c820680e71e043bd835480570ae407c804f042900960158b7106b2)))) (q (q (ReplayFast.packedGroup 6 0xd242d18447163e0212007c00f13562dd2007c06d045a2dbc5a2822f06822c7c7798e151b42051c0058b7116da05440df8de707ea1cfc0f885a102ae3a8426d856504a2175c7548ec308160984175858916e612c45898b1905960d3431981c1001e08a411581db17b6063c026812900a6010c02780270996008c75a8ebd1ee20784046828d026e22ec45c828b03ce0a447d080a101a2020c03484931e0e07a478a8f83084e0e54049845f00b23ca40c98f1d1f92024413a8b67074a132476485450bc204ea049c0a3015209540b183a3020101a6050818f16e22c7c5b984b1020a0af40528b71031e12c40078069001e16541cf8257018501a62548093073e02a4053825509c60ba4055802100d2058c318818f0ab502ae080854106dd02961c08369067617a2041c0a116e22c7c5b984b116262c640e0810506da020c1b980a506ce124c15e8101021e0da404a840901560e7a0f0cb6d00462dc45b984b10c6607045b585c303c2020c0fb843b012201641c3849306e504a65b6818f16e22dcc25881c1045208ac0ed822f042a08045b3830d0892229c1798b6b0252170c01884c103c60ddc24a81eb0592094a1d1c0690ab50e565b8833b00f60dea1b7c33b06dd02ae055840e86d32c7c1658387012e2d9c1e582c501f60d862d8846a857b2c7c5b9809100b2161a129c4530b0509460df8ded0a7d07ae128825303d507c66d08147037e379c27e415182f23402042cb7316de1cfc5a2850b066a0f24273807516d60efc04b808480db2db45b882290456076c1168bdb16de1cfc5a2822f0a1e29f461f850709ce063c2b0859116d601fc2bc808d026e0a445ba89ab068a05441b0806d00ea07c42268b6683e32cc453489ab16de1cfc5a28b7116da139c5b580a1011a22e445d8137031e085413381e7052a014c034810100b211e41c082bd143a03cc0f842bd945e16c415e8b6682a330fc5a2822f0456143c2838b75135629a40508b6d031e01fc2b0822903b61cfc16182b900560414026821506ea099c0f38295018610dc02985b300d20da4068815108f204045b385810f4e119c24982c90b1903ce4b780f312ed0d5628785a8809b2db40e0804d06a906ce0d9839509810e864ce8b7480b7016c14840418972010406f439d81f623ec1de428185022dd21c9c287000603fa1c3c1eb16e10e161c28b7a80df2dec4ce806e870b10dc59083488527028414943538aba0d4a1b8c32f0489099677d8f17084e0acc218826508510d8e2ee828e83df07bc5bb426d9df609b21acc5490bee3c9a184cb79069600945b5430796f2143413340e38612038a16dc9a705b50b761c7834a829f18b40a741e789c22db201fc03f16e107860f3802303f502f65b980b7017a07844ce83a682cf2dc41c4846c828f059c6d9812b028e36346c58bd91b69019e4518066829f0c1c5bd40138026053a015c02b16d9065e16e8b7082ef065c0bb40c981922dba043c08716d90d562918b6c81df03bc5bc4045808a2db21a8c61d16dd0d3e3008b6e869712dc5bc434996f60d3c61e83408297052c5bd40d181a22da20cec8b503390cfe1a58b6e81ff03fc78e401b8036005c06f432f8042007406f432d858613d2195c137051d048e3768122864b2de41338bd306d5078e0f18b6a86430d042878266840b11541024317821e0a1a183c6330a0e30fc1a642f98dea0a220e3c1c716f50176319818f0091016602e8059052105f61818137061605f45b441a5853a08240d240ff9e3e117c07f412196d20b14081870d0661019e453806702410b765b9833b0a0a02241c042d58c8a0ee203ec35d00fa157a0a9c1010876087c0a942c996e6184c22d8518855b170c1b64299845a053214ac1f3005e0552141c84716420d4206bc20301ad05be58f816e84fb2de40dc851703d109d62878b7b058e0d0458f839284e73f24202426f812209ea136cf17084e0acc218825b023a093c0d382659f323e242978555090a3caa123cacb16ed090e1658b21067d08f65058a13170d08ce18c8ef2843b0cbc196421794ca08ca103c30b0ab9081622e82c0810b118c1448b6680c307ac1df80850202005c02c806083f30a7414f83f907f6100c08041ef8fca10aa090c285020101ce5b681ad024101465b6805100e507ae5b9852d070906fe1f78b6d1b4236a430d417b84d603220bbc17907de36a42f285f2828b069c0a2416f96f62d144d18340829f0b0c152817a81af03e41d080d6828b09940f5824f0bde05fa09dc4311df610a4788854282471c2c19c40df9b6636d45b684bd01bd0486106804b03f5046e0bc83ef1b52179418882730b8a376417c827107b500961cd802480df2dec58f806e81df06f40a2406f886e0d0202ac733089901160c1861480732ddc14c82d4804b2ddc5b8813b004a00e201ec341068e08bc2ae403996ea2da426c805116f62c7c022899d031e0c2c01e850f0a1a142c1a08417045e151c1538039037e0d7c1ef403d96d20c2c26c8051007a0d840908214807b2dec58f899d008a063c5b484d900a20f240b783df10120f84091402596ee04ec5bd8b1f008a00f42878055068221441a38b670e4e229c0ce8b7516622ccc0128567101203bc55f88150b7100965bb813b16f62c7c022803d0a1e01541a0822f068e18cc5ba818f029a00245998b3116ce1c9c453819d16e2) (q (ReplayFast.packedGroup 6 0x3f247d08144826b202429940a7888a079a041c053042901760bb8da9014e0c54041805c81eb03ec234853281e30ba418682ee81d734bc3e18d2c81d315141988b8681833aac75e8158817302dc2e740219c060a8c700401f8042007c12640b7816e02e418f40bf817e030418f40e5802e006412640cb96f626c41c240c79d42011205ec607071a2dc2053c61902f102765bc83890611024e06580c70781022628481ad02c902165b58d8b09720a7a013c5ab004e3bea01fcded007d020e15e84dd0bb5002e0298137001608bc4238b79031608540e08b7b0a12192c072405d9bea0dba024cb75117622e43c8878d046209040818a0704d10116754839a8017002c2f78b7716f22dd409b8053008a2de4325800a808b2dec590834914fa29ec187824b0429010e78e8f1f03d6117422a8082807f176c1bb400b96ee2de417f81ad16d606f470a88a3038615cc0e081b91f422dc45ba80a71b420a346d48317026e014c1ce8b7b1f9202240218f31039a0e3c25881c90ad60e5c1258b6901ea2d0445c84f70d8606dc21b805d046e0e84135813503fa00fc2cc8ea11b42002c0a383f5032a0a3416a85a105ba3bcc1308ded16d61f946c58b711e0e2dd42858f71009234042a782bd1f063e446fa80851d5209941cd8eb51e2a02742138abf0566011202ecb6b16f20a0c179818f00ba07f42b48607048601e4056821f08cd02265bd8b2116d61f945bc813711462dcc380899d02ba074c1c780eb031e07f4044850b03ee0b0c14b408996f62c845b9899d0aea1c045b587e516f2228c1b586070a0602b427684af050221040818a4914a61d440af8089163e238405e4089846a10dc298404581260ec201fcb7916e20e3c5908b6b0fca228c1b586070486140c05680f103de03a401f804502c204341bd83810112054a021cb4500850e765bb8b7905fe06b45b588a3038206e409b81c50fca2dcc3808b2f03a608b427f42ff826e014c10a423d85fe08f2140cb7305021c045978058850317ac5b940a79a321e4c68b4085810a029a132cef31d523af41cd826502b20a0425c819e87370b94178434396f215a42734085810a06d2132cef304c901c610f807084872de4121834306d505d65bc850902e90e5670b80ab1c290dc6152855c855b0ab45b84323859216ac7508b710b9e0dc40b4404996da0c8c0aa804909d10e1e6f682710bd90c961928f7686ef37d41b7c27103690da626a80de86cf14441a8435b95e62be419f43538a1e07a219bc5cd09e9070e0e18b6c850b2dac0d685c305090cc67c88ab31f2505962e18164849b09345b842eb87ee0c34175432b8e4e11345b6429f8bfa16b2137c29f04dd0bc62fc82f1061b16ec75e4201854a13d40508352805f2db40de84e5005e0afa059c0b3016a2144064417982f214f46d081be82132db40aa81fb061a080421d40c5818a0422192c54907263c9218ecb691a2e13dc18a43178bca137409942518b5a1374164407780ee0cca0e2c1c504a102b60568b6a85ab0b5427e42518c5a08b4128431396ea29b41d643119bda09c46fa85fe85e718cc3168282826704cc29e8da10bf907fe1f981fe82af0b4416a83f509fa055a097c28d025d0bc676c858885df3b642de42eb9db20f0a174ced70b7907862b681e085cb15b476142dd89b607820a3c1471bcd002e0a3800a825704ac6f242d58256379a168c12b00150b361f283d685930f941ec42bd87ca378a0bcc17907a905de0bc83ee826704cc1ea40a782ee029a071cbfb01c50aae2d8839c8027005c00940d981b22dd2154c5e316e10a7616e8b7885070a0c5bd415f933e0f4206ac0d502bd07fe1fa81fe82af16840ab41ff83fe055a148c80905c90a3609983ee82c737b41388162810b0aac00d859701090a2e19d83be8503178411e8245065e067a0afc41502bd036650180d90501023609b8303011909d65b6821f04db2db4185849684af143c0f44255825a0852129cf911f262ad42be804116d608445b641598a261782008c011001a07240ac42518c16192c28485fa847b17842e485bb07d108265b7802516d900d620a841f0ac62dca014c035005207f2100c45708a2160a0b3c61705e212cc16a4165871e192c2d7412796f20e3c0b2409d96d60d6c0f7816102cd016e5b48127013a016a04fc633013d07fe27e85a0825304a45b641f78a1e18cc2f3814a83e314d45bc41eb862e03fa0f1cb6b0d460f02049c0931e390786205840d0b763b020dfc179062106c65bc85c306e9060e5b6818f0a3505be6d485e482db169c20b416596f2194c0d8402785fe009a0b1cdf91c19009e01385928083165c02041519bb209c417d40bb816e02e405d40919b422db45b58d8d012104ee18e833101420caa094c183041207ca08dcb790736099a062c0c502ca0d6a055c0ab05a20b340f48b7081cf0c6424c40e582da2dea061cf1d08aa3c7a055c57116f101a637e806881532dec5a289ab0895029e177827107b5029619d85d281470a740ff4093847a3c7a048c21102350216154831309f5020e10c8b8480cb26c423a405f80ca017c0f9406d9f9209b2034c7a514060cda02cc0e501ce215a02ac3250922099a021c1bd00aa2dba013c5bb0bc1003e5bb822d16de08bc036816f16e608ac114800f01f200040368b6d16e2076c1168b6f168a08bc2588b751356) (ReplayFast.packedGroup 6 0x114123802716ea3e0c78e8f1f08be116450a841b01be1754010419f853a2dcc7788b6b1b160c641048ea100ba0a5c069804508463dc47838ea9018e009a00fc01f033d07c65bc81c308d2087c0f883f084bb2dc45bc838f164202ac1bf8b7101562de41c78b21028209745b6437f96e626745b6825d844e2de4239818f0606122c0fb825c86572dd41128b7916f6211c5b88b6713562d142b2832b06a50da65bd89af14f6052a042c2710b562d9c4ce8b1f0aea37b46c58b6b1a0206fc04283871a3236cc6da84df0b2e12e4420841908fa292411a42ff872e03541c54147828e0c32010cea9008a039c11e80210b550bce19d82f2832b3e447c984b5156a0482086c0030b2e001c08640dd896a12e40ca401181ba00420cac00703290bd65b6848305fe0bd2122cb7b0b1606dc1c2403f9d6a16941218245007d0a0e05c8282817f0cd405f42e985d2069a112cb6d16e22de41c78b6f0ca606f42398571060608920a0c57702810cfe0c7843d043a0cfa0a7c18f056a053c03f8370828326ac279412f825e2db2013c48f028209a42a58f911f26094c7888ab50baa009a1a6cb6b0fca015430384ed09e10c7e027856882b72dec58f8653037a056c190430984a60c32069ceb501a50ba67cc83fd06d216d2173cf07017105062aa81a302823dc2023cb6d041a011a164c30b06fe112215dcd0116ce2da468b84f7059109466d08b6d16ce2da427b8250856b2dec15a834c816f174429280b705760faa16cc55503463dc412741a99c2a194c0d44257835e066c127cf77049e0c241188f8304ad03ae78380eb16e90b467838b751e623e847b88040821b3bcc7838b75021a0652028cb6d06160354028802a821b3e447c984b50a4a15fc086831e83db092c2aa8f071e22091c1598b75008217bc14f81ed04b5075e17381d6856b30fc1a240bf88220e62020cf1104f5007e00f80bf008109ee123824b056615542da843305d20b420b5c01f01ca0b6415a86130a6e09ec0b5848c86df15541b74377834609ca1b7cefb1e22096a18fc31f0726178477d848f1e2215540d1825a850317e414042339f2214942a78056827f3dc45bb8efd04963c442aa813f0a9608cc1ac43698bee06ba1acc3fd06b1092e242824a848f3c1c12341a582d606921b2c27b0706183c1df40b9834202e40d741a99c2a0e540d4435796d229a423b40c38b56030c002808484a3340468b831d04a106061388ded1bb234045b38d1703020b242e3815886672d9c39388a707b90b6e5b38a3b05b6050a0accdd90bc2056400f80bf06650b6e5b38b6f0e4e214416d83b686a30004187433f8af20802176c1c9096212a215ac0e5056a0b62135c39b04d5088e3198362818737646f682710445029e25881c90949010e78e8f1f0186010c22e80a683af163c0eb8552810b362c6808b67010a0bb2111c2230b550ce60de81c306a1026e04d8100866701041c342d784e206d20cac29f032a0b5a192cdd90be20c920bfc14310a205fa120c12b04810cc601883e3078d0a7e07880e7848e09a414f80e7091d0c566808b6716d2345c18a431d9a020c745b3432584e217fa18bcefb042617bc14642738632152c13941ab8e6628ec0d541ed88be14920bfc6f508c5050e4d181ec82833ddc1278309046205fc277818481d734bc69680eb0282050c247855505050c5627b816884b7152c7b8813f9eee093c18482e904b503ae09f80eb03d50c36750816886133e0c21942ed85da0b2205cc0b903d50b5e1238ef3053e09a477d848f0bc203940f542bd9de6090a14fcf07048e3c44125826885073e0c16b8282814b01ec05242579f0e04747cd825681a707d406942818846178415984311df608c42938280848b3c1c5ba832f097209141c9829e84873ad4783824316e9036e0cd80db003603fa14fc5f90579090e75480c71d7a091c12182b31df610c42f0823101ca02dc08e81eb053d0af621082bc850304742aa828085a308c416842ff826e0cca0bccb790b660dca099c13302f1088e2d6836904a1081678e82051e3d01ae0c7862d044601fc03540d385d61002067c0cf01a50bce2ef82ef88a2115c5c240b981720fb2174cf831f323e6c7c88f93096a3e1c2bf8324857b0acc15e42dd9e0e090a146c4230a4e064c146428388620a0a168c25702390b3612383ed032606bc21885b5028b3e640a242138846149c134416f848e0fb40c981af04c904ce26e816e8087010c0018212825f04cc26e812e84b708c412d42818b6a0a0215ec48f05190a7e1ab8184825b06f4096833e852f3a8416e42139e3a3c7c07f845d08aa084a121c2471e220acc121828d88621554141c2310b6a0474140cf9904ad09ae210848f04d30acc2aa8265886216d41188f9904b705fc12bc1a70309036e1808f2701b5066e792819a849f15bc7c5424b9e2e3caa123cf150849090e78a8f2a84830b441fa42319f92096a0c2cfc9049d025e04b8338818b08a406240e3830a2db2059c0b316dd004e0718b78801b003400941358e5e04d210ac2150599087e0e1825682cf17040b3421582f20af207ac30f01e904be09785e483df04dc02b4195816e17820c5c9ab168a053a0b2ca6d12ed057e0c783fe82bb091c1ba40638a3a018c080415384ea02b204dc09b09e9051e25c832281a7034c1b240a596e212c405241458c96))) (q (q (ReplayFast.packedGroup 6 0x345b58d8b16da00947d0802d000600246ec8d0102ee36840998de1025613f41888241033237b46fa827104a217d40f08ef304c208bc1c78b7501fe3c1c00e8e15072a06f432981bb05be080c0bc82e1039200aa00ec42104e216ac75582e505e2123c0c98ea116ce2da427b800b04e237b45bb8dd91f06060477d8f11034216d41278433033608c41f6811d062a0614129853a8013002c6ec8b6d1a0205dc6d081331bc204ac27e8311048206646f68df504e209442fa81e11de609845b3822516d21c9c5bb8b751f062dec09b83030ace385423485ab14f63aac17282f1048e00d477d824b032600e400e852505ba10c4798823106ae047400482e9030900e677982f1048e2dd45bb80351df6092c0c98f8301fe3c1c0f680171e6100d611e8ea0802f2dec0058b7714f62d9c1128b690e4e13dc1388ded16ea0d5c750800903023bf41fe83ed04ad00267508b771bb20c541b0812480073e840058dd916da34040bb8da10266378409584fd044a3dc41888241033237b46fa827116e202fc02882510bea07840068b6b004a3bcc1308d8b16ce2da427b831d1a2e063c00484b116ee2dd47c180170032006c017804b05f6385475582e505e2001c12381591df6092c0c98f0700823c447988ea102d20fb400181af026e093c01481fd03360abc10c82048007000c5b680251de62da4393835709d60b340b7402d9f42002c6ec8b6d1a0205dc6d081331bc204ac27e8b7b044a3dc40138311048206646f68df504e22dc405f805104a217d40f0800d16d60094779826116ce229c6c58b6909ee345c0c7884f10a208bc5bb8b751f0615dc4d589af046e3cc4234817d020a078c351802d006a0074197852505f63aac17282f1007201b201acb6d031e00b47798271017e12c47c180ff006a06f415c8e150116026c2d5835d00fa3aac7c88f070b3e09aa01acb6d031e00b41c781f304360884015850d02ba0312015cb6d031e002405f84b1005600d4045809b0c2e0162016cb6d07ce012c016802900e100d65b6818f017e12c401581c901160a2c04d400d96ce08945b880bf00162dec013805116d21c9c5b6818f001208bc1c784b116ee2dd42e18167035a06340398355001a2c7c0b6814d055200d2006c00b1bb22db468081771b4204cc6f0812b09fa009c1888ded1bea09c45b880bf00a209442fa831d035208441c38eab05ca09040cc81e105d601cc0c681ad02ce063c004822f09623bcc178800d16ee2dd47c18b7b135600e477d82d0801b01745b8838f16da06b40d88b67044a02fc0288b690e4e063c1178b75001a0694241854f00a60152006cb6d16f6089417e800b16e202fc1c781ad036201cc0c68167031e002411784b116ee003431381f70aae153c1f182cb004209bc07c8101009e0cec0848378801b0bf45b8800b031a170c0c7838f096200341f0835f0676156c1e3808f00620112006c18d02ce002411780bf071e0404137800d0c2603e41f180310559017609481f30056083c105808b082a026c02cc35d06be0bca02aca6d030d01160e48380807308f47504035854a00d41498a6d05e900d6080826f001a10fc309833101f1009e5b880bf006a002c6ec8b6d1a0205dc6d081331bc204ac27e8b71017e0c6c1c784b104822ddc1128b751f062dec5b385c3042206b41aa8349163e3bcc6f6831104e201440c68073035237d41288199036a16ac5b48d1703c23aac27b872704c20b941788021005603e4046804f1b1a06cc00385e11df6009c24d82d0806b2dac01a822516da00945b388a716e202fc258800b16ee2dd45bd8727025a063c1648155052a013c16180390ca60c9c1d98809046e0ad43198371059e01fc2868569058e07240458060807302fc5b6818f02aa013c16182950962046c10183530ad207241a4808b05960efc19d809b054a017c13c403580a22da2010c2cb006a007e045822b06c9002e5b68b7716f6002c2f78b67044a228c4238b7516e22c845bc83490a1e29ec53e830f071e139c5b5801f16f6211c590834914f629f4187880908d2032c122847b056a2da4050818f0616088a00fc6530765002e5bb8b7b044a211c5b388a3003e2dcc592870116e22de41c78b6d06962dac3f281d316ea26742ba800b00422dc45b6834b16d62de41128b7b038601540f882030a16041c02680f8804300842878a7b14fa181c1a6830f015a03340918059020500865b587e516da2dec4238487040e18cc026818f04560b0c2b48079017a054c01c401f96e2007c010800a804f2de42e182b706e500865bc838f0962129c20a841116da0ae41838021072e008c043402181ae2de200fcb7916ce08945bd884716ea2dc45a280a9071e007c2398b6c803f01541a7400b96ee09c46808b6716d213dc68b812f02ee0b546f68b7b16ea08947c18b7116f23e841958f3104ba38540ab85a116da36840cf8d0116ce2da427b8d17025e05dc16a8b7b16ea0894195825d1c2a16840ab8b7116f20e3c7988fa11bda06dc39388a3108e3e0c5b68da1053a2dac6c587e500ba07847b88021066608247508eb501a63aa453681f51d7a07c4194800b1e0e065414f80c1003e1782010c22516f62dd412e8e1504e234045b38b6909ee345c097817705aa16840ab8b6d1b4237b45b8832b053a01740f08ef304c2362c7988fa11f063a847b88f071d52) (ReplayFast.packedGroup 6 0x16cc2df80a706c600541148627065a074414d8b8505de07e4089401986862daa00bc30b0a3a011c13a844d03860ae40f1885108fd00361c780ab0ca606f40268227057e0b7c08f811905da0c1412c81708013002c6ec800316da34040bb8da10266378409584fd1d6a09045ba8b6716d2345c27b800d16d6362c10a8ded062209c41288199052e17d406981f5003e38542d58eab018203c41238009001637640018b6d1a0205dc6d081331bc204ac27e8b6716ea08945b4800d16d60c441208199052e345c27b8d8b042a09c46f682510bea034c00f8e150b563aac75a81f5018203c4123872716f60c9c453801b01ca0c3477e824b1f423a8417b80171de60c6416d81a11e620dda00bcb6716d213dc0058b75001a09c468b8dd91b42007c70a80031d6a37b4680801b1b16085412885f50b5603041868efd01ca2db40bb81331bc204ac27e83110482066414b80d31d5607d4078824704963e8475082f700320c040d781a31ee2093c78380da80133e840108fa116ce08945b4872716d62dec1938e1500162dd45bb82711bda229c6c5800309ee345c5b68eb516e212c46ec8f831a0226ac007817f00123a8400e8ef304960ff400b8b7516f626ac0c78b77044a2dc45b3810710a202cc04682b50316053c12a83710ad20cec03d802306f5005e2d88263146a291400b81c30672110c45d80e905ce068c2188231023a06140d38f990b6a3dc200bcfa11ee2064c5b38b75044a2da40018b7b02fe3bcc4d58b7716d6229c6c58a6d0b62098c51a8a4500562d9c5ba822516d22dec0bf8ef3135629b43938b6d026e159c05d846903d63c1c00b402b81060e4409a843701f60aac47d821702ca03cc11a836916262a6c54b8b87019e03dc0f58f07002d0086798801d1dfa092c2aa82d903460d6477982731e0e3c4200fc00b1bb2000c5b68d0102ee36840998de1025613f45b38b75044a2da40068b6b06223ad468b84f71b1608541388ded04a217d40fa824103320a5c069818f14da1c9c5b8838f1f062dec0558653005e06f4181822702823dc40418ea11d52001400f8151018203c41238fa108e608cc010800316da06f45b38b75044a2ddc1818b711ee22dec32980ab0282089c0c78eb5071e3e0c0158b7b163e0c84427817e80573e842398ef304663bec125819304ca3bcc7838f11017100867988f0701cd007e2cb84b9024100161138303031e001200eceb5028d00365ba800316d229b45b382250e4e13dc6d0831d1a2e002c6ec8b6d1a0205dc0998de1025613f475a8b71071e09045bb8f8316f608441928199052e00746c682850122034c0fa800d1c2a10d475580c101e209c40c78ded061a3bf400f885113621c3c03282b50c66008409b8249059100860528371001e0b4200fcb6716d213dc0058d171a020074048800316da08446c68da1044a2ddc0068e15086a3aac0bb8dd9025604cc27e8de1063a0c9475a81f5018203c41388f830482066414b80d31bda0c3477e82d116e2002c0018b6d003a0a1468081771bb204ac6d0813309fa378418e8211064a09040cc829716ce2da427b8d170122034c6c68b75044a2ddc0068e15086a3aac75a81f5018203c41388ded061a3bf41258247035a170c1c784b116f626ac0078f71032606c414e850f0926007c058884f00de168c223819706e209bc0338188803f2dc4005800316da0a7424d84930c920e3c0d681b10a1e2dd41128b7716ce2da4393800d16f6003c7b889ab031e059c2e18a6d1d6a12c42d881ab04c63bcc1fe802b02c20aac20381050d8600845b48b7109622d9c08286c30686007c0408447014221bc11d402181fa0d0c3ad8021082e04ea015cef31f423a840c784b10ba60df41c08031012a0d0c01084171e0e05341414027810604ea00ec0031a0205dc0058dd902562db46d0813309fa09046f0831d04220c940cc82970be206b45b88b67044a2da43938eb5071e2ddc5ba8f8316f6229c6f6827104a217d406981f5001a38541c38eab018203c40d8850f003a02bc05a885113621c3c2a68097038e0b2477981e71df6073c0e582d104ee003a00ecb710016000c5b68b6716f62dd41128b7709620e3c5b485c3001a0a743248f71035a06c42878fa11bb234040bb8da10266378418e82110be209c46f682510bea38541c38eab025613f41928eb503ea0304078824103320a5c069818f02ce29b47c1801d16e200dc10681fb00660db200ecea1004e1c9c19389ab0b6206ac249800f032e00741be816105220aaa013cf31004e267458f819d06660d2420b814b0ba208bc0a68b3316620b7477e85cf02d6172c0e7839100a607ea013ceb51de63bec15e827b016e0ff200ec1dd03b209fa006c1ad0156194c17140099df60b6c7794005800a13d41b880a101d9000e0058dd916da34040bb8da10266378409584fd16e202fc120822516ea2dec5b38f71004e08bc428884f1bda0c4413880511bea09440cc8b690bea1c9c0f0800d16d6362c0128ef304c23e840168003001200ac087832f0146028400e8e15072a06f432981bb057e21cc1018077039900760058dd9044a37b46808b6716d213dc68b8d8b04e20bec75582e505e23c1c5b588a70e4e0c745bb8b751f060074003828702b21e9c77d81ed1e6229a419e80d110de024a015cf7116f608940138851109e2dc405f800b00a2)) (q (ReplayFast.packedGroup 6 0x11ca004cdd91a0205dc0998de1025613f418882410332362c68b8b6716d213dc10a82711bda0aec2fa81e11de609847838b6b16ee006c75582e507360374123810d16d229b4783872716f60a1c24782690a8a13ac0ca847712da0122003c00316d22dd45b88b6d044a2dec00085ef16e602745368eb5168a2de41c7834b133a002c5bb8b1f1de234046c58dd91a2e2d9c27b82150e4e05dc0958da1026613f46f08f711f423cc41208f831bda0c44138818f0576066414b85f504c2031c0038e15057e21f41818473044e014c0fb8465051d001e5b9831908460acc1388ded1de2362c5bb8dd91a02006c0608efb0a4e084c2aa84b504b60c8c1fe4003844a00042f78b7116f62d145bc838f16da000c25884a7082a104415c8267009a15a2001cb7116da08945bd80010bde2dcc04e8b7506323bc46808177001637640958da1026613f46f08b451ee22de41c7834b1f423cc45a08241062205240c7830b03320a5c783826108420acc0018e15015603bc2458227098616cc0eb40039e0e37646808177026637846f68df5025613f41888eb516e60c647788b7716f60b5c04280c70182123c1b7400180023bc45bd800b16ee2dcc58f8b75044a267468081771bb204ac0b18b6d1b4204cc6f08311048206646f68df504e2001c12885f503c209840018b6b16d20ccc5b38727114e063c5b88b791f420e3c012800914f629f40bf8f31001a2dec53d8b6914da1c9c7c1823f0d863a840ca8f71048500361a2844d089218cc190836309ae028417c83cb051100265bd800b16ee00045b98b1f16ea08944ce8d0102ee3764095816316da36840998de106223bc46f68df504e2001c12885f500062dac0638fa1048206640f0826116ce2da427b8d8b0aea0c647c18341109e21440a18f311d423aa400481370606064470a84b503023dc418b400980022dcc1128b6d00062dac5bc80251d6a2dec0058b77163e2dd44ce8ded1bb234040bb8da1026637846fa8271000e09442fa8341109e2da44288ea11d523af45b381431e6208bc20b83191de204ac0b18311048206640f0826103ea3e84199818f1f0600f402b82a70546093403484eb05023dc2003cb7b00162ddc0008b73163e2dd4112899d16da0c2c68081771bb204ac0b182411b4204cc6f0831103322d9c0018b6b114e063c13885751de23e0c5b88b791f420e3c012829704c2001c53d8a7d061e00245b38b7b14fa29ec187899d1bda2db468081771b4204cc6f08df51b1606fc5b588a710a22bd411f81ab08d2078c3518f3104ea077c04c8f7101b204942d685f51d42090a004c34502b618cc17c82890a520d8a003cb6d009a0c2c0c78b7b06820d1c20b803d045e213c04f80570ad2158403f8063054a0ae41a88016800708945bb8b7516f600045b9899d163e2dc45b6818f000e2de41c784e7000607dc11581d4800f08945bb8b7516f600045b9899d16da2c7c5b88b791f42049c1c78e151ee2139c28781f7069208bc428884f1de208940058b7716ea2dec5b9899d1a0205dc6ec812b02c62db46d081331bc20c446f68df504e209442fa85ab1d560b9417881ad048206640f0826116ce2da4393818f163e15d418c8f83028629b47988009044a002c5bb8b7516f62dcc4ce8d0102ee3764095816316da36840998de1062237b46fa827104a217d42d58eab05ca3bc4120819903c209845b38b6909ee345c0c78211163e15d418c8f8316e20c6c01280731b1a001c14084b50a4a07bc0c840099d6a030477d828d096a06441628137004d00060008b78800704e41a1400196da2dc41c78009009a03540108009009a002c06a856900062db4185818f04e234040bb8da102663764095800f1c2a07fc27e85a1052e37845b8838f09622ddc1128b751f062dec5b388a71bda37d40da80d3002a00340e181ad03720ae40598d8b0392000419a821d037e3e8400c800116e22d9c4d5873314ca079419f40199e620bfc2cd85510782006411781e5019205ec3978a7d01c201bc1a48a931de63a847c98f71007d00661c7833709ea038c08b8111014d00360058b7716e212c40018b6d0012063c06a8b67044a005468081771bb204ac6d0813309fa003c70a85a11d6a09c46f08b751bda37d40da81f503fe0a5c0698f07009a15a40a4800d1a320e3c7c18b7b0032362c00d8eab018203c41238fa103d20dd432285b31ee2010c24781930046060c029804d01aa15a4185818f13561ccc532849309361224193801f0c66062c1178851035616c400e88fb080e08041d4816108b20e02011cf31008215540758efd0b6a0c342198253028900861a18b6a803f0c2c0c7805b00fe018c03c401d8b6203d200dcd011b1606fc6f68dd9018500661a18b70802b0c2c5b8851d005209b415c803b066a0dea007c00916da2dc41c78653009a03542b48472801b00245b68b71071e013406a801900122db45b88b75044a2ddc006804d01aa15a4185818f16ce1c9c1c78b7b114e0c9c00b800f06862dc2007c015009a03542b4830b14da2d9c5b8838f1356003c0bf801b03720ae40e4833e8037013406a85690616063c1c784b1030607a408c849303a213d419f825f00f9005600a844d038606e415c822f10a20724000821d01f60cdc27a81e30232038a00ac04d01aa15a40a4830b031e0e3c258818306ea045408f81190216) (ReplayFast.packedGroup 4 0x22de4325800300022de45b88b6d02ea09f40e081c4800700045bc864b000600045bc85090c5a2dc41c78b6d002604c2001c001045a00145b58b790c962dcc284862d00062da45b88b67071e001c0008b790a122dc41c7864b08e62db2003cb6f06ce14444538b6d026e0d6c2c886090af20284189400580022de45b8808916d9000e000800316e22de40028b6d009a09f40e240058002192c5bc400396ea00043168b7316e22db40af818f061608b42a3829906c613fc05082a116f2192c284855904fa05d40b9806b0af2076c15c836b00ea16cc0a482c105a6134c09e84a7140a08e2000c00716ce08940018b690e4e00042f78b7116f62de41c78b6d06962dac4538b7716ea29b40048e15057e02ac017888910fa050407781bd09ca014c00284a305621f8425540099a02089400085ef16e22dec5a28b79071e2db41a58d8b001637640018d1716ce2da427b821504e237b415d85f502ee36840998de1025613f418880091d6a07d45ba8241033207840698fa11e622ddc7c1801b1d5603047838f7101e2091c159829f061204fa004c007000608945bd8001168a2dc45b68f710bde2de41c7834b1b423e847988b4100162dd47c1809d0012385415f8011063e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000090000040400000000000000040900840000000a0000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000090000040400000000000000040900840000000a0000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000090000040400000000000000040900840000000a0000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 55, 86, 91, 100, 103, 110, 174, 182, 204, 207, 230, 234] 0x440000090000040400000000000000040900840000000a0000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
