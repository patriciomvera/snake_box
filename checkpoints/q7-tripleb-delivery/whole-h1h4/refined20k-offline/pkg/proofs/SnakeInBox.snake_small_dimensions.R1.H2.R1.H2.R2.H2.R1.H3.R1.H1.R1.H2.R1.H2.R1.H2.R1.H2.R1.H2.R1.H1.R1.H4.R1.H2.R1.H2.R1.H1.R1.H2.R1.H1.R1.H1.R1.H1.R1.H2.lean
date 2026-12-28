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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf56097813105510f4e5f28856879f266c4cf82a687970a645e6829487732dcc4ea824113b10ede19983b5882a10441464333871e0cca1d9c41b08320a321d8c3e107ce0aa21d6d007202d0c861908e6287530c8473043a78642397a1cfc3211cb90e0e1908e5a858f0b1c6bd4381858e35e21bfc2c71aed0df61638d7486f70b1c6b942cf859e35b21bcc2cf1ad50dde1678d6886eb0b3c6b34373859e3592173c2e71a9d0dc61738d4c86df0b9c6a5436d85ce35221b3c2e71a8d0d8e0058d3e86b70c746734355863a33921a9c31d19c50d3e18e8ce0869b0bcc66242ff85fe32d21a5c2ff19650c5e18b8ca686470c5c65242e1992e0c8c1708c8886930c8c642434796ca1b1a1a2cb610d710d065b18366867f2d7c1a5417796be05da051cb63014501565b18054867b23bc5bb4339964a1c0442b4337871216b2199c4b1093d0cae01e80f086531ed43db8b86864f04945b443219cae000472c41fb83f62db218ccb71077a017c1e242fb96d620b4607882a85f31c445ba42e79a860ac46a242cf9ac2358c0c8c19116d90b2e6a88bc71aa50b266be8d7f037f06fc5b642c79ade0ad46b841119a5e34b45df8d0281ff345c07f8d188017002c6948d171a320b1c005831b063a34a40888cd719ce33e4005831d05e634a40888d2b1a1e34446818cf519ca0c9c66a42c799d62eec67641119a32345c6668baf199d002e1948111063a33a418d8cdb0632332c17f8cbb05960b2416782e705f20b1c00590152026312a005c00b18b10b1e1638c6685f30be463842e785ce31fa167c2cf191d0b261648c9e85970bec6564111863a0c6c17982ff062e33f467f8ceb19da339c66b8cd9199a333c6638cb5194e044417082cb190e32246418c77034231d2088cc971922324c088832086530c7418d82f31a263454681832519f2339c66c8327998a32f45d48cbe864b340c6758bb719d90c8e1918c73055a31d2191c2cb18ed0c863c28b68863b33741598cde86370bcc18c8cc885e70c6c18e82f305c20b2c64c8c9b1926321c6448c8318ee067c63a431d862e32a218dc2ff196d0c6618c831705f632aa18cc2ff19710c5e650800319450bfe65782af19610bee16482f319390b2616782c919190b3e17382cf18f90b9e17c82e718dd0be617c82fb2026404462442fb8016315a17cc2c718c90bce16482e119150b2616782c918f50b3e17382cf18d90b9e17382f32022403c62342f380163152173c2c718c50b8616482cb18f10b2616782c918d50b3e16782e1201e403462242e18016314a167c2c718c10b2e1648c6905960b3c805900918810b3e0058c4e85970b1c62e42c985920b2c806900b18850b2e0058c508593317c163cb6318b5002e5af8c4c80130024606800a858b0024605800a85870024604800a85830024603800a857b00245fe800a800f00245f3800a800b00145cb8006856b00145ca8006856700145c98006800700145c88006800300045c78002856300045c68002855f00045c58002855b00045c4800285572d945b08b8285532d8c5af8b80854f2d845b28b7e851b2d7c5b18b7c8513002c5ae80088507002c5ad800884e3002c5ac800884d3002c5ab800884c72d4400542559672002a129cadb0015094656c800a849b29dc005424b94ea002a123c913000d091648680068483242c003423f920e001a11ec905000d08ee48080068467233c0014231919a000a102c8cb000507d6460800a83e3200400341ed8ffe001a0f5c7f9000d078e3fb800683c31f4c00141df8f9e000a0eec7cd0005076638f800683af1c7400341d58e36001a0e9c717000d073e38a800683971c4c00341c98dce000a0e3c6e300050716370800283771b5400341b78d9e001a0d9c6cd000d068e365800683431a4c001419f8d22000a0cec0070d1e00120cdc0070d1a00120ccc0070d1600120cbc0070d0e00120cac0070d0a00120c9c0030cfa00020bfc0030cf600020bec0030cf200020bac0090cee002a0b8c0090cea002a0b7c0090ce6002a0b6c0090ce2002a0b4c0090cde002a0b3c6630011058e330800882bb18f4004415b8c7600220acc6370011055e2ee800882ab176c00441438bae00220a0c4ef001104fe2748008827b139c004413b8702001209cc37f000904b61be800482370dec002411586f20012089c377000904361ba800482170dcc00240eb86e20012073c36f00090396195800081c30c9c00040db864a000205fc323000102f619080008177068c00240b98342001205bc19f000902d60ce80048167066c00240b183320012057c197000902b60ca8004814b064c002409982ba000204bc1570001022605f8004810b02f4002407f8176001203ec0b9000901ee05b800480f302d400240778166001203ac0b1000901ce057800480e302b4002406f80fe0002036c07d000101ae03d800080d301e4000406780ee0002032c06f0009018e036800480c301ac002405f80d2001202ec0670009016e0328004808b018c002404180c2001201fc05f000900ee02e8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xefe1df8b708b5b16b45bc460f95462dda306caa516ed18264168b6a8c0f209c5b54605954e2dda300c2c5169917f64fa8b748beb27bc5ba45f196122dea2f6cb0d16f517ae5828b7a8bcb22545b745df953a2dda2eecb0f16f5176e5858b7a8bb32c1c5bd412382462da2090c12116d1175e2f88b7a8ba70b645b742db85b62dba2e8c79d16d1173e15786ea8b9b1e845b445cb8f2e2da22e4c79f16d1171e3cc8b688b7b225c5b745a58f362da22bbc89116dd15c64468b6e86df002433643178ae215dc5c2403d807a2dc2065c36f019634dc69c8d2f1a5a044409b8d171a3a341c18b835399d6034c67640cb86a6345c2de85a501960c5c6848cef069e15ac164834b064616241a48c81173a320a2dec3531a2e16946818d07062e032e67580cb19d916ee78e85011e3d07960f28b6a8b73035c06a828c8b6f2db40dc818903f5049e0938b688b6b2de42d58bf30b5116262c48c9486a70d4c69045818b023f6a2d8c5811fb116961a98d2285930b24660456b8ad633421f4cec907d23b2a2b3c2af082a159a2d1cf1d140a3c7a2d0cb71077a044c1df459d876a12d425245979c7a0b3c71d45919c1e37b46fa449d893a2ed425343c187822dc22c5c0f1176203ba238c73f111910ae450888e87ef063c2b0436396e20f145cd83c080a7014c3628b6886ab2de428683248407080c5b6434d8dee1be43798b73096a03c2192c5ab17de168a18eca0113fa2e1a18dc99d13420c4e1fb8b7a81f303e45cd80f4860f0a6c14b42f38956134425342e7835a16ba167c2cf05ce0c4c5b642e7917a2da2167c30716dd0b2e2388b7a858f03f413e417388b228145b940ff855a1a7207ec17308562daa071cb750ac2156408688ff0681002e165858b058e0b3c17f8d5f05ce0d541a6800b05e60c6c18e8d3f1a5a3504675832501fa33ac6968cbd01c503f66628cd901fe33b46758d2f1a5a333466780fd0eee2da207fcce719aa339467d8d0f01fe34921a6c34d19ea0d8c0888d0a86ab0d8c08883551a1e349c0058d408b1706d46c442cb9b3a366c2c58d8b059636322c5c2ff1ab60de41c08371836a361a17fc3710b160d4c69382ff06aa34422c5cd3d06a6348468b8d191a7634bc5e08d2c86a70bfc6868d0b064a0c5e1708cf085ff0b841a68cf685c30d4c2c5859105fe0c5c2c482e08b230b24661458b8ad6334a2c4c58916d232443628c928b1332440298c928b0f39240038e4a8b0b3a0c0028e8489bb2dc474883931d2511ce2398b691e9a13747a744739e9a11cc7a7458396e2160c5bb8fad15963eba2c1cb6b1f5a172c7d7458196ee3f5c2a18fd48adf3fdc1628ff886b73ffc004900086ab0d3467d835b0ad60c6c66b434d86aa15bc164834c8adf15ac66a42c9997a025465f41b59afa06d46be82c916de202c6bf41b596d635fc0da8b788adb2dd473a88ff1ced15ae66680a1199d15a67618ed71db23b247658ebd17ea3ad22b3c08b0101159615582b3055108fe5bb823f04762a722abc9a70dea1baa2aac19101420a3a202c40516e1153e7c885751f2515365bb8aa318662a920eccb6903a607643cc454b880e0ff41544549830e147a19bc33716f1151e2a18b768a8b20a45b541bf837e202c5b74543964618345bd41cf96d21e6c0e785418f4e0aaa29fc22904560a3229ec3d5006a03ca29dc5b30b7e2e1229cc29d02d609fa29bc0f501f6229c01c8b6a8a6b0f54154803501f514ce30982a104f514c63b382f701e914be5b885b307f60f12296c22b010114ae14e822902c209fa294c0c916d1014e0298b6c8a2b145c28a828c8a4f2dcc4ec8c3313b5073e5b4879b039e1e5a292c3b1077d148e4ea8b728a432a7c5bb424796ea27e412389ee8a3f0a7414b40ad851e0a54056851d853e0aa213ec279174a09f228dcef1137e3bca28cc83d10722e1a283c83b10822e1a282cb6f100e213c4474503914e223a280ca15141e0aaa27fcbcb040113f64f98b7489f736e46e742a39c020a8c70144f994da2dd2265ca6b145d009e012805d004e132a27bcc150f4113d64fc8c1d13e504a60948b6889e32de428484e089df27745b941dd838e077415344ed96f2142427042d585aa2dba275c80709d31f6c3ea44e7941a2e1a270c5a316f10b067df82c11f8113365f082d4848f074c12344cb96da063c100412b96d20c2c09544bf82562da2092cb69175a049217ccb09185a2c3a050c0a105f22da225eceed1e05125e7ac82bd1eb511d67f08474890314242f7447d97f217da23bc0a906d717541b5446788ce3faa23ac4671fd111ce5398b7488e317e45ef85ee85af2dbc16b8bdd05a511be39186ea88d723e44fb446994222e1a233cfe505863f9a230c46116d11196428884f054d10ee4d8843a88c72244616889688c31e5c60f8798887b2dd453289f6887726bc153443796622ccc5c3443196ea27dc61e89f0848f091c155442f85ae2dba1dcc3b916e50b4e1698b6e88571f9c5bb42dd85ba2dba214cb6d031e07ea1f5c39507d508f64f7823d13e9109e0c7855888432c94583441f83060a6220dc83310720fb220cc22705b907fe0ff8b6c881b216c41d88c8881714241fbc62d0bdd0fd652f8a67170d0fb64ff83ec87e728e45188b8687e312e424f83ef883a107c14643b9877227641f6ca0305550fae1c6828c87bb18b41ebc09f051d)) (q (ReplayFast.packedGroup 6 0x1b760d684e082a7054c0a88b848db715c4615863a85bf0c0c16f46d99012201c15341a7851a14fc0d346d7859e02842e546d5831618620d3c165034e1862122c60d048a1482369c1bd035a2dac45081bf0b791b4602e806101ed1b3e146853f02bd1b360de81ad16d606fc28146cb8a1e14245bb85e3964217622a1c5e30a851b2616783030c7513fe5b5820d006e079a0ffcb6d09fe07fa363c60b0a87150c2ec46c5871e033c33946b985fa0c345c246b79172227423146b5866a0cb2359c02d019e06ac01546b1859e0c0c2b8451383121862288c5130a220a32104c209041a0aa2357c09308891ab604385f68a87150c5bb467796d60bbc0b281e48ce700bc0e0802a8cdf1cdc2e7466d87420e8c146466b94f629f4153466994f6199e47d863e89932dc451e84c916e519960a48663811e03d2330cf751f090e7e7b48f45073d197e77b8f128cbb3bdc78646599d9e3b9231acea51d71161e7528ebe8adb161c2b645d59c0e386a29ec53d1be1165e6ee8df08b2737746fb437b86f6373a0dac1b51b5516166c88daa8acb06d46d244dd9b2236921c1c3830cde3c8a1c1c3830cda3c3a1c1c3830cd63be21c1c3750cd23b9a1bac34b0b2e3b421a5c34b0b0a3aea1a5c4dd06960dd41c18e6c89bb1374753434b8aca0d2c3338e328acb15943328e1c8acb15943318e088acb14f43308df28a7b14f432f8dde8a7b0dec32e8dd086f70dcc1bd8dba86e706d41b98da6836b0d9c0da8d92885706f45b781ad038610ac5b544df803a006c064853c881b196c26f4007915e001c2064407880e26144c583fd0ac911be4d886f3055e2134387846e89d70ac453e884f09d5163e45f87068b132cdc479431596961b220bdc31502f502ae18a80aa8b0717542c943578baa0d5a0bcc5d502f101662ea8058814f18d4053456f8cb2163a1a8c65906a1089632c822485c30b8433b432385c2347419185831a690d9e17083670ade347a2c0c5890b010b0616086728d53162433946a79f1e3e7a352cf8d1f3d1a867c78f9c8d3b3e347ce469b9ede3e0234ccf6f1efd1a5e79e83a88d2b3c6c79746939e323cba348cf1b1e591a3e78c8f2c8d1b3bb4782468b9dde3c0a344cec51db51a1e7638eda8d0b3b1c76e468386fe3ac2190ce2706411a0671483208cff37f4708467d9bfe384a33dcdd71bd1002e0058dc68cf3002c6e246779a3a0d9a170c67705c233ca33bccef1a110d6e7f7835a87033fb41ad43799fde3fca1b8cfed1fe5032e0658dae8693032c6d6400b8196002c6d842ff86923652065c67706e20e041bc80cb05fe357233bc3491b3119d61a48d9686b73fc41ad44679fc6119a2c0cfd30b0119ce7e885808b633f3c2d846719f9a16c2160cfab058116267d482c08ad73e942c444979f4615aa1d4cf4b07510e9e7a483a688e73d1c24b84731ea5125e24b8f5e8cdf3c2c336cef50cd73b8c334cecd0b2f3adc2c2c4dd1d450dfe739837e86fb39c41be43779cde0dda2b6ce6b06e913761c184dd0b0a39a42b68e788b0b161474344dd89ba3a52190ce3906410db671b836c869f38d41a745879c620d2a1c1c6670706161c71785971c7d161e2c38e4c8ccf3864332ce050cc737bc330cddb0cbf373432ecdb706f7368c1b9c1b51b1d0d9e6998322836b160c0da837b06e635546988366836b06d46c045839a3615be6778d048593320c16443ad99020b221adc3ad06b615bc7fe435b86b640121d6c3ad0b0615bc7fd458386b6400a160c2c11f7a160c7da42c185823f1a2c4c5891f76160c7d9458985823f122b5c56b1f72160c7d8456b85823f0a1d4c3a908e63d5a1d4c4971ec50e9e1d384731ea90e9e24b8f60873f0e7c2398f50873f125c7ae437f86fe0e7c2b68e80873f1614747437f89ba3a721bec37d06fe15b473f437f8b0a3a321bec4dd1d350dde1bb837d0ada39f21bec5851d150dde26e8e9886eb0dd41bb856d1cf50dde2c28e8886eb137474b432186420dd42cb8e4686eb161c72a436d87520db42cb8e4486db161c729434f874e0d3c2cb8e42869f161c728434b873e0d2c2cb8e408697161c727434986920dfc0658d5906ed0d260da8d8486470c8c1be837506da355a191c1b51b050b261a7856b05920d2c19183490b1112ee7a184bb1e81196e5378b748a5b0abc04f852c82bf0ac40dc818902bd194615786f10dd5020615780870101193615780c3013e0202238cb6f168a11c22abc2af0e46155a274c2b109d117de157852c8a3f060c28f45f3966a109a20ccb6f05ca1062205cb7b164229ec58342d988162dea16ac32516f1002600484d70c9219b20f4cb6f05aa2f5416c40a380d6028405141e796d6079c5e181e882532dec2fb8bfb0be504960928128847b08f45ba446388c62dba060c2b3018117be2f78b7a8bf317e45bd4641905e2daa222c44516e518fe00088d68c7b2a845bb42c385862cf2162c2c50cd118ee4498b6e8c73223c5b7463793ee2dd2315c9f116e918964fc8b748c3b275c5b9461b8142028a196c00106591866158815e8887110c5b94447888e2dca224c44916e511362268b7289e70af4279444b88962dca30ac2af01010ef61de8b7080570ab4015420184022db21ddc3bb16e1069615a81a483fb07f45b645ab8b562de2308c5a916f1169e2d38b78863f001c18f43c5878a2dc21e1c3c316e1) (q (ReplayFast.packedGroup 6 0x217603e808904f501e603c807f04f502b60108019060a02b242dc1f105551c7e010801f0032147438f482f814220ba42ccf1d08be3c7a3cec021003e053a3b7cf711eee3e2c35386a908ce1dbc23a86710f3a15aa429c7690a9918065958600880b3b242028eca88033b2c764840116e120f67648bf51d9520ee5b48a6b0b9520e65358833947628ba1c9c39316e120c609682a88fbb37d470547099a061f72106c72f0e1100ce019820d03dd1c7e1ea871e8a3b0a7428e44c38f0e130a417c29f018120b6209860b0bf520ae2ac810d0ac120a65bb87e10a4104a65bd862d045a04a2413c9a9135a0a9a1c2c335070a1d62412c02f07790c5e0998135062e0f52411c57b17091f2670087c91c050f065b883c117d20efa02fc05f00c603ba061c0c3018a0a32410cf291f323ce47c483a709ab1cbc7bd44c38b6614ec30c84c309aa13ca408cb1f1021207e3518606903b2fa422446fd8dfa0aaa40dc7470e8a0a9a091c1211762048a36ac1b90da920561f68b74902703f42ef433d867a2dc2408cb73098e024c224450396de1b6428147f1832605f43f88b6e8c0b18145bb404980920492406c8a702ca2daa0f2cb6b0b860792405c76900060aa23f8c8a10db218e231ec7f116d9181631e8c270c09079601c81e4900b00d4292cb7107121492401c161053a09f2400c03501e51ffe17580ee8e931ccc3a487230ff51ff614b8bad052508065b682011742080a3fdc035098e03da3fcc1bf0c2109de17b82768fef017401d82008feb22ac45380ef00691fce01a82a88fe3011c3f7c30b03f51fb639f8b688e471cfc39147eb812211223f4c32700e604823f3ceb51daa3a8431a47398e721baa3d2cb7b0c662dd44d585da8eab2dbc32980d10ea915063d28540816709dc059827a8c3304cc09a8b84830305840c086188fc72dac5bb87e51596181a3efcacb0b4e0e245b847dd82220d9c3b38d168fb30ed438847d78ca62de21ddcb7107762fbc1e14771856a0aaa3adcb730eb6187237dcfb71f161a9c3ce86fa85ff0eb46d08b6d16d6363410882ff1b5236f234bcfb70df516067db8580897712ec34b439f8ee212ec1cf44979f6e125a239c4bb08e519d61d686748adb1c542b643778e2a0dda1bec71506f91a0e38a868286930eb41a447d5875a0bfa0dac2c9075a06d2065c3ad01950d2e1d6871505920d2a29ec3ad059214f21bac2c9075a1c541ba8ee48acb0b241d6856486f70eb4164837a86e70eb4164837286cf0eb4164836682230eb416481108cf7002c33d46a99f6e1aa2160cfb7058115ae7db856a8d371dc434d46998ee21a621d3c4bb074d0ea625d8f3f07511f4e3b88f6a8e5f1dc47b6472d8e5a1cbc153430f8c62136c187864906dd1f460c6861888332dbc18284188f9f12e402d47cd831e0a5a16dcb6f05b62ef416e47cb854638323e4c86310be0aaa3e3c78709e62e123e2c9a5134e0a9a0c5c18b03f515165b58641184e1512203cec9080e3b2a3e1cb79038213823e0c4b90f7f00bc07847b79c020aec701436586ca18921f3cb7107ce1ed601a83c28f630e2c1c8828c8f5f34bc3d68d2c8f5703f43f2827e8f47051c0a2853a8f4319ac33c82a68f3f2dbc0de830305b51e767cd8f831f0d1e6e5b586a31162181a3cccf910ed23e4a3cbcb6f060a031c2e9479585920eb46d0837a8f170efc3c3c3e307ca2e123c2c92514ca28ba3c1c093012a148a079c0f3174a03da395c72b16e91af635e869f01fd1e065bc85c3035a18423bec08d053e09fa3bdc18f04051dde5b785770bca1cec232477587d23af474f8ea88edb36cc108883b16d5193e233867108ea1dba0f4c0d105ca193c0f4467996ee2c7c470852080170eb433c87751b3e1dcc3b6800a8eeb0d2400547738422362a3b8cb791eca143c7b343ad9aa203f46a942c9859200f41d647158e2a2dc225dc4bb16e11dbe7fa835a8edb0bfc065476b80e601c407a4769956e2ad415547679a5e04dc696473d809a29ac5b442418e721cf4153423b848208ec3124761805a00aa0d9c5d10366172a3afc7a90f562e1a3adcc1909dd073e5b482ab0d82073a013c027008600aa16bcb6f037a0c2416b475986c20cb23abc13b08be0aa23aacb6f05d206c421747538c4e2e123a7c62d0bf5020e04d80828e9b151c0408087050209ea169cb6f06060b4a191cdb3043e36d2170cda109b90446170811106451d2e7548ebc8e8736cc41b8db48e833e4455b8f9280b703d402d80f0842336cc1088db489eb13d45ba473596d61f7c41b86088e57280c38685fc8e4b3ddc7c3472382622da2390c14b05511c7e04e80c08e3b25cc61a89748e37011c0fe41d38c4a074c2fa414f9a5e34b40a4c149029e0aa238cc1bf16d5185678a8f288107020c30a471796f20e6c37347159cca0cf473342d3837a0b4a389c04f0d651c4625a849e8377181c0dd86088e133dec383cf891f311c0e0b982a88df71aa42b584670ce20dc423a83808df3128c5f8849e8de737846fa46f196ea0fb415588f90c4917362e68c1d0b491bbe5b487a50e1a1742376c60b0bad1b9e3738b788dd71c3c2e746e996f206f427046e7837a1382372c989130e2e1a371cb770b862dac3f28acb0c190d0e06680cf05190cf619e834316e51b865b885c300720ef214ac29317960a5212ac255170d1b7e05081050b95) (ReplayFast.packedGroup 6 0x2dc425b8b85078a04fc254439f8ce211d2106c92b125a08321c1c92d10fa1bec46c4353925624841a983a6859324ac1a9892111860e7c38a82c9075a0e0c799476f925a1dba3cac92106a61e5234bc92d0d2d196649586588d1b24ac34644bd925612f20dac353036914f61a989210a790dee1a9892106f50dce1a9837282230d4c08844fb924213ea33dc9210cf5002e490800b1bae37aa233c92d08cd11d64968474927f24ac774493d924237522fcc9211ba50c664958eea82730f1418c81390a3913de27b85d08baf2dec2fc8be30bad24ee24f8bb9094d21ce25b8872806300c406b41cf96d21c9c53686ef039d0dd65b884b90dc10d2e490892b06a60d2c32c892f06e9193e49682c10c9d24e647182b30ed11b5e0c3829d0a921b5c1494937963e024c5b9456592420d4c2b284fb0ee60dea49acb7b16422232463c5db187e231a499c13b01760aa2498c08500c620c2497c83d1d6924b67ee86331fbd24ae76f892b1dbe2dd44d08ee092572dcc20b8ee0857737ec2c842b785760adc15449219b9208bc6e5491f96f2170c2d647cb9bda37e43e54037806e0efa030c06105511a6e34d84b91211247613b84629237289450e84ee923313547c44917924624941534825898e209248ac635122717542b649119bb20a8c6f087dc8caf0bbc3be44a3894a2fcc25142d3845e30b45b7865705a5243e4ce8b74921b2dbc32982d29217136406484a09213136406484a4920f0d4c5b48d190ece0dca482c5c50b4d209e15388270c7d1f163e28b728e13147414c436786a60d9c38448dd9bc637d446e484593322dd2421c4731d811ebe4218845054d0d9e1b381110f5e3462481c5c30b4d240630c81530b4923fe04a80930c3923f61f689e513d206ca47cc1b903820fba47ac4d1095e128225bc4ad096d152e764854b1d9523ce1a78e0b1c3d23c676487711d95113605b82a885b7089c16d407d888a01f422643a791860e9c1d6871505920e0c79b434f91860d3a2b6c8c30ad90db6461836c8d03230c340432191860c821a5c8c306950dd6461837490731ca441c48ef8a8e1772476c4c716e5035e06b804d005501a6034806d051d23ae02981fa8d172dec592899d0be108367548ec30ad21a14775868b1dfe1a3c78a84bb1e521a7443d820d0d2d10865bd89a3084123a65bd8b45135617aa472c5a31e11238e2be857f0551143e2878b788f3f17142a642d396de1e7c5d982d2907f36cc41f8db491bf3b244c58eca91bb0a8c70548d99ee23dda46bc5c50bbd202e2bf880a90b706ec42d860883972dd450181cb0c6d235630182c491a7271c4e185de91a3271c4e185208b8b17145b848b7802e00441f744f196f222dc5e984f0919f1cac378489d913a22a45c343b987722dca405c57d1015233604680fa8dfb016405443b98dfa0ee238fc08d0e3d22ae5b989ff115513a653e84e8815b027405648cb831e1562385c2a105362e1225fc09d097d19463858650909b0a740c387fc9097212c42682a6919304bc43648c796f622b42f548c596da0c0c0de8428918738b417b8e2a8197032c6d08da88f73151c58f84488f671ecc3dc82aa8fa308a428687d091832f6c13a48bf81ce042c22548bd8276046c225484986ba0cb2240c84710922dec31684130c961202213c62d084d22de28485ac916b1cdc39d82a6841f083c1058b8490e31bd42e7462b96ea17d461c862a90bb0aa428e809100f301e442e88710181133601f806103f910be78a8f891e5221ec26a42e996de03441748b6f099a10ba452cf251e4e168c784865c8d572dac35588a488d3282423448b394d2196c25048b1963e2dda457c8ff16e922b64d98b749157239c3ad48a5836e151225bc4b71709227e4dc852085af142c28680dc81b32dbc06c82d691372dcc2258bab0899226630b82c48e2f2de4329871685872ca4161467d8cfa37b46fc426396ee2c84290425584c609523c5c547163e04a2397c0d101a618e234dcd1706a6044234ccb710a761e2a1d4c3a90d350dde1d48698869f0d3c1bb434986923702065c0cb1b851a6e397869a90fb1cbc7be437f874e3c8479b437d86fa1c541bf8eb28fa70df4757447386fa3ab21d3c4730fa5037e79d83a681bb037406f4511802a14423d0c7a116ed0b7e32982e501a206f416f48118a8e20423d2c62d0f491f8e2e187e28f5318cc3e6418b8372062a37bc72711721ea42d246dd837e13b235bc6dd16f119a64d786688cdf211437b866e8ce71adc5b74395872a19ca1fbc62d07ed187e2a3861e87330e6443e4405809a101239cc9ad0e711dc64c2854b13161dc2411cf911f26153c41146d58a1a1b5236dc6db16dd03ae07581390ab51c1604a8b610e090cfe19e833e912f0cf45b088f08edb1db46da45858cea1612093cb69013a049a44acb77163e0912449cb250bb52246285888f8a1a0a32446c8470bb1222e5bd85150bad221e3ed8b6a910b14541964883963e2dea43ec50b0eb121ee79c83a690f300bc07b45118a221d6243bc03d0d4603da06fc0df051921d64ce8b7a90e71e1c1e2476189b212a225dc4bb0d31101606281ab0ec1100620084051709216642c8b750b462dca25fcb69024e2e8c25f487180e201d413d486d811a03e2435cf2510c71f4c79a847290c3008400c851d013a0a5242fcaaf1f2508866d982211b69)))) (q (q (ReplayFast.packedGroup 6 0x15d4385489396f6211c4494a5784262e124abc8af0be5230675485691d8624cc3428f1506321a544ab4277918209da52ac3430949294608d80e7148d22c645885d8949f134447a849d017e0d0a526cb850e160bac13d40098c620c340044a4b816a09d2523c18f0abd290e453872708c5290615483b100960f7a51fc343097212a251ecd030f29275e1858428929f22bc21343cf879e253a35dc1c113ad080605780b9040105560aa85790d7528ee18589f0946f0b843b9897894672afc5c34a319f4215aa50cc51d083d285e4ff8a0316ee06ec304885b07da177c41a8b2b0639284610b81fc90bf217c7c84a0d867e0d441b44079811a01e2504cfa109c208340d68a0912b5148e35e82a683bb14840ee8522941324446c582e0869f0b846f287cb12220d3a4fcc7e10f3d240e0d6890293ef201428e498d9d52165c2b48913131a06aa4fac0fb05d614ea4f9c2f7114e03c2417cb750bea13d4502882e93771da44dd49f18c5a27be0c7828e93772ddc4dd83ed0fc2177a3e6c62d0f99279e45087af0c711f766f087dd12b50b9e2e182e6899f16fc26742e18b0a0b842fc494796d2279c4a349eb915e17d24f3c0e702260f7a25fcb69025e12fa4f1cacb0b5927860df84e093bf1f0c4eb84e093b7063c14b89db08511ac605086b115f217d24eecb710d62147c154804b006a10a42cd852493b7012c28e439196d207040dc828d0b720e424eccb77033206743f0885b0bbd275e0dc828c8e9f14245b8864b073613842d681b911f208b425c864b07360fdc213862d031e1d3c0ad80bd060e0d0c25484d709a214ea4eac3430df1274e02786c493a30c7c4e6c21304320aa24e4c8471142271a093cb69025e049a4e3c639184617924e1c7330c712706705836c868f19545bc4315862a0d1a483cd03120d26a676b831890fb3c4443e493b96d60bbc0f2441d897224ea0d5cf7112663c5434984bb03550e5e1da89a886f30e5c20e435b86f20d6a27ec5fd186a13f2410c69d1df61a5c78b8820937f08bc42385ee905b08b441644cb8e7e132a4dccf2501bd1d861c7891e85b72dbc18182da85d303243b041b196de06c417449a18fa63b023e8c00307d9180e30189a0835f06bc3e8424384860b621bacb71071e0dd21c0c0d30e7e23245b4437186e20e0243ecf291e4a21ec43e49b79a5e1ecc69644e58c36103405584e4936b044426e49b39dae24ca4d6cf070cb926a6258893a93130fbc18943b9965e0ee21a9cebd12e624f43488efb1e2a3c447948f2501be0d4c4c449a7807212e407849a58c16024c13d49a18bfe18624cdcd2f02a634b246fc2a1053621ca41ecf25107a3e623e4c973127e237c31a87c91225265e06f83a890fb218c1c1476f84860f721ffca030c6d08e638583ff04711a360c687fc87bb0c2c1ee46839f22202c7c941ab9df606aa340c87d0edd107620e875886fb1a041be432186420df2233c3210d050de6233837886e3119c1b8431986321a3249ec3191e0124ce18c8efe86930d2449e40cb819624f21b6ce2506d917e66df85f8898716fc261484b90962dea29bc2f70a6d199e4cd8666904b20945b848c7918e2dea288c0110a210b7e11382de8a87143c2a149278726249a0c5c18b16d91bde37b8b6880ab014c02a417781fa05da1a0c8af0681175604489328adb17542b646bb96d2186435d8b84932b37b43e588dd069f388c70f836d069d01265b4813100911936043864c930734bc6968983029d14b67948f071e290e4604f812080630e44018408b811614b24baca530c0106ae7948f1112e900c60d5803092af12ec794895693270a3c03a8296932337b446e423984721472171cf071e210b6e5b782e305b51c1e34e8706931f13ec2c945d58a7a0a8c2ea484b90961a2a17fc2ff0bf126362c38972927f3b5449f498987520e0a4b8cd2f1a5a25c40a7498787620d8a4bfc97f0ad9260e00287b2930321f47c4434780a60d1a4bfc5b10ba90eb67648ecb11be0eb241ecf8901be13523f3c93f107a1f9a183c2fd060d25f6711836c92f73e444718f928daf213436b483180ca20c24bccdbd0bf125d643d8f2509aa218c3b749739da624fa4b8c2b50f6508e61fc870a846f08dc11c828c92d70bf418f434f88e60d3c106441996de031c20c496997b60a424afced70d1e0c6425d8eff0d3a3c544af491589f6378a2d8c4fb0b2d11d62d884748cb3245432c49678c6a23c432c49639d563af24b0ced3127e3bea4afc8210d2d2576788886a92b7387c1a7495989f6378c6fa495790f61a7426a8f891f3215ac32744b796e20e1c25b8787078521ce5b8838710e51c1e383869692ab3e4449c8f92818b0134062839492a722d415388d58d8603fa390c1450e411aee1808326862b0c5435d402b805e00aa267c2f5099e23524a8c2eb063d253e153866f8e1e19ba4a6c3e91d3d252e31a865892932dc425c83bc8247048c5b4488d96f62c94446494787aa049228cc519106a0aaa4a2c09d0551250e76486e51d952506150829b16e212dc09c48cf96ea29b4467492d859e0a5a256c4d3095a1282495c6b90e160a62490c1c7054d199e470866691b30a6c14c43b991560ee23e8c1650fa1230e47086688e2b18cc31685dc856f380415b8e028df729a451746ed96f6104c376467185660aaa0d2c18703490eb64c282aa874f) (q (ReplayFast.packedGroup 6 0xd44212842300d605c40b68295051e0a8428e82cf006a290c34c814d01e505de557889c82eb0b7c0408295051e1b3c12f851d04b20b3c52187ce82e322bc70a8dd90cf60a8c5bd8b750b463c1c7e486330aa63e447d087811b1637b43ea867f0196119c6f28df91c1a25f42398687097a1a3c25d869d0d520d6c1cf856b1f323e2426a887b1e523c544998ed71d863aa4536895b0c562444170811106ce345c681878f1485054605f81690c8a1d3c5ba8b7b133a2dc44e9806716ee2c7c3d9823f14a212e40c7833d0be6291c2ac85db0bba189c3c0884f10a229ec33588b50d8605441f183df009614740b88b7b16ea2674216833f06b20d441ab817b084a1884211861f002609f405a817682e3129448b86bd02ea03fa0a8cb770e9e2dec5ba899d163e019c2f985dd14f6176c42788b510a219ac5b88781031e15643138a47017e05a432289d30f6608fc528800909720cf40a88b7b16ea2674216833f06b20d441ab817b084a1884211861f0026021c537857302ee091c5204151894a29a40fc872b02e20e940a8805107bd05c60b8861103721aec0bc8087087e2932123c29f04f902fe0b486450e9e2dd45bd899d16e2274c0338b77163e1ecc11f8a51001212e40c7833d0002005c05e80bf066a17cc5238559094a176c313873f14d21e04427885108ca1cac0bc83e307be012c48b89530d7a05d601e88cf127205d41df417996ea29a439f84b903f205c414d82eb02da028411e8179011a1e0c5208a1d056a1af4155417994de09fc31080b502f205da0fcc699007a245c4a9416d85fa23620b4c23f16ee019c0b480d3019a277c3a78b7b163e2dc45ba899d067a000405e80bf0be6291c24e85db0b5a213c4288465074a245c1ef86bd0096233c49c817482d31d3c5ba8b7b133a2dc44e9806716ee2c7c3d982df047e294400484b9095202fc216833f06a210942118013055e021c0358a51067e0d5c310835902f61d3c5bd84a10e7e2dd45348b7713c62dc4173818f067a07e4457824702d205b430f816f052a0a3c14e82cf02ee2472123cb7b16ee2c7c0c786e70ac20c1c14a85df06d907e6528818f048e0f8c16a83df009607e438441758fc2235a0b7c17502da05a40b78b7b163e2674319871506ca19ac2d68a050d861f1c3d18901029a0aa41678a1886db0a7c14e89f6847f1d3c5ba8b7b133a2dc44e9806716ee2c7c3d984b9031e0cf432d84d909a2135c11f8487091603344f18f3106da22bc05e86e70d76158418385df0b5d0db63a78b7b16ee2c7c750818f1f062dc45ba899d0b4617cc52385590bba1cac31385ad13be0ebc29d83351de2164211fc2df1c2a136426b84d10e9e2dd45bd899d16e2274c0338b77163e1ecc25c823f0c8a11fc2448f3107b21d3c5b883e91d422ddc7b8865b1a2e04442e58dd90cf619d40658de50cfa119c5bd8b1f1f062dd44ce85a31e0e3f2405e83350be6291c77885dd0e563e843c08d8b1bda0b8448887cb06da256c2398ea90d0e15a425e89330d1e3c5425d8f2910f613547c486a70d520d6c1cf856b1f323e4c4118a87150a2ad4405885b011a051429b45cb847e2dec58f818f16ea26742f985590bb617743138781109e214453d88b502a2184435d8081014218ac1e88965077e0cde01e895282a30cf42cd85c5075e16cc29d870b0d720a6447580a1047a172c2e4886502a227642a080f2847f196c3a78b7b16ee2c7c0c78b7116ea0cf44f1833716ee278c5bd8b1f031e2dd44ce833d000202f405f85f3148e156424f85db0e56189c39f85ad109e2144232853b05fa0a6c14c80a10bfa245c11f8784866f091c45786e70ac20c1c19b85df8b7e16cc29d85750e16056c16385de8dcf063c31386330c5616b405085bf0b6624aa123c9e305ce1d3c5bd8b1f031e26742f985590bb6177431385ad13be214429d83af010e19ac14d82eb13e603c43d5881e847f1af44dd40678e9e2dec5bb8b1f16e212e4750818f1f062dd44ce85a3067a0d1c5a282d305aa240c4f18f31121616b40dc85bf075e16cc5278067068602f405f83350be6291c2ac849d1de217c431386310cb62e14395859111421f942ef81bb0ed1019e1a3874f16f62d145b882d50372293c2d685b3075e16fc5bb89e312062c7c52889d309722dd44ce833d076e1be425080bf0cb6135c4ef833f00de01ac033835713e618844ec86e70fca177c13181bb15e21cac11f82468dcf1c2c5378627052916463738e151206362c3ea80cb0016345c08882e11bce19f423385ad16ee278c7b88f071f9237641758de11bf616444be847314e237b45044a719f261e64543880b037602343d188a701dd08fe11f885a94df187c526428b96d20c2c028818f01921364091894707be027c05e86bb051a081c28680b901621584145815e8bef196c268847f0aea17dc2ad80a114cf22bc31b4a59831e181438a8561060e15d62bd857517091ece5bd822f0a7e176c05e85f280670a8c6ec83670cea032c6f28df91c1a25f4239867b0cfe119c3f080fd031e2dd419e84d909a2345c4118a5912b624441708a371b1606d40198d2f1a5a23fc4ff87b28067063c17786570a7200cc1548a6191c6297e073855a94b33e0c5ba85a31e0e3aa42b48ec30d0a0c6434784bb0d3a1aa41ad839f0ad63e647c484d510f63ca478a89331de20f6421f855b058e) (ReplayFast.packedGroup 6 0x196c53484a4848f2ddc58f899d067a1e8441480fd11fa1d6c21f8439088209e414e829f0a3a1fdc2924175806606fc3a78b7b1f9220244038fa11b42036c1178847185a21fc428886f11023854232800116e2019c5ba8b77133a143c58f85dd0c66063c08d89db06160c3412385a71bb2345c0888675019637946d48a370f9637b433d82a30cfe25f41be83e91222256c3e98687060e14347c1833d0c0a3dc42d18f070972274c1a1864502f63a840a88ea9052a15a4035809b063205d434788af0aa218fc7c8825f102e203c6c58db509ba13ec2cb89130b0e25cc49e8f151e520ddc34e86a906b60e7c2b58f991f12135443d89231e61097e0438633067a2ddc58f860516ea26743d08829058e23f421f85f71236129212cc9171071091e319850f067a2ddc58f860516ea26742ca85c50b7e0eac1d785b30f4220a407e88fd031e046c183850d067a274c1a1817b01e6039c13e8295087e0284035809b09de127c0ba8a1b14cd039e28e814d0e15019e5b8874f16f6036c019880908ca0004437885110fe30b41178807037e2dd44ce833d0ff217142df83ab075e2ddc3d08b1f0cd603f43f085dd0c0a29440af8633031e276c183856106160c342bd8ab50aea23f40e788ff00ce0d0c07b40db8066201c40481bf18561d3c5bd8b75133a039c5b88033037e1d3c5bd8b75133a168c783833d068e22244f085a71c2a143c5bb8f710b8a0eac58f85211f061f941aa8009031e036c28789d3068605ec29f80be81cf091c0738b76848f143c458423f831e1582073cb7b133a2c7c2ed85d90be618cc53d866b017a039c45a82af0d92276c11481f8841b2da4185805109b216e41c883270fd2018410341f98d760a340278428834f1cb431c4177842e0aa20b8c4d109e5046e08d8a5e82d30c2c1eb4123859e0c0c52140678f460534471403396e21d3c5bd8b750972274c004812316e2274c25c818f0e9e2dec5ba899d067a019c28780db0a1a2ddc1468343163e18140198847111a1a2c3f28347168a18cc13186f90b8a01ac0378151052900ce033850f067a1d3c5bd8b77163e181406d850d06862dc44e9828d1ee2002425c818f1f062dd44ce85a31e0e3f2416f853f010e385405f85dd0e2a37b45988b33060e3e840b486450b3e16540a887a9052a1ff416780a100d6026c5218d0302ea22bc0b88087067a18147b88b7709723a840c78b75091217dc1e48f3113fa0efc019803d007214845628abf063a22740bb4171894a1cfc53486730aee06cc2e88637115214dc1f687bd155a10da0b4cb750e9e2dec4ce80670a1e3c1c2d18b711f06063c25c89d3001214345bb8f7101b60a341a18b1f0a7e0b7c70a80bf0e2a0c1c043833d0c0a05c40358295051e0a840a882cf075e14ec4f9816911e905c616f8e1516ea1d3c5bd899d00ce143c78385a316e23e0c0c784b913a600242868b771ee2036c1468343163e14fc05f8715060e0cf43028a3f0102134404d817107b2156a091cb690516014418580c909b20e941f283e3128e04940918133013e05e40bd8b7716f62c7c4ce87b30b5a19143a9884c82f7036c4474179868e2d144854177883619020bac55b023615fc2ba84d1148105c62bd857f11c614ec40241698e7e118a0a8c29f053a149401a8a610a3902fe6ec867b05463a847e48b7b068e2d1416983b71e62242c37c88f51f42240c2f88ef11a2e01ac6c58633022205b414a87d51bda0b8414f829d0542032c33f8de70f9624441d8853b08ce25f44ad83bf08e6083401a897a80cf1d3c5bd8067017e27243eb86e8817f1d3c5bd8b77163e019c0048b7113a612e4750818f07d22dd44ce833d047e0b7c3d98e1502d2191405f80c9019a126c2488d171e621a6c6f681510d761b3c07e8175017e03345b889d30e9e0fa4750800900ce0b7c70a81690c8a032468b849b1e62124434d8b7b01a637b40a886cf01fa2dd44ce8b77163e1ecc35d83430302063c0d3823f1ee2294425c8f83067a189c31987150bb629ec30884650b8a0e942d988d702ee22bc0b884f51de2280c4ff8a05087e110442d8a4d05ee13cc0a6885c82ef2dd45238a41156e02343d18a6d119e20bc4b286bc82eb232c2b08307115e18442e288d70bbe14842bd8ab3155e0af40ba84f516662bd444e89c682eb16cc5018a0510161e8c3e341518546376433d867f08ce19d40658de51bf238344be84730d0e2dec5bb8b1f1ee2063c7c18b75133a168c7838fc9017a0cd42f98a470ab23bc42ee8627097a3e843c0868f1b1612ec170891112b63aa42b4893303563c544b98f2914da161c43d872b122613542cb8f890d4e1aa41ad839f0ad63e647c9854f150e2a1455a885b1336229c51e40bf82d219143a78b7516f626745b889d300ce2ddc58f87b305be08fc52884b9031e0cf405f8151115e05e439f8a69092619cc0ba8b7514d21cfc5bd8b1f0012274c25c818f133a189c31987150f4a13d4395862b14f61e044ff8a0501421194040816d0d761b3c30880fd0d8617142d988d70f8e216c432890082eb15840ba80a10c5618dc5988b33140605dc04d89dd10162bd4302417793fa1e045bb86bb0d9e184407e85c511ae05dc50b417982a202fc0b486450e9e2dd45bd899d16e2274c0338b77163e1ecc16f823f1ee2294400484b91d42063c7c183e91e6212942168ef1067e))) (q (ReplayFast.packedGroup 6 0xf4425c83e70622238c1f0836312820ec405a857904fa09fc0b383a687a3156c457835f0862147415487a9056a0b3c47e416f87a201ac14a828f053e0a8414e851d059e0ec41af836307be156c2df853b00a6175421140e796ee08dc5bd8b1f16ea267405f800905be2dc44e984b9066e29a41e2818f006627841e380e716ee08dc5bd8b1f16ea267405f82df13c22dc417389d3078e278c00484b9066e29a41e2803309a2120c2458421073216b44ef85bf0b660abc04380810e160cac07a83650f56181c42787a110ca1b0c36f40e785aa16b40dc85bf0b660f4424a8153115e0d7c1b089df055e021c03583d90a6e039c14a816f0dcd108e48084f287c316fc29d879f0e16056c16343d98aee0b3c1f3870882a716cc2df80bf16f62c7c4ce89d3078e002425c8a69031e00cc1ac8a470ab21b0c0ac8153007a249407f415381e612dc30c815302da02842e443d1873228fa19bcb77046e2dec58f8b75133a02fc0c78b71006612e44e98009066e143c286850b0e2a0f8429f8343051a0c1c47a806b052a0a7c150829d0a760ec41b1433796e212e44858d17046e2dec5ba80bf05be385479882a31bda168c7838d0306ce278417389c91b163764170891112b6108c05f823716ee2dec58f8b75133a2dc44e983c713c2002425c818f0066196c26883d907a20d642ac817f02fa064c37383bb12ca0cda211c49d0942033468183670cea032c6f282e71b161f2c0058ded0cfe25f41be83e90fa61a1c004818f1f923e842d689df0b7e16cc1b08411148e15647788159133612f43ca8ea1131910865bb8b7b163e26744e983c700120b7c0c782f705d60bd42bb82cf0b5a16cc29d841b8e16189c14b43e1873227521e3cb7b045e14fc2ed83610be50f165bb823716f62c7c4ce80bf031e2dc401980d30e761cfc39b88f50cd612e44e98009111a176438a849f045e1194183800111c218141f0850d051a01ac14a829f05420a7429d83b1078e00d41e282a887c32dec5bb866b0bb208bc38a818f13c615842ef85ac878b238c1e243d7897a1a3a1bccac512e90c462d983e506c50ba632184ce846f08dc5b48b710c9603141748013002e0f5a174c4b907de0ba2179c31106dd090e0018798846f142432589e116e212e401983e713a62dd405f8379046e0f84179873f14d2090c213862d115e0d7c28e87cd0d620a52121c0330c96138447c824285e700cc5b883790c960bcc00989de87c3274c1bc82370c960c6a179c64b06860bca1ebc51713bd0f161af855a8757026c14a415596d201440928135148e0f7c0aa831686db08bc29f86db03820b3c21443658bb61b6c16787a882eb063c5bd85210bba176438a817501fa17cc117882b095e057c1b0851d06860a3414a806b09490d665bd88cb0be61c542ed88510cd505d60ba8a5886af256c77888c0869f06b41048206867f0d0c24f43278e8620fc15542d391421f943044279861616da0bcc54d048a216a072c7d512f236846d440bf84f22dec19f88ad02f2143c6168b77163e17c431980e50a1a0d0c7b88f83168a0e6c1a3803316ea3c1c2d18009031e2dc41ba84b913a6128414682af00d601bc14782950606385405f88a10fca0f4c37f82d30b320f441b142d38fbe225433c854d04ef1b6442d421785ee09da0bcc27916f60e6c1a38b4502f22da448584b916e105e67c1827916f60e6c1a384e1035a362c3ea80cb00161f0c19f81b916ea168c1da8ef11e0e1c5c70a89e1115a3e845a28f3116862d047e4803316e212e45bb8f7102f2345c08882e11bce19f41a78af114fa29ec45a86730f9625f41be8ea107ce0b4c13c8b7b0e2e38541cd834709c206b46c584b902f2345c08882e10faa032c6f387cb12fa3a84239803307ce002c33e837d1bda3f245a28fa1067e27842d687c303720ed47788b750b462ddc7b88a7d14f63c1c1938f3110ce368426e8351141226543f187e5079e13ec01e86090d4636cc1dd8d03042e0f840a7856485a7118c1698f911f2625545598aaf063a2e1c19484f514c625b42d243519f26255454381ba869f09e45bd8b7116ee2c7c1cd84b9068e1f0c19f8b75115a30b401985f107ce17cc31980e106be277c29f851d00d60a5219fc34704f22dec5a28033067e14341cc83430df212e45b8433f868e09e45bd8b45073613840dc80330eb20d0c37c84b916e109e6284827907360d1c27088f9068e13845a2803304850c9e2e285ac84f314241a3839b04f2138447c849d0cb62bcc019839b09c223e40dc87c306f2277c1a18237010202844a7862a84f3142413c42f38736274c1f842d39bda1f5406588a71142340c6ec8367069d0a2e3938d0284f30e6c1a3827911f2138213cc3470c5a0b2a121c51104861aea12fc79b054d091e3c3853b078900ce1cd8032834f2dec4238b45084105ee32985a682eb08bc2ec40798a3a01e415441518b92308c2e34067914e069a019c06716d2014401981bf061610a206dc30b0851019e033850f16e200cc404874f16f6036c2328001108e21bc428887f185a08bc40381bf16ea267419e8b77163e17743028b31166618cc286818f0236276c185830d02ea05445bb8b1f0a1e267419e85950b8a16fc2d987a1105203f447e875b087e10b422082790e1609641794151848e2b1455f875f0972274c1a1815102f60a5403580a10ba2) (q (ReplayFast.packedGroup 6 0x20439380e716e2229c1bc836510a20564457816d14f62bd433587810db213d43518545148619cc50189ff140227f445d8519170d05b611b8b7b017e2ddc58f813901021c9c07382df06ca214442381550012063c5b889d30bba1c543d483070ac2048c3fc86d90b8a16fc47085df09a205d20accb7716f62c7c5ba8727031e229c1bc83590be620243518123148619cc3c08299117615140508a6d02b1059e5bd8b1f16ea063c39388a706f20d642f988090d46048c52186730a8a0a6445d80a102b32dd439585fd047a28044fe8519063905565b884b900660f9a09cc23716f626745ba408196e202045b480c516ee08dc5bd8b1f017e2dd44ce818f06160554287850d0a161c5429f8139051905565bb823716ea02fc040804916e104e604f828e824311942ec404996f62c7c4ce8b69018a0f1c18580510192136400484bf0092048404f815516d21364185805106be0d841548391027105560aa86450b7e16b209cc1810519039e11383c70022013c1b6408181ce2ddc11b8b7b163e2dd44ce80bf031e2dc401989d30012191409c850f0b2a143428585dd0e2a0a341a1853f060e056439f8a690926020c040864d06220d8c43983b101420ad42bc851f0ab60b3c45788fd086105665bb823716f62c7c5ba899d017e04e42878b710a1614341a189d3051a14fc0c78715060e039c2ca8645001212e4019831106c621cc46f8295013601ac1d884a50af20f242ad415385de269a09cc0e70c8a2ddc11b8b7b163e2dd44ce80bf00120b7c5b889d30972063c01983c702b21cfc534848902da00cc11b8b77017e2dd4073815909260e6424d8b7b163e26745b889d3078e191400482df097204e4073815909362dd4534873f017e08dc5bb8b7b163e26745b889d3078e0b7c25c818f00660f9c0a988af06be154c28e87fd06ca0a5414b80a1059e18ac21881b311fa2bd449c89f882a71cfc5bd899d017e2c7c1ac880902a504e63fc89c90b6a1aec043808306220d8c09c83e3076202d42bc816704fd05b62b08a470c661c543d28627115e0d7c27a81e114f621443158a05054e1b64050831102da0f643e388650d8624020b3c2eb1709056605f823716ee2dec58f8b75133a2dc44e983c705be3854073864500120a8c68183670cea032c0058ded0cfe063c7c185a31e0e3f241f48f7100663cc40ac88af1d420c441ba84671b160b846f387cb12fa11cc343817f046e2ddc05f8b7502b20d7c5bd8b1f133a2dc425c803307ce1474188836113a60f1c07386450012063c2a98307052a0cdc5bb823716f62c7c5ba899d017e063c0ac835f16e212e401983e70a3a274c1e385530ffa345c14a80a1060e3a8416f8e151a060d9c33a80cb06ea362c1708de70f9625f423982a3001637b433f8467115e3cc4073864500123e0c7e48f710b8a3e840b3816f06ca211c11b8b7b017e2ddc58f8b75133a2dc44e983c702b20d7c25c803307ce147416f800901ce19142e28f711f923e0c6f68e151e6222bc1518d0306ce19d4065800b0cfe3a8423383751b160b846f387cb12fa11cc0c78553060e0a5405087fd1a2e3e840b3816f06ca214414b82cf07d21a1c18885a31e0e3764488895b1d5215a418c835115ea05d447088e70db225c42bb86730f2a0bdc45485971226161c4b981ab1de2024c29989c50f562e1431b854d057a2abc12a435196ea29b4315433786c621cc2bc83b101361aec2da417f9f2215843198627112613d44cd8fa11bb22444502895b1d5215a418c868f09761a74354835b073e15ac7cc8f8909aa21ec7948f15127a25cc53683cd0b0e17d41b189130142165c0b687950986345a0b7cb77046e2dec58f899d017e1cec39b866b0bb205d4470846482cf340c1b383751b160b8425c83e71d4219145ba85a31e0e196c268847f0862091c41189ff140a056c2bc897105521e5404688dd089e0d5a0acc0bf046e2ddc5bd8b1f16ea26745b889d3078e039c32280090972063c0198359148e15642f988090e76056418886c3066e02fc5bb823716f62c7c5ba899d06b200cc5b88fc91f06063c073800913a60f1c7988a470be615640ac88931f420b7c70a8ded1a060d9c3c08d8b05c224444ad8675019637646f287cb0546002c33f897d06fa1f4c0b386c31d4212e41f383110e2a1cec404819302fa05fc32285a31e0e166c536816f0b8a12e47b88b77002e0e6424883b51de223044bd8351011a1e8c29b416f874e03341a186cf030203f40b7808d0f4620bc4b28953007a1ffc25b43a78b8a2dc425c803307ce3a8411b8b7b16ea267405f8b770f023e8439d88091e622c7c4e983c70012063c7c185a31e0e3f241d38513030203f40b7808d0f4614dc43b8606874f12942e28f311ee22ddc146859d010e01ac778816d118214ec4bd8351028e14da19bc3bd10e600f40b680ff014229b44b285f482df3a845ba85a31e0e3dc44bd88e30762230446b83bb1de2271401e84f512ca03fa0b3c4b907ce0c44750864516ea168c7838f7116ee196c2688487048e1c2c175816d01421dac2fe897b11c623047788093138a1eac13f88d7016a261a073cb75066e29a41e28b77046e2dec58f899d017e063c5b880330972274c00480e70a1e1434285888d0bba1c5429f828d06860c1c18883e702de12e41f380870012063c5ba84d909a2120c04080830142) (ReplayFast.packedGroup 6 0x279c5b74097856a16ea036c4c316e501665b68b7902b228a404b8121045e034c36d82cf00da03745108495144a126c245847b017e0324067822d0a7e2f6c5b88b73012a0e4c19a86b516ee111422588af117e151c36386130286176c53e85ad0c66245c2d9836f031e07142b08089052210c430d81d508aa02a4405853b00b2160c2c6801b042601540fe41638c661e9461f85ea82b304841168b7a824303345b88b79093603741c985ad0b7e02fc5b980d3012e28a409086db059e025424a8a25091611ec0ac85470c16176c31988cb031e22fc270836f052e1aec11c851d066a1ed20accb7116f2126c06e8393017e2dcc04a849508f6111419a86bb09c1050e2a3860b0bb618cc1b088ca82432de424d809701ba071c5b780bf16e61bb4427891681bb2de4191409982422dea04bcb6d028603740ac8099012e1b545bc415b84060104226415996da126c1c986e882872db424d83930dd2142c5bc40bf893613ac5b580bf092a126c07e835f09ea135c06881c709360e4c4f080d3145218e45bb8b1f10aa03f404a8a25042e050c31985e10bb5050e0a188af1195050e70a80c91a2e044433a80cb14520d446f388551bb21f2c4be8b6f1bda24444ad87d30cf60a8c33f837d1b42025407e80d30c72085c06780cd0d9e15c416782f716ee2c7c5108a250936122c0ac87631a060e4c0ef8fa10b5a232c0b18299031e0d845ba8f0703960dbc5b58d8b0ac23ad42d187e11032050c0ad89171d823a841d68db5133607143428ea91dae10c42fa831913962bdc7788fc906a50566160822d0efa13ec28f8b770fb61f8448b81c502b2232a27dcb6b035a24ec5b844f596f618b4165435f96d606b449d8b70817f126c1c985ad0b8a24944918b771452288451280d309ea2c7c06880c916de2da423286db059e22e40f181c5017e1e944f088cb0e5e22bc4548b77092a126c27d8b1f0cd6071431b87a5031e2dd42fa88d30ac227f41af44fb859618b45bd40bf96ee2c7c2e288d1162202fc31788cb115e18da27ac49509360b2c3168b7a89d70e4c48f8b7083c703445b7846516ee2c7c2e287a10cd605b415884eb0f3e2c4411683430322078c3178559051e0a5c28f8555115e01d40ac44d789360e4c48b8b71123e221c5bb415986ba2dd40ac8430899f078449040698c66063c03444c38c1608b4059cb730126111422480b3022a01e2201c563179a157a0d8cb6f0ca606c203dc39b080501c603d8071052102260448077052112fe32d8a6d0a52128a25bc64b0c5a20b2257cf1f10b21c0a253c64909ae129a252cb690a820aac38685c8890f06b45b5444f866a1112162c6450589111e0978662888322f445f855e86630cc4424443f8552082410f82fa88732dcc309845b0fd510b619a8398884b170c1e0442396e6182c2098444884308b41834041840601040fd4403896a24221fdc3430f820a321f3cb770fca2c8412243e18cd62dea1efcb7906aa142c14643d9908e2c842f843d1963e0b021e6cb790372145c16a43c98a1e2dec2a185d9163e110a1e3c88505190f163f28b210c190eae5658b76874f151c59085d68723029400f807884fb168c77940a58a3a0aa413e80a50ff90cbe1978848866f0cdc4ad43799e4e218a1b6c30b0f510d9619a833b01860aa41ea87fa86c70c2c25f4239853a0a7c11c83fb08060aa2131c7e504c50d7e557843686b30e243c0427996da014413c435796e6207422343518cea2db46d08da9146d0afe17b822f057e18e20d2c2a90a3a069219bc3670cea36a44bc899086471434285834286233e6411bc56b046d0b065bd8b451346176215ec5b901150a8629f851d07550a665bc850b0d6d09fe536870d13f5035e146866d01ad095639b86da846f0b04327839f068e0dc2106c69d1df61a5c788883c82ef36cc6da8b6d064605da057c0bb015e0a420d5cb6f05ca089c3cb417f947218020bdc0d301a2118a0bac8af0ab100ce1cd803282e31b644e4416d96f62c7c0b6416f837a05ea0b6c66b0bb1059e4cc86fa82b31f441544155914e270a073c7330d9902fe44f85d88093060c508403396ee2dc411b8033009102062ec85dd045e1ea2024cb7516d213640288b7b163e02fc4ce818f06160124287850d0a16176438a822f10c2147c10683b106be0f7a024c0bf009100ce5bb823716f62c7c05f80e70a1e05542ec822f0bba18cc5ba818f0a16143442880810e4e229c1bc8b7113a60d0c1468033059e0c2c09186d911c218140ac8ab7156a073a0acc55b115e056432d8a6913ca16743ad415996ea2ccc5988b1f02b227a447e816d0ba105663ad8167086100ce11b8b7b16ee2c7c05f80e70a1e0554285850d16e2274c14683430972176411785dd0c66063c183800900661ea428f828f053e0a8403583b106c616540ac853a82db2ab43af41678142159a0acc4d10951055611b8b7b133a2dd209cc22f044e140a073c13916e212e40408727114e2ddc11b8b7b163e02fc0198b75031e039c16f815502b205540048b7109720204019829b053e0a8414e851d07620d7c523813b06c60eec29d80e902e105661b2815910a229a43c08167115e0d7c0b6863315ea1ea42b087fd052a0b3c09180a10db206cc47089390c0905b65ba8a6916f62c7c2ee85f514f6028436c83d882b32dd45bb823716f62c7c09c80bf05be))))) (q (q (q (ReplayFast.packedGroup 6 0x131444c42cd8b4a172405081c682b703f44098c3f0c1d01d60c780410f9a27c403a815a852303f40b28606841b083416882cd05aa2dc2129cb7b0c5a0e4a126c3b5070908964c48b7a84473c7422a8f1e841b0b5c5bc41f784c202020f5cb730126182c0ac41e7933e21c20eacb7b168a26ac365417f8b9a2da20b8c29d083d055e029818a824308645c2410580ba0f0a073c9b10dd5038e1678303061611c45b440ab96ea3c1c2d18f111e523c9443d886307521a02054c3170ae615e430c40a78616063c0fe40a383d607b442b407382421c642704071837a039c5b740618fca140a02bcebd00ab25cc2898eca808705c45b740298a6e18e2012cb77045a2dbc117805507a22dcc1158229004a0a3402a8b6d16e208b45b78b45045e12c45ba89ab06de23a43638b1f00ad009601289ab16e9009602a822d16de2d1411785d9163e3bcc70a8da10692002c5b88b6d00c20d446f3867d0e7e01c44be83211d4211cc49a810512b63aa47618685097a15a44998b7309622c4c58c85470bd618cc0e08011045208ac1f58bdb031e11f412680530086013c014873d004a3ad475e8f7103ce1b6c16788bb1172130c1488fa10142054405580a709263c1c16a8f151f061a5411180a310b2022479483771e3a3f240488073079221e41d2875f1d92217c4b9820c8147028c054836b0682089415440a7831e2dc458f8b73096205fc4088b71031e12c400880a70022165430d847701c5029e254813d0c3602a4053836b09c610340ab802301720d04318818f0ab5055e154883103a902ae5b88b1f16e612c45898b1903820f042d085a702ae1b94249817f1022050420480ab0c35079e5b6802516e22dcc258863303822dac2e181e70b4207dc1048091011215ac24985a6849b2db45b886c484973e243508310844b02e42ad422396e20cec07583ba83ab0cec1e140ab8156103a0bfcb1f16e6024404487b8820b0d446f6891080e336841a483511bce1f2a030c11100b7345c062405796e6142c19a85f301c21114049405596da2dc4114822b07d608b45ed8b6f0e7e2d14117850f14fa30fc3d28781031e15844658b6b105622bc36d82cf11760a440508b75135629a42ed863716620da40088361017a038402b86cd037e10ac15f8639115202845ba8a69135618dc53e873f168a2dc402a8a1d0496227412986c303aa19aa02ac4b916ea29a44d580a1145e1e1402c89170aea016c3b580f900c204140fe80550dfa186a02bcb3114d226ac5b7873f168a2dc45b6878116d6028436d88b911760b3c0c784290c221384261804100a604642e285b30172054402a82a9049a015c044807100e6089423c889b093605fc50e825307e505fe51789170aae03e41758537044605fc2834369987e2d14117822b0a1e1e945ba89ab14d202845b6818f1056158411483eb0e7e14fc35d81f9055a11f4214861109c2130c02080e30cd6014c01480250b6602e41b48151055215bc0398479055203cc43887a71272124c21c858c83ab1ce40ea89bd0e0a12dc2c78a5c84a725bc12989768af7143c2d4447d96da0704026847c8397072c5b54577933a2dd21bac263067a0dd2030c0b900c108d63a1867102ed07a611a81e88aeb025404987c50b9d15c615388fb104d13f627e8b74830b16ec001823a82b7056c0c282a88ad70d5c5b844ab89562dea2b2c66b1269158e5bd899d02d912ae3358b2106dd10161d184048947134c25584a28abf05cc22144f196f20e6c278455581420a4a2a8c69f0d7e03fa173c03305ce2daa2a6c7a90be914a610984068a3301cc14a4517819203ca28ac969051d098e1318b768a2725cc3e489851d9114464318419935a3c9a0d5cb6f03562f5c20c450396d61b6430344fb96f214242d544f596f2143427044eb91f213b226bc38f0899058e316816289871dec5b641e783ce00940ff419996e606540cc83ed133a187225fc19b03321d9c4db8b6886930d246d980cb0faa36346c58bd91b6912de5b98b71098e296a1a2c03d0689091e1c4824682c7058c5bd42a1802a0a820fcc1f916d90dee28484b681af1aec06b433786f60cda033c06716dd036e06d8b6c895f27645b5449593be2de2245ca65097d0f161e28b7688fb275c5b6436386c62da20b7c16f16f111ee4e48b6e809301245b6415582aa2dba227ca4316dd11364818b7885cf0e2417343818e660e021cec76116f10e4e5bd847d0bdd0dbe5bd85ed187a176217cc2f916f50d661ac8b7882a305445b4435f873a1c4a1a9c9c716dd0b06115864c8533267c337423b895e3c7210bc01d003205da109c023003e05da0f1c53f0e11072e01c8676838f0b3c14741c586161fb4364412196f213845e985ac81bf037c7928f270b463bcc32e405980b22de424d839305ae1ba45b6405980b207140648b6903c628a40e280c916d2048402c8495144a11ec4928b7116ee072c5b983350d5e072c5b98b7b0d8e071c33541e386860ac448b873916e9077e2ec850f09c1072e0b681c78e722dd20e2c12116f62dbc428884f122d05662278b7282432dbc5bc805914522884512849b08f60e4c0698923124a2dc40ac84650db60b3c5b680c9019e03345bb8b690a2a16b45ba8739122e0ac43ed834303c62dcc19a812082b308b45bc849509360b620a1c6bb09d904865b980930845037611d82aa817f) (q (ReplayFast.packedGroup 6 0x1a4117884716f2062c21481c1044b2dec284864b04490ee6532891708110e2e77989b2867325cc2eb42f396ea22ec45c87910f1a10c423482ab140e139a131c38b0d69091631484db05e507d678e845d1e3d066675483fc83231b0c1e7412d8bde0fc2034c069068e2ddc5bc8b75059e014c0968b790c9601a2096cb7b16420dbc53e8a7b0e5a10ac21441219e3a3c7c04b845d08aa048206ac9150c6901a65bb8b790bc206b45b588a30c121aac0e081b916e22dd416780530bce2dec06a8663076e0e3c25883b5072e2da4361846f0cd601a421d857709d206440fe812d064501a65b58b7907b2177c0c7806903fa22444f18137047e0b4c10f893881ab2dec5908b6b0fca2de416788a316e61c044ce833907a60e3c0fa818f03fa0354285849b0a7e0a5a06acb7b16422dcc4ce88ab0e022dac3f28b79114616b44f187e305a61e6c39a83b910820aac5248a530ea203541228b1f11c20662122c4370cd6212a096cb7916e20e3c5908b6b0fca228c2d689e3026e1f8c169824504c6216c01e8049067a0acc1dd889b025a10fa331cb4500e117ee48a898e8bcf2ddc5bc85e1035a2dac45181c103720b3c2f387e516e61c0459783d3045a1f322f0c2cf00a610a212fcb6b0db2097a1dccb7307721c0459780a287730ee45b944979bc217821fec5d50bf50e9e5bc88910f0104de5bc83a70dc616b202acea116e234645b48d8b16d625cc02a8ec91d9604dc29e83fd130a08d2192cb790a120c9223ac4751f42125a299c51d0f5110962128b70890f2db424385328a53165c4898ea116e2252c294834a8ca30c2c4f745b98b722c42327cb751e0e168c7888f291e4a265a326c815096d190e6f682a312fd18fe15187dc8c6b37d4317c2a311e5092e78a86911e5212ec43d824a8833106443146218c52188c5c2461f83822db22b2c70b12a114662b28b7a80ff01fc28c45d19d5217422c3ceab0b0d18765798af906a516661c784b90c3910662cc84188bff188c2ff85688c3b192c19f461b8a1e0b522f1c0bb1495174e2f18b7a85bb2dbc16e8bd70ba5183e14683b51091182e4a287088c13070c5b6441d871e107227fcb6b035a170c27f46079f222acc7c9454b8a962dc22fbc9a90bee0c62302c0cd0fb118064da85b08bfb08d42d845fb936617742fbc92f1d79153628e870901421532207c1bf081d0d9e1b385f91b42107a139c26f04e603c2107cda1136907ee5b681fb03fe0c3410782088be32da407880fb0e4e1eb427b45ef871e2de2148c29102bd17b64bc877302210b6e2d887730b2d06a60d482da86c3142c1b0855887ff2dd438683fe8bcf0ecc2b542d385a62daa2f2c5cd0f9515ae316822d0ad517866fa89c08bbf18cc31683d88957211c32583470955044608885f91b4226d2262c67b09890c8600585cd0cfa1f2c19041b58b8e06d22eeced91265175e76c893c86333b6418c44398fa610e22eac7d31d8511ce23984388ba311cc761434986923792065c0cb1bc917360658de68017032c00545938f2a164a2cbc7950b2d16163ca8de286cf0d9c2c245a586ce19d2088c1110b09091e1238b7086d30da4153424d802e0932275cbfb09d515c648b85708543006415043d187a22dea053c0a716d90c4658f831089af135c5bc43d987b22dea06ac99f0ca1022e06a808a89ef13dc5b4411d80a60b3c08e85a48b97119c750428b85163462030cb6b114201822dec4110a71131633e84c4864325f419044c5898a0c82233c4671b420d22233c5bd08cd171e08886748b7b2de416f8b6c88cf38542de8466862f37b415183168b7b37b400582a30cfd16ee1a48dd90016379433e44878066121a2dcc99d16e916be4b98557080e084c2b6446b88d62dd2045c4150115128625c838f094116ae0db81a3073a15122d4c38f07e1166632f88a48b230b3c18186da8b1f2db410f8b6d06161c6a2c6c03d0072181a129c25316f5030e06183d5011e21e22c1c5e5184a16f220ccef30cbe10622bcc1bf085115d60df85a684233e447c98ab50afa08d45b5821116d915be3f389728ad7182c2b4c64b0a1217ea2abc973127e24bc31a453991da0562299cb6d00a2103a27dc08702a512ce7c18f150d2a3cac25d887b0706135443187071e4a1d042dd42f196f206b427d403b80ba00ec0fe42bd87420af4336420f88ae114410742c58c2e0bc425982c48a27024c26382e50f7d0d4617785388613024c29941379a5e34b409b42e196f6267444941e78e1e079a129c50904a5092e26a824a81b303646c688a716de362c5b683510222345c184875516f107a60f48b6e81b30b840888d1716f2036417f45078a1e1ada06cc8a716da2dbc32980d889c704bc46644dd96e200e42e184b9071e1682262c7cb12f909fe501827e80eb142403a44b7814210f224dc50f0c66179c17c410d920a2de204bc097047501d65b683f7084e043403a447793562dd2238c4b5067d10e63428687125e3b0220fc36709b9103e5b6818f0fdd103623986891d8212f44af4409933220ca1f9cda912f10f2625c833e874b243c38a4393871a0cb21c4c09304f62694477405f96e2017c01a83ba870b2c843d2436b8c6622b42f488c6822724c41ea811308850da647b88db104d0c5e6fc8e0c82b7056c5bb4235907e08d216bc2d716f10c462a3893708890b5e1c4844c85a3) (ReplayFast.packedGroup 6 0x2dec049838f064a02ec3f288a109722da40c786e913c20b541a2858d038206e41db8605076a0f240bd849d049a0cd40ac82cf08960eec0a0825704ce0a5c1e5863100ee1392034c06900ad0c962e285ac83bf2dcc209856a830329b44bb40bb81760af45b840bb83022cbc5ba8b71018a02ec5bd899d031e0c940ef8891093601bc0b441df96e20e3c064818101760744256830f16d60c2c2d6807313c616fc2d982d303be22bc20188cb0152189c29d821b0ac9077e05d8b7b108e06045b88b7505aa2dac1c789e300e60b4c45087e5037616342d685b30b7e0c9406481d10942196c256830f133a12e4597830b0e16077c35d80e1080617cc05481d30de2145c38080a283bf027c03783ca83a32dd45bd899d108e2cbc0e88b4503bd0c960c08b7516f62674423841d03a20f4a05dcb7101760c9215ec38f089906061d58b73079a060420a82bd16e10f6631989eb08050af606283df05a906065b9848107562dd425a81810a1614340ea82bd067d06065b984b507560f34049818f09c211041d083a3031e0c2c15e853f030218f430543d3883a075416a43cd896a03240e081b9076a0ecc15e849e87672dec5ba89ab03a10eae5b984130ad50e0e1b182a886eb063c3b7435581121c7a1a7c3ab0c210d3631e8201055102ae5b98ef11df602aa05dc5090c5a063c41583f716e208b40dc8b6b037e0c2c316818f0a120f743fe899307d602ec4f182a90b1e0b4a199c137012d0cae3a18528863b011c1a743158d72130a179c823028a1a0a11bcf710b8e17343e5897d1b423a844218473097a1a3c25d869d046e3e647c484d510f63ca478a89b301ce064411a837501a90aee2fe8912850f014c214425d868e135a125c6bb06a9071e21c82c3097a092a0cfcd03033625cc0cb856c83373aac75e856e832f039c4b88191804600842a54137832a065c1d640e7833606741d640bf8032006c2a540579a06039c5bc81ad1b1602fc5bd805716ea06444238609037a2dac45082871a2e3e842bb8b73026e12d47988ef309ce0d9c70a81b9115a3f242d2805316e23a842e5838f06660cfc0bd82cf0efe3dc46f685e51a5e25f42c28f0708e637d425e862f0332340c6c58da116d60d9c2c28df50c5e3aa41c784b3085a063c1918f111d6a07f44f18efb1d7a1cd42d7419180ae02fc5bd8b79026e22b45b4841d16e104de5bd89ab16e9015e12e80e7017e2de45bd884700ae29ec53e88b50da61e440de8609035a2dac23d8af103a22dd43c685f5115e143c0e081b916e20e3c0c88b73076a098c2384057817e2dd42ef83d916f6039c5bc81bd0c1206b45b5825d08f62d040e8818f1f063cc445084e703723e847e48d0316e212e41c781371ee23a840e081b91642211c1da8b731de2168c0cf81ad1b162dac0198da1083e3ad41b381bd1c2a169419085e512fa11cc6f682871a2e182445084e70fca01ac037828f038e0a540f986d307a636cc3bc86ff01aa34bc3cc8056833f22440cf86ba826f0f2424f850b02f617cc11f8137115e2abc55b82f2833f03842f940579d5214f402b819e850f1e4c3c486d284bb02fc07381d116d203245bc8b751e0e3cc40d681bd1c2a07040dc8fa11f9209741da82bd0e21097668185a51b160d9c2e68d1916d21d9c2c282bb12fa002c33e837d16d637b46fa862f08722dcc77880330b4612f475a868f05863c54794887b07520e0c4318f251e223bec02acded1a063a847548ebd1b4201520e8cb7916f62c844238b45085617642058a7d1035039e12e8b6b11422dd405f8b7b03a226bc4d886d9133a2dcc45680e716f2014c21482cf02f60ccc5b8425d89ae2dc20e8c0bf16ea0744073805316e22dac3f288a116f22dec30d84b9071e1b1416a85df021a0c8c44881eb093e0abc0438b7300d601bc33c82950a06097419541d189ae2dc20e6cb7b0bb61b2c319882a81cf2de45bd8b21108e014c5a289ab03aa0e142ec840b050e08fc53e84850932206c2da831516f22dec42380530b820bc4361851903fe039c0e881cd06990c565b5859108510bc65b48125061e02a2161cea103310a1e5bd8b21108e077a0f5c6c506aa0eda05fc22d017d068e78383fd1df63c54327887c833f12f40cc86910976208205fcb7103d6068c5bc838f00a61b145978325079a113428484eb0c1206f42d4859916d616b4069800111421f944f187e3096216ac0cf82cf017e1ebc3e689f107a60a1c16c823f0dfe2bf43b483c4836f0c7416141a3862a068c0db8b7105e22dac4508545037e0c92178cb790b860bc218acb7903d62dc419283cd0a1218240d681c1037a2dac21383f7062a22bc5bc8509108a063c1e6832514760f745ba80a10c9a1aec1f58a650c562adc070813715ee0b6218acb69068a0892129c213130507ae5b88b79064a18240d68b6b1142139c5bc8b71064a2dcc0e083cd0766131c0f58b7116f20c940d68b7304a62dac45086090a120c543f1838f0b5907ae0f5859889cf06dc0d1854484a706b45b581bd0c12094c1a2cb4508f50c560cf8315068912c65bc84b1064a08bc42388f905b1136e5b58d8b0e861802258cb790da60c92152c2a5063d11a62ab8efa887f36a42f640d59bda0352206c5e5064225f42064375936a0dd46c643f1868e194c31d4375936a362c40b8374820b0194082405b8222016a1e7c053059e))) (q (ReplayFast.packedGroup 6 0x8840bb821b034906fe11a83f2836f03cc43687f2824304841b3414d92f6053441141b58482148a0d4cb7513fe11aa0d3cd030b2d069622884571709068e11d821d0005067632e818082431dcc1f940038242000c0ce404982221dcc024406f859e01ba0aecf7702b9001e0038b76834306f40df8352833f3a84239419d9e3a3c7c11d845d08aa295a0c0cf2506fd05ee6d485f882f319847cb416f89aa1a820aec4d51f15056678b8f2a82a33c54349400b801619fa0a2c67b0cfd050e005867c82833f2435441179f920e7a086cfcb0d5104267e5839e81ef02542e740eb968a2dea06ac2290521030e00880c28177050c5bc40af80261812055c6470489028e2758b78810b003415040778822098a037c58316dd01a60d48b6e80c301842c940678b820b12030c3670b09015e1ec856080ab082c17682fd028a0a92003c00716f101260da8978808712f4348400796ea001c32a864b16f6211c590836f0a1e0124021835916e1010e0038b750c962dec423865516420dbc287804914f629f43298b6b00aa22d4021847b0b2226c42bc85db07b617ca02ac04900662dcc0038b750c962dec423865516420dbc287864516d2015c06484d900a201ec178836b047d01260038b750c962dec423865516420dbc53d850f0ca62fcc03080490532010c5b5878116e101265ba80070c962dec423865516420dbc2878bf300921e045b8404996d20c2c5ba80070c962dec423865516420dbc287806105c218cc11f818f133a07341aa834d000e194c70a8d190b8e2dd4325865500c2362c08885e512fa3ad47508843064211cc5b884b916f62c84423836f031e26740e682e10c662dac3f28b69061622841aa81770a1e08fc32286491e0e02a406485a314f629f47d08fc917e6070c0dc83b300ce3cc448380d51d5217dc3478055018a0c2c049859d0ff603dc154803d015e190408b804880ab3bc41618f1500aa02aa030cb73096a001c5ba864b16f6211c32a8b2106de063c53d8a7d0a1e194c5f98b710f022dac0498069008622d453689b108de1c3c21585910bb607341a782870406010431980610b9208fc05c82a913260224037849104ae0d5a037c24f0cc901a65b48061000e2fcc5ba864b16f6211c32a8b2106de143c5b8878116d6015c5b480c5061603245b980930fca228425a818f14f629f432985c5069e1fe40dc80670b3a0ed422082c10d760564139826f007a232407a85350c82042402440618616001c3258b7b17e62dd4423865516420dbc2878b710f02063c53d865300c206e403789b10bb60734319823f06aa0d32030cb75000e2dcc5f9864b16f6211c32a8b2106de143c5b887810116031418580c916d6024c3f288a1096a063c53d86450c920ed4146844102b20cd4225815d00d216d42d9861900c226c42ed8633047e0d541a6406196d612ac43b806080df2dac42384ab00c206843f8406996e2070c2cd858d0779015e5b4830b01922dcc003864b16f6024c25a8b75108e1954590836f031e143c249848907660e142208127069a08fa003c00700ae00cc5b582d716e1015e5ba800701762da403b8b7b00d2143c423806f00ae1c9c4518053118a0f3c2318e151a2e171c6d08da90bda17944be83210d8229b437787990da60c8c7c181a71e623e847e48f711d6a168c5b882bd03d62dac7838ef1046e071a037c08500d2001c03b8b7516f6211c191850d0a162cbc4ce849b0a1e069c7e480bb16d229b475a82990b46345c5b88ea10b960af45b58d8b11421f940eb80a30b8e04442f283c91e0e063c6f68f311f421714086816f0aea070435d8e150fb201ac037897d1de20a3c23984bd03e6048c3478da11b6626d406a8ea903463af40cf40a38cf2225413b83c4810b0e3c5b840778a1201a2003cb7300d22dd4284850d064612040ea800707361f644e98b70800f001c15e8b70800f2dac5b980690a122dec04987e516ea02ec5b48a6d0a1e1204590836f16822d0c0ea83230a1a142c0c784b516e20e3c1db83c9055a070401786c5004e105c08680530bbe0be429083c507ce2cc419e83bb01d601dc5b4898b0dca24e437b88b904e603cc3e08443010a1eec1368771000e069203bc0770462225c4938589125101de5b48a6d03021c7445789ed04a2156c0a88329127101a65b8839d16ea02ec5b48b7100ee0b9c5368eb5071e3a8468b85c716d6362c192811102822dec7e481d1133a3e847c18f310dd2278416a81c1037201a41da8ef101460ffc4ab872a81470b4c5b588a10fca06ec7b88b2f0f3205e4783884711420d4c5a08b431c2a2dd44ce85a314f629f457888b5119e19cc206883503da07c40db894280d32dd40a08b7100ee0b540dc80bb16d22dac1c789e116f6211c45086e906a638540e88f311f063e844ce8fc91a2e362c08883250fca29b414c85a3165e172c25c85c7093e0f240bd8001065e36842f2897d014601a40eb40a396d622843f281bb165e1e640bc8f0705a62dac45087e503763dc44238d8b165e345c5b48a7d15e2097c4678d03033a1d0c25780a312e20cdc4e78ef1038d075e5b486ff0e1a215c0eb815082832dc41c7862d028213ac4df414180ee2dac3f28b71071e0c941fb88a10dba109c4578b7501762da427581bb0c5a08b416f82cb06360d4c30e827f15fa214a03bcb71073a2dc40ef8b7316d6) (q (ReplayFast.packedGroup 6 0x1b1c03e40a596ee19ac2e985d90d8e0c442218493082202942d985bf020e115c0c381a4814b034c25c81ab0e6606c4187838f01f20bd4175831b0b4e069430f853f014903e604584b903621f0407c82d107f614fc054818d0722042c2ae41eb8d1a0a320c3c61905d603e2083c1b1055202940c3853f0c3e00ac43c8107020214520b6c1bd16d202ac0d587470e8a289c516816d16ed07960de8b69015606ac3a38745144e28b40498b7302da2dda0dec73f04da2dba089c07101562dec3198a27145a034c28785d90a8e2ddc58f85d3126e2dcc286850b037a14345b984b9071e034c0d5808b0e66224443c861f005e00ac0978101020e14540c3836502260f0a0decb690e7e06f45b7828d0a7e0ed4172874d058906f6069873f0e52144c5b740ab8c960e3c19b8b6f00e21cfc5b4850905d212e4069831b16da028c05584a909a608b4385830b0f5101c60388b73037a104c2b541bd944e28b41268b7680e301c45b641b182622002094c509066e2dbc39f8b6916ea1ccc32584b901a608b4094830f0626180c079802f033901c65b8838f144e28b40f2807116ee13b41264071837a2dbc39f8b690e8e1d145168071038206e40f28b7109720e3c51380d316ee093417480a30a1202ac25485ad0636134c0d882cb0c46188430c830105d603e40798381075e07ac0438265078e1aec18f835d139907ae180850903d60054197888b049227420f5c375017507965138a2d0c9609345bb406f96d2111c037812683632c7c0f5419d9456104c1f78b730562199c40d40f196e63bc42d1819c805b06c40168b6c810308bc426402d805a2dd2018c0fb0f5a03c2013c0cf004d00b6016822d16f608a4115866d05be2dc4012803116d100b6016838f16e100b60408479005a0bbc0d68b7109ba170c01c8209077e07bc0b582a9008a07fa040c44d16e101e617781ad16e201e40b581e480f32dc426e8256805b0064010801f031e0d5c003801900420bbc00f80790a8e023411283a3005a033c040864b08f22dec07d89ab00fe126c1ac4081844a0e8c3598053080a1cfc0c7800700320084177801f00f2151c14f8081035a13b2040cb7b13562d1428380810e2a0b3c2aa883a86af2da4185860a844b0d6c0668083091e001c177877d02ca08945a289ab0032008400f80790a8e0d5a1adc00705de1df40b2866d11220d663c08b7086af033404184930a0e1c54042435586c20a321a9cb7109720a343d8802f0b410d164d58b7a866f2de45b682de85e718b4415833684d709ac36742dd8c5a213213ac2a31bda37642e380cb062e09d2162c0d30e7e0b7212fc9b30bba24bc16241cb8f96097a05bcb6b0b86072a058c0b1016d09d6088849684830a9c12088d4816f02dc13a42b3826a130407d41478566051c179402787460704013429186ce1bcc4ac8dd90522107a15cc0c909c503d6046812f01e90a8606484b501e90a460038d9e82f30a8415c81790521087604982f50c2e09ea10ac21d0429001e136800716dd0cde28e8554866709b45b7800716d90cae23681248653258c19c894d04f909fe143877504fd01be17b806e864b09b45b7800716d90b9e0a082e685230a44192423f847e2dd2192c47506410b9e173832186e20d1c1ad431d92c60b044a6896084db09b45b6431b96f216cc2d643198f3a12fc4b341d996ea1c340ec843081830ae47c18724811f023c229814701810c560d58b6884db0b7c5bc42539a2e362c4da84db1a2e2da42d8825304d90c161fc84f2837f362c3ea8b6b058626cc479819101ce06fc3794215842a0aa2178ceb513420b4a15dc96104730644073823905750bb611c891285cf0a9408b42e385723dc439241799ee205e2170c42f05490b6e43d82d792320a9215bc5fb0c5d08e60c880bf056d037e78380de83a718540ac85a30471037e13981591e22037a005cded0546002a06ec1d301b90b4e75a827f058b3a843a542899d6a258c14442c18b0e11a20cdceb50335074675a81d085133a8413e42699d4209da133cea108d108e67798960806f147411c8036818709a41448266801f007c00780c2815f003405741218b4a04845b642bd96da171c21f42b99f3628c2152cf9914610a867bc8f8685333aac2ea410d9f4204320a0cfa102810a467d0858082a326a40a8428f897a0542143c9a90d1d09fe18c868e84fb155c2eb42778aae3bf2139c9731df909be17b82e50c7107c65a281f084db0b6c5b64085804202120cfc37d033d097e4be84c5033d046608c8514806300c41d3423d9d6a097a002c0050e1214cc050823c84cf0fd451a8a2e84c72dec4d78a7b05f1097e19581d6815b006405642599246230a122c335048901260248b6c809b0134448425789fe0aa2126cb7b049a17aa09bc95512f604dc3db8658846f007411b4251837213d2127cb6d0616022c13c81f8849b30fc2ed424588220e6211fc86b04fa197c288415985c6056211bc019063908c678e8f1f0446000c22e83148123024415c845b018101866ec8d8b00c20a8c479420b817e0cca101c1770c8507c60f6885103e102b61828227003e00840568bcd0c15071e1f681c68337066c77d41f18dea1ce20f6c9a304b107ae33585b883bf006c00f897a83af3a841a541d59f061a920e8c86b06f221644b3865c839b1cc420441c7814213f20e1cdb31b6a) (ReplayFast.packedGroup 6 0x2a006cb710c960e3c05d800d002603342d440758c5a1424325882d0c5a142403a400b96e20e3c00540759196294405e8a0d0681002e19b800a806f00dc5b8400b96e208b4325850909c206e40e0818f0c5a38545b788f9097204b41e480cd065e002c186851f132601d41548065008a07f2005ceb51d42345c2e383251bb2032c18b897d1086002c0cf837b1de22dc417484b91e62192c284831b054608b47b88ded16d218b435b84ed031e02ec47c807316d6362c210832f0bfe1274088899b08022e1437989b3027e04f478388f31e3a0b4c3a586150976258443d8f1110d605740ea8075024607cc6818da11b660b247c1817880eb2dc4116862d0a121f3428e8035119602f41dd406d805a2daa026c82b0a3a0a5a012c92d0365003e117800f004a08b45bd89ab045e2d140b1818f00da0c2c28a8227005a03240268b6b0262011c2078125057e055423684df16e100961168b7b044e0092036c22d16f6089c5b4802480af0d840fc404d845e08b403e8b45005a2dac115818f13560934319809d009a02740c7863304562d144d582ad101224942a887850a7e224426485f3105622bc07080bd055212dc15a850107da226a026c04d045e08b418780c9014200b45b5807d045608a4336818f13562d14126822714ca01b4304820108fa224402b406d857e18e40aa806d061e02840168b6b00fa16440c7800701260a8408080750126178c30b80a880eb015c2a188910162187c103406d96e6158c1e88b7101ee143c25c853707f6015c2f9810301c202a432284a8809b0aa4415847d112100a65bb802d16d601f407c800705be2dbc5a28b69061603245ba8a65135600a415a801b0046147c14e818302e214cc2a680a1013e13f445788fb061e058c3138851109e119404a86d9122e0ab42a8889107da100c5b985730172024c10e861910ee03fc02980a680532ddc5b4802916ee00b45b5807d01f20b7c5b78b4516d20c2c0648d191c2a2dd44d58f0710121e1404a818f009a001c5b58b450616063c0568f83101224942a882ad1bb2362c3ea80cb02221f2c4be84c5054637b437988f308723dc45bb876714ca00cc2d181cd1d6a2dc475082f11a0626840d8874b0b2e182c4aa8339122618544a5837704d21a7478889b91232044c0b480aa809b2dcc049804d055a2dcc04588910126063c220849308221aec270404d87aa182c43b85310b1e1512014c02901f20b7c5b7830b16ea02945b984b501f22dd416f8b6f005a2dac5a2830b014a2dcc0458093135601b4304880700ea01344288465025e19ac2b8800100e60cf45b88493018a111418881f70d9d01365a289ab049a14cc06d804d025101b607c8b7505be2dbc18580a5025e03e45ba82df16de0c2c0528b730116024c53289ab00da21444278465122e000433488fb16e20cf40628423051a0624305812b0c6620aa036cb73019203e400382df16de2d145ba807d005a2dac137815501ea0aa4094864b00da17a4416412f96e6022c5b880c5112104ae5ba82630c4a151c2af4129968a26ac126863306da1944142882a814b2d144d5809116e2058c062818f02d202ac305402996d2032407c82df16de2d145ba802d16d6009c0988047024a04ac244846d013e103c44889e30052024c5b98b71012205540d8402996d204c406480470256027c01380f916ea26ac448802d16d60b7c5b7840f024a11b45a28a6500fa00a45b481310192011c095809f004e0b7c5b785310c72119400080a5051a1d9406a4029945e248c5b884650051044e31682e6820f2dc418785a10a2e16cc2df8133026a106c5c240f981f22dec32585090c5a0b2a07ccb7b091e028a056c191017e182a04ac4b916e101f6007822f00fa1cfc4868b6c80fb01f45b8409184b2119203ec00f16d206ac03e8b770c962dd4117838f0a1218b44168b730f160244502871f012a034c25c8733001e06c41c78747039208bc19e88e108ca0a9c0f082dd025214bc1544095812a2c0c16c80a316d902565b98509071e2ddc3258747001e289c5158a1f005a2dac33389e303b902465bb807d0a12192c0078b69035618b44168b730f1612e41c78b750e661d1c1178a27143e034c29384ef012a0cf44708465099e0b6409482dd033a14bc1ea887880fb2ddc5b481ab0e66034c5b6807d0e460294023832a80fb02445b48b6d001e06ac5ba874716f61194000884f04b22dc45b980c50126022c146807d0312098c31980aa81232da45b6830b001e06ac5ba874716f61194199822f144e288c299851d04c6151c58f82c716e6024415488fb0e3e117c31240ab912220aa052cb6903622dc2048c00f15ce07243a3866b08ca213c43f8869144e288c01682b50ae2081454b81bb01b901f60078ae70a8e2dcc25a81c90cd6289c511807d02e623ec312407d88860cf42b8407188ca2dea007c00f16e101be39987290629003e03880ab16f612e41c78633144e28b406981bd16d206ac3a287470e6606c40f2816d16e6022c037833506762ddc28e866b0ba61b1c083800f0a7e07aa037c16d16e6079406984b9037a2da403880ab16f606ac39987470e8a0c3c089838f0c66289c51680a5037a2da40558b7b02da2dcc0d587330e8e1d14187811309720e3c5138a2d01a600b45b5812f088e02b404e871f08a60bac048853b0ff22ddc037866b0906)))) (q (q (ReplayFast.packedGroup 6 0x3c04680ab01d62de45ba80c9002a01bc1dc4015802a003c0548b79018a015c0078b75031e0c2c04680ab045e2de40108b7704b2013425c838f020e1b6401e81870051015e02884b9036101460c7830b045e182c3848081013e01e41464015801e2dd40c78b7901520314185808d015608bc075801500020e34038881b074e2dac36c891714ca12e42a88409019206c40288107007a061c014405196ea182c2998709056a071a007c00f00fa2de2007c057031e2de408580eb00a20bdc13786c90c1208b428e829716f22ddc0078b7480a32de45bb8051001e2dd2028c05916ee03ac052805116e6131c049818f16f2042c0758533006a08b4266827f01dd0296089824c80b303ac5bc80e3038a30ac0168b6a80a3015c5bc80eb16ee063c13e850f0ab222bc0528ded1f0602a4126805109723dc475a810b000e0a8c6ec8b751e0e0e3c2d1800f0f023a845b58d8b08ce16443ea85150a66264c2a480cb0142085c05f8317087a1a24501868300b22ddc5bc800f03e200a202ccd0306ce0a4406389c1041a210c0e682d3031a1d2c11c83770d3a002c152891913723c44014805912c2146c0b340c7899a06da02bc0eb16ea09b40b18b7680a32de4028802d16d501460c780eb16f2014402b8b7900a2063c069873f026a2da4095830b018e0d8429f851e80af046c2c8851f045208ac02b411b818e044e1368b74818f03ac0b18b7680a32de40198b730126042c02880d30e7e1d241c1405181d616445bc803316e6131c049810b00a22dd413680eb0b222de40198b730216031c075859116f200cc5b984c70126063c0d040c78a3a044a028cb6900a215e413780c716d203241b140c7855200d40634113822608a4115824503f1044e3d4824d16ed031e2c58535018e0552085c267031e2ddc07581631056042c28784c704fa2dca085c0eb1056046c287827d04ae151c08984430276042c2ad426784da2dd2116c0410b2213fa0d0c4cd0fea0684020415b84ce0b0c0ac40df9de6056c4b181590832037c11642839bb20aec0ad413f8002022c146407980f204fa048c079012105e603c817884b301e412c8b7a84c701e4131424d80f209320f8c07903e22dea0f6c07903da2dea13fc0790cc62dea097c079025d04b603c812c825701e4095427d80f20f42094c0790251038e03c80e2813301e404c427980f20dba13bc07905f1048e03c8122824b01e4092411380f2044a081c0790205040603c810081ff01e407f40f980f203e2138c07907c103de03c80f681eb01e407a407180f201c2070c07901c1036e03c80da817701e405d40b180f202c2136c079068902ae03c80aa84cb01e443a40a980f202a2053c079014d029603c80a484bf01e444140a380f2028a04ac079012903ae03c80ea84b701e42ed425780f21762046c079011906d636c81b484930b7c70a415d8e96210c783815d047107864a581e0848318240ff423f96e63bc40cc81ea80bf017c5b942399e0e05b2119cf83003e25ec7b8819c845b0ea4112420d9c2e083470a4147828e1c840a6410d92322554086420b80163e0c16b416d82da082c30a41e184ee0782112c9810d4a0b8c005415d9bb20adc3a5815f05da0772060c15d03aa03040054207842a012c0fe42059bb20ce411c827c80f301e45bc41f78c860b020f5c1eb16e905d6395817507fd01e611681f70c9601e447c8b6c84032dd445983fe83ef192c276838f16e1070e0e18b6c82a7034c393815283e738540e641eb8b4614b20f4c151125e05ca0a8cb751e0e0542021c28f11ca010a0bac63302e9017e778805e83cb22bc46541e19e2208fa0eec33902d9054614381510b460e2a0dec69d037907660168f30821b1a7408641d39de63c1c14741cd9bda18fa0e4c41f051626d2012c29501420ad40c182ab0ffa00920dec2e1001506ae14d896a828312ec0a0419d8d3a06720a0c69d0281067616b800a831b0ce412f874b1de600cc75a414185b6002a086c2a50015030e13882830185002e005810d02810376102823301b9061e48b824082f32da40ec8b7a82e709fc16941718c5a0e945bd416d83a62dd20afc3290511056e18e819a827f001c0b0815f1006151c096400b80160c8209ac04f0729045e6d08b6d000e16ea084cda116da001c6ec83488017045c0058108812302445bd410d80160432097c15b16f504b624d8b7a825711dc5bd412986222dea071c0e316f5048e0918b7a824b113c5bd4113926e2dea081c81116f504063bb8b7a81ff19a45bd40f98ce62dea07bc50516f503d621d8b7a81c310dc5bd40db88c62dea05dca7b16f502c65788b7a815721445bd40a993462dea053cb1916f5029653e8b7a81472d045bd409596862dea046c84f16f501e600582d880bf258402f8b748017002c5bc4075811a01fc07d405f9e0e168c4ae404d80f22daa006cb6d04f20c2c0fc400b8c5a1424325804d0016192c00684f116d501364168b72801b002c19b8b6f00662db2005cb6d00ea002c5b8838f045a18b402f8b7514ca07a45a2807d16e20e3c11689ab05be00b45b585090c5a232c457864b0dba12e40c7804d014207a4325802d16d62dc41c786dd097208b40c7862d0a1200a44f8829505e6048c12d800c809b17d457c80e302aa09bc026800d0f99017e0518568801b099402f400b8c96003445b8b71083a) (q (ReplayFast.packedGroup 6 0xa941088ea103ed01ee0318b7916da0b7c70a800d1a2e04442e385cd000e37643e5897d098a10e46d089b51de63c1c5ba81770552012c0ff81a3004a018425d86430c2a21ec060886b1e2201ea014c97b0052208a04fcf070c2a056478e8f1f10b201ec22c8202812f02ac12a40919e0e07a203dcea1058100360078b79012201ec2088415001902465bc848716e5023e5bc8b69011e121c5b9408f96f2003c5b4807b0822093a040c2c300dd01f60318b711d420fa42c3804480f30b0c037c063008607ac0a0406d9b420af2031cf31001f2de40078b6f05be2db202cc4551499015e1c780c504a20e5a024c011002e0e843ec400f801e2db2022cf0702a207740a0403d8a761682016c1d701bd003e0078b70802b0a641448015058500961eb82f1002b00cc779400f96ee001c6ec80151a2e171c0658317054637b40a2806f04ea04441be800f004a003c00382a31bb237b40a280151a2e171c065831700de09d41be811116f22dd478385a300c63a84239884305be07cc0b940259de600940038dd916f210e412481cc804b01b40e9400f805a2dd42d1803d16ea00b411d800f045e09b45bc8f1d1e3e283c50a801516d229a439f8007053a009403c86330306284c505809701d612e41c7808d01562dcc049822303ea11641a88b6b122e06d405d80ff11f6098c1c4833d0a9a0114175830d0a762092022cb73076a024c5b4822f0a8e029c0598539058e0bdc14683430d5a02840d9886f117622e451981ba805b01bc01680151a2e044400382751e0e18540228f07002a345c08880071bb22de416f8e15039a003c055808d002a2da40318ea11a2e001c13a8ded054637640758b790ba2012416f8e148093057c3a5891303ba064407389710b2e07b468140459de601b2016c02d16f221ec4dc81d916ea3684007808d0156245c00a8b6b16f2015c0198ef3001e0b7c70a808d01560a8c02c402d875200f4003801516d2345c0078ded011a02ac6ec8b7900fa020401682df16d6362c70a8f71022207345ba808f002a2da40038b75001e345c5bc802d1b1604446ec82df1c2a07347b88b6b007a023405580331de6245c0248f071d4209c41b48f11058202445bc802d16d60b7c70a8d8b002a345c0038dd9004208d4022409192f605bc105408f9d6a245c0248f071d420244788874b1de60a0c6d089b4810321ac0c08b7903b22dac01e801516d2003c04680ab1ee2063c48b8b751e0e01240488ef30cba02045b98b7903b2003c055808d002a2da401e8b6b1ee2245c5ba804904e215c419e807111f60da478380331de6197404f8b7900123a84007808d0156245c075801516d22dd413684cb14d6063c16f8e1503b2362c5b584b9007a1cfc68b8ded045e001c1518dd900421e7414f821d046a153416782fd1b420d2c681875d09ee02842aa808f0c4e091a04fc97b02de002c1528f83123102065bc8b75001e00545b48007007a07645b5808d0156245c024827100e223ec1b48ea104da29ac16f8e151b16345c6f6822f1bb23ad404080210f3a15341678f8312321a9400582a50e8204dc0e781a6810325ec0b7800b054a3e0c48c407d81823dc2037cb79005a362a036c0071bb22de416f8e15039a0182031cb791d6a00cc03640619d42066202cc26d16d21cfc53480eb145e345c6c589b50222001c6ec81cd16d637b47838ea11e220b04489864304a6136c6d98db5107e1db4681884101861d9452280e100b2037407f40598db2061a02bc00f002a345c6c58111000e37645bc82df1c2a07345b58b691bda023405582a301d63ad47838ea11e221d2c0288ef303da340c6d08253122609a418c823c80a33ad470a82831b4226d2024c73f10123e0c35e810c808f058436a4045841e190a01ec01516d21cfc0758b7509723c1c00382a31bb2003c6f681451a2e171c0658317031e00f41818e1512fa0df4167801d0036053c5bc84ff017e0234055802d1f06362c08881cd0872011401981ed0b463ad41788ea11a0626843a58597031a08e4489894b04e63c444dc83a9044a2ddc07880910126011a022cb79001e023407580ab002a2da439f8b7509720e3c0c7803d06060b3c27f803516e6024c5bb804704e215c419e83bb020a018c02287f50482036a023c01d00362da40c988090d8604040bf81490fe900f65bc800709fe00fc00e801b029e02fc10b800f1bb2005468b85c701960c5c5b48ded011a02ac15180eb1f06011c0198eb503da0b7c0168ea11a0638546c58b751e0e119c024897d00c2165c1b985a30d120bc43a5891302ba252c1398f1113720ea41128b77007a03c2023cb7316f200fc01e8b76807f1824020403d801e02345bc8b7509fe00545b480ab14d61cfc48b80eb04da28bc2638093006a00f401f804507760cf419a804101fe1aec0388187019a21da01ecb79071e00b42638093007a0bdc26681fd0316087c0828545066a1d941a187fa807b2de427f8035099a07f43fa80ef043e1d942a2402985d608640a581aa802b00a40078b7514ca09b40c7801516e62de4062830b045e0e3c0458891007a22441c78b73098e024c19d860f088206e424984f4807b153402888af08221ad2014c00f16ea09b404680ab122e03ac53280c9031e2de400a8b73098e024c18584ff026208dc02387490fea06c42bc8a2f0eca2ddc2c78544802b) (ReplayFast.packedGroup 6 0x1dc44d8613027a00fc0048f0716ea05b43a58ea0807f21ec0ce8f910a9e00a42a986b9011100b635d853f0116020c68b8177136a190c4b1819b02b63c4443d80c1033a21ac1118028804b042418b400196da017c006832516ee2de40648b6916ea29b419180410c122dcc0498807101216d407a8055000218cc3138631004a0d1c322824d045e01c447d826316e218942a381030b660162012c04116f20c8c30482d516e100065b984b516f22db40c783230126010402a844100a23e0c2b088cb001a2db45ba8b79064607940208807101203d40c78da101922da4536860901a6033c0668b73096a009411782290a7e19b400080bd13c21b6444d83470e1e164431b803f098602e43ab4025801a03245b48b750082201c40480f516f20c8c0f2818f14da0094167803f0a9900960068041101230ac5bc832301a6033c0668025001a03245b48b750082201c40480f516f20c8c0f286090b6a17145bb818f14da03445b98093096a03f4030800d00c6002c15180090192345c5bc80410c120c8c2da81db1b1626d405a814f1bda034470a85c70196072c77987cb12fa0b0c0e98b7716ea2adc55a8235039e2dc43218d03080e00b2030c12f067a04a4222860d04c209c42aa8097016217d2012c6d50d9e19b4000802513c1017e5b58b79019a06bc33680cf074e2dc202ec97b00890156246849113c1014600580c91a2e01b40688e15039901365b980930b7901065b88009064a001c031800b16e6010420884b5066a226c5bc8f0716ea0e8419183310192034470a8d170b8e032c6d082bd03963bcc18b897d039a0b0c0e98f71097637b475086e10e962dac6c5823900a226d443d8f11018221ac78f8859142a05dc32181d0808300340648b69009a2db416780d3019e03345bc83430a7e1aec158818900aa340c19181af0daa055c2618b6b008203f44068b71071e0d3c5ba82fb037603545368837094a1a8c07a800480ab013400582a30012001c03180c916da0d0c0c48b79019a1aec067853f01a2385468b85c70196368415e81cb1de60c5c4be81cd0586074c7b884bb1bda0b3c0d7804704a60104489896302b6066c43d80c116ea08ec4358f071e2101360648b69064a018c00480070546002c0648d170b8e032c0a1831701a238544be819f1bda3bcc6d082bd039a0b0c0e9804d16da033c0668b7916e20e3c1d3404d96d6362c0928d031d42094c3a58f711226014425d815b10f6030420c894b032e08f2025c00b1b1604440e68e1505be2db201dc0070012018c7788f0705e21d2c25d823f00f221ec3a080c1080e017a019c00d0a1e22441568098802b23c4022400d96de089c5b6890d16f1002e1928dd880133ad4003cb6d00c62de416f8e15000e37640268d8b0faa032c5b7800d1a2e04443e5897d098a073421c8f831b4226d45b58b7700662dcc0048f711de63c1c03081d3013e12ec43d891903aa002c152897b014900260268d8b16f20b7c5b7800d1a2e044470a8217000e37645b580151b4226d415b803316e60024025860903fe017400e801b00323dc425a8b710a4a16fc03d402580e20fc200ac00f16f2009c025804d16d60b7c5b7803316e6023c1cd818f004a0054091803b0082062c0fe87d900ca166c1e04015802a01345bc82df16de2dac0198b73048a2dc200ac025009a362c5bc82df16de003468b81111c2a085c0038dd91b4226d415b8b6b16ee00cc5b980270096024c25a86d103fe06e41da8014804b00945bc82df16de01345b5803316e60c8c0668d8b001a345c0888e15042e001c6ec8da1136a0adc004801d003600647b8839b0d761254322807a804b2de416f804d16de2dac019802516e5013602a8b7306be01a45bc839b035a00cc5bb825f16e201342e1825d016e15ec0b8818f010a0d5202acb7116ee12d41af838700aa08bc114853f076a0cd40948b79035a170c12e857b04f22dd202ac00701260d4403e8b79001e001c177830900ce12d41cd835f07620f8c1f280550cae2e140b283b5094d01f65bc8039070e1092027c53f000204e2012c24516e100560318f8316f22db416f8e15001a345c6c581110b8e17340038dd90f9625f4262843901263dc40c780091b4226d41cd8ef3096a3c1c00a80130452143436a81b9092a11040b0864500f6216401284bb014a21ec30a8060802b003c0318f8316f22db416f8e15001a345c6c581110b8e17340038dd90f9625f426284391ee200241cd8ef3096a3c1c5ba8343067e295432284d1009e018c2688b790c8a3e0c5b682df1c2a003468b8d8b0222171c2e680071bb21f2c4be84c508723dc40048da1136a3bcc25a8f070d5a08ac04d807d005200540318b791de63c1c2198f1d004a12ec34e800b054a246443d861503323a8200ac89b0386029c5bc82df1c2a001c6ec86430029029e14784bb0d3a002c152891910f6027a03ec4d116f219140498f7116da063c004800d1a2e362c6d089b5096a11142248115038601f45b6870b0a3a0a04103407d80121914003809304f60bac4118f8305be38540068d171b1604442e385cd1bb21f2c4be84c50872190c14c807c809f07e414686bb05fa04d402788231d3e07fc0cc828f09761a7400582a5123221ec30a8f1d1e3e2164001845904290296031885916da2de416f8e15000e3764779891901821a94435800b1e22))) (q (ReplayFast.packedGroup 6 0xb7c70a802512fa3a844218b71071e12e45ba85a304ca3c1c00283231bda05140cf8f7111f611341008d8b009602443a584bb041e0062002c0010016003400b801316e20e3c16f8e1516ea0994536818f0f02008c5b58d8b0faa001c0e6804b01ca0d9c02d8d171b42085c1938d03061605ec0e4801f0009001e00582a30012001c000800d00c62ddc5b8838f16ea1e046c58b6b002609940c780231f06168c7838ea105be3854012897d108637b40a2819f002e3dc43a582f10976006400d8da1136a072420f8d171a060c2c062801f015a0114121800700160a8c0048001001a018c5bb801116e20e3c5ba87811b163dc416f8e151d4200944be884316d63c1c0098265031e008c3a585a31bda05140cf82f1097600647c1801b1b4226d468b830b002e0634022801d0422182c072822f0042096a00fc001045e079c027401b80c63e0c15a801b003e0eb402e4019864a2ddc005800900c63e0c6f6820502da21ec060819d04221d0432183ad03c1000e0048b7700160a8c0008ef11b163854012897d108637b40a2819f000607347c180e51b4208440df806e802f002415180010016018c5bb8b71071e3a8416f8e151ee20d1c48f8da1022e362c6f6802512fa067c42180171de206fc02184bb000607ac0e6887b1f060394108819c802f00340078007064a2ddc005800900c6000475082df1c2a00944be8843022e067c6f68b71071e0d1c48f8d8b16d6368404a80a300263dc45ba8f070b463e0c02b82d500e6345c0e081b9136a012c3ec874b05e2034c10284bb01f205b443d80c1033a0844303864312860782009c00b001e34642e380cb02862dc45b4838f1d420b7c70a8f71004a25f43c0804b0006015c00480070016018c00083251ee22dc45ba85a305be3854012897d1e0e34642e380cb0286067c1c7878100960bc425d8ea10e96362c5b58f83108637b400b800f16d203245b880c500260ed42518645061e063c185802d003200a200bc19d10f607ac1028da11369000e0008b7716ea3e0c2d1819f1de200ec0ef80028027002c0048b770002018c7508d1916e22da41c78b750f02012c3a5818f1f06168c16f8e15004a25f442185c70196050c0cf80c506163dc40098017045206e4023824b007602b4022863d005b00045b480c91f223e4c4bd857d024e1c7c04e847f086a02240f185530725008e00084f902e90086005800d00c60c2c16f8e150c6620ac28a81cd013a0634154861510f608ca008cb7704be0002001c001033e0202000cb6d001600345bc82df1c2a000c0e68da1057a34640908d030e4e345c17f8b7316e203145bb8023068e0004114804f027e05f4008400180160c940078b790046192432282df1c2a000c0e680210072362c0728db31b6a086c1108213006a368415e8d17018a0e3c0908d0301d203b4185800116e612d41848b8509a616740c4860b034a0c12011c00b001e2de416f8e15000607346d082bd1a2e03141858b731a3200041db84a1023e16da010c00b001e2de416f8e15000607346d082bd1a2e0c2c68c800116e20084011800b064a00841148b7916e20e3c16f8e15000607346d082bd1a2e00045b98093096a1924016800b16f219243228021031208a400b82df1c2a000c0e68da1057a345c5b880c5071e0c2c5b9808b012612d417782eb1b16039410b82130442182c19d81a50b42110c2ca826a805b0ae407d82b30a560c2429a81330079008e250811f0b6d0086005800f16f20b7c70a8003039a368415e8d1716e203141c78b73011634640008093096a0ed41db80d70b3a128c3248335009a043c4a4861313e90046005800d00e22de416f8e15000607346d082bd1a32048468180d90e4e345c18582ff16ea03dc31c80f5049a063c20786330231000e5b8800b0546003c0318da116f2063c7c18ded028a0b7c70a802512fa067c77982c303a63c1c5ba800116e612d41c78f71097600b400e80210022005c0248411066a0134285859d0c8a192444d832d0c2616d409e85b30a761ae42618003139a1854044887b0aa63e440ce402180160a8c0318ded028a2de416f8e15004a25f40cf8ef30586074c7b884bb16ee3e0c0008b73012612d4010804116d2345c01180070546002c0068b7514da36840168b79031e3bcc16f8e15004a25f41618f071bda00045b98093096a056430a819b1e3a216448981770b6226d46c582ef00ce00e40a981fb041200c408e84c2804721ec0ce803f1f223e4c6c5857f05de019c01c84d701f619240a3402180c636840168b79071e3bcc16f8e15004a25f41618f0716ea2dcc3c082d50b6a362c32286490b6600fc43d82310c2900760318f0716ea00740118021047625ec0de404196f22dcc045847d112100fe1518063000e002c6d0802d1bda05145bc82df1c2a00944be819f1de60b0c0e98f7109762ddc0c78f831e0e2dd4060819d1f223e4c10887410afe06144358f110336190c4da8d17061618f41a6847d013a078a016c2a3001e002c004800700c637b40a28b7905be3854012897d033e3bcc16181d31ee212ec0c78f831e0e00045b98093096a07040d681b9076a0edc6c586450c92167c220802d00160a8c007806316e612d40c78b79037207041da8001076e167c3248645071e16746f6814505be3854012897d033e3bcc16181d31ee212ec7c18335009a) (q (ReplayFast.packedGroup 4 0xc70a802512fa210c25c88fb068e143c13c822f04ca05c40c78f831bda05140cf808502d210545b48d170916012c1ff874b0d06005200bc89106a6009c062802b005e016c2998b6900a607341678a6d02f2005c3a5801a802f18cc5b482a90a3a14cc03f8295059e2dd407980a114da1182009c00b05460044006800900c600045bb800f000a143c003834702e2063c5ba8279045e0c1c04682650c9219141918f831bda051416f8e15004a25f40cf8f7100660264043808502d22dc47508b691a2e210c0018a6d116a1b0c0258567059a1b5c3a580a10a9601140d48741029a25ec2a087fa801f2dd40008011001a0bbc0038347000a143c13c822f04ca09dc0b885950b3e2fcc32486450646063c5b884dd097200e401b807506da0a5c1498209059e02840f785f102d6021c15480271121001e5b88013001e0004008800d05be3a84002850b16e20e3c28683c916ea09940968323031e3dc400b82af045602bc03581690a2a2da400382cf0db2049427d8002802f002c151801100120c94000806316ee0b7c70a802512fa3a844218b7116ea168c1328f071f0637b40a2819f000a3dc44488027018a345c003803304ba36846c5804b136a02443a58205097607ac00c887b032a0432009c4d716d5001e00582a30012018c0008d1716d2) (ReplayFast.packedGroup 2 0x2de45b682a30002003400580110012001400385950b3e2fcc1a3850d0a160c8c6f6814505be3854012897d033e143c7b88b7504ca09e413b822f001e362c00988fb16e23a8425c8843002e002c1518011000200245bb80631ee20b7c002800716ea004c5b8800f1d42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000090000040400000000000000040900840000000a0000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000090000040400000000000000040900840000000a0000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000090000040400000000000000040900840000000a0000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 55, 86, 91, 100, 103, 110, 174, 182, 204, 207, 230, 234] 0x440000090000040400000000000000040900840000000a0000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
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
