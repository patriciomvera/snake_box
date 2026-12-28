import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c31847) (leaf 0x120890))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x13225449885) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a0cc0a813)) (.fork (leaf 0x1da2b45282d) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc33857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23c4748c9)) (.fork (leaf 0x110a1f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1f43684d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3785f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1021f43085d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1021e434839) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b46686d)) (.fork (leaf 0x13224444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xbc571238)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [9, 10, 25, 26] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 102, 54] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1131c7)) (.fork (leaf 0x1d21e434829) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225c43817) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1520e414827) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf21dc1c837)) (.fork (leaf 0x1e230458891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf21dc3a839) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2b452885) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3105209411821441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11b806)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21d432835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c22844f899) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021fc3c841) (leaf 0x106605408))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d62b45588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc5786f)) (.fork (leaf 0x15a23445885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc1d7c23c)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 84] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 5 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x19231442845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d45a875)) (.fork (leaf 0x13e2644b893) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1fa2043e85d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xc214424811) (leaf 0x15229c14827)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a29451885) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1101e9)) (.fork (leaf 0x18a29442883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb3d60234)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3346588d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17626c4981b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23846c859)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf3)) (.fork (leaf 0x1d22c454829) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23bc7586f)) (.fork (leaf 0x19226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10218428821) (leaf 0xbed7623a)) (leaf 0x1fe3045f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xf61ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644b895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fe2043f877) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc216428849)) (.fork (leaf 0x1762d4598a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43a869) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18e23c44887) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xb9d6c2d6)) (leaf 0x1fa3045e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de33c6388f)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x10f1fb)) (.fork (leaf 0x1141a1) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10e21441803) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3846e8db)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd212414809)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1a625c4a893) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc4d82302)) (leaf 0x1822f4588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 2 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x19a32462885)) (.fork (leaf 0xde19c31827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1aa2644a885) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10218420821)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e238468891)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12781e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a464869)) (.fork (leaf 0x12a23442883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1a2334658c5)) (.fork (leaf 0x10216d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4748d9)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1d638c35863)) (.fork (leaf 0x16a2cc52835) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x1f21e434859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1921a428849) (leaf 0xc3)) (.fork (leaf 0x15229c52829) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15226448889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc216428821) (leaf 0xbdd742e6)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xda1ac3184b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1141df)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc34859) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d432835) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822844c821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021f430841) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x17e2dc53897) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x9211404805)) (.fork (leaf 0x1d62ec5582b) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc768e9)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34466))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc3d8023c)) (leaf 0x1822fc5e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 5 5 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ca31442845)) (.fork (leaf 0xf21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x16e27c4c897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x10c151) (leaf 0x720dc1a833)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x106a0b) (leaf 0x128820))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63bc758e3)) (.fork (leaf 0x18a2944a885) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xb55632c4)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ba3446688d)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3e879) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x19a31446885)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b23244c859)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762b4558a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 1 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x112a23)) (.fork (leaf 0x1b22844c895) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c236468861)) (.fork (leaf 0x1fe2043f83f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x1f21e43a869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e29c51827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x14e25c47887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xbad6e238)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1e43b867) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14624c42883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17a2c45682d) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1a625c49883) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xea19431845) (leaf 0xc758730c)) (leaf 0x400608bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 3 1 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1aa334648c5)) (.fork (leaf 0xee1bc33863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x16a25449885) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10f1dd)) (.fork (leaf 0xfa1ec3685d) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x16e25c1b817)) (.fork (leaf 0x1da2f45682d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2384688c9)) (.fork (leaf 0xf21dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23c474869)) (.fork (leaf 0x11a22442883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17e2f45d83b) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1da1b42682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc74879)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c71863)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ca38c32863)) (.fork (leaf 0x17a2d459835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f22043c859) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1921a424845) (leaf 0x60040)) (.fork (leaf 0x10d1a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19226444885) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xbcd722e2)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(filled h 31 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1d2364648c5)) (.fork (leaf 0xde1b435863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2644b817) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1021e420839)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021e43b869) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3105208c11021441004) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb7567236)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ea1e43a835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c22844c891) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c718c7)) (.fork (leaf 0x1021f43c861) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1be36c698cb)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1201c02803)) (.fork (leaf 0x1762ac5182b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11d633270))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xc2d7e23c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 2 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 5 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x1ca33462885)) (.fork (leaf 0xf21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2644b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xf21a41c829)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae34c49853)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15a2a452885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14a25446885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xb45612c0)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1fc3784f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x19231444885)) (.fork (leaf 0x1ea2f45a895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x7e07c)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15623c4688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xbfd7823a)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(filled h 61 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 4 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1b22844c897) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c237468861)) (.fork (leaf 0x1fe2043f86f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x19a32c2684b)) (.fork (leaf 0x1762d459833) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be35c69897)) (.fork (leaf 0x1f22043c875) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e23c43883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11c808)) (leaf 0x3783f05e8ba1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x105175) (leaf 0x12681c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c42883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x102a03) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea654a)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xc6585308)) (leaf 0x1822f450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 3 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1aa32462885)) (.fork (leaf 0xee19c31827) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1fa2043e875) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1c628c31823)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xfe1dc33837) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3745e87d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23a454869)) (.fork (leaf 0x14a25442883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11a804)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ba334658c5)) (.fork (leaf 0x10716d) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d46c879)) (.fork (leaf 0x17627c4d893) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394718c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1021fc3c877)) (.fork (leaf 0x1ea2d459835) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e42c839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x6604c)) (.fork (leaf 0x1d22a452829) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1922a44c889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1c220430859) (leaf 0x11d88a)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644b895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xda19426845)) (.fork (leaf 0x16e2d459893) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f21e43b859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12e23c44887) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xb8d6a2d2)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1f43a835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10e1a1) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23c4748e7)) (.fork (leaf 0x12621c42883) (leaf 0x108609264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3a05406805)) (.fork (leaf 0x10d1ab) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1a22844888f) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc458123c)) (leaf 0x1822fc588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 5 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x19231c43847)) (.fork (leaf 0xd219424829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16e2644b887) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc3a869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x102145) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16a2b452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3ac718ab)) (.fork (leaf 0x18a25442805) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xb65652c8)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1e43a855) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021fc3e841) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1c236450899)) (.fork (leaf 0x1ea2d452835) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x15a2ac5182b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15626c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11e80c)) (leaf 0x37c3005f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 1 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1b63346584b)) (.fork (leaf 0xda1942682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1b22844c889) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1021e430859)) (.fork (leaf 0x1762dc59833) (leaf 0x16fed85ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c64899)) (.fork (leaf 0x1f21e43a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd214424845) (leaf 0x42004)) (.fork (leaf 0x16e2bc53827) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3c47686d)) (.fork (leaf 0x13222443885) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xbbd70238)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14621441803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x119882)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1fa2043e87b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x19e23c2780f)) (.fork (leaf 0x17a2b45282d) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1a62cc49883) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc8589310)) (leaf 0x400608be1782e050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219c31827) (leaf 0xc958b240))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16a2644a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1a624c29813)) (.fork (leaf 0x17a2b44682d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1e234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1c62ac51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23c4748a9)) (.fork (leaf 0x114a27) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb155b2b4)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x19a32c4584b)) (.fork (leaf 0x1da1f43682d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca38c51863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x130830))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1021fc3085f)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x1f22043c869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19216424845) (leaf 0x5b036)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b45686d)) (.fork (leaf 0x15226444885) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xbc5712e0)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(conC h 9 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1d2344648c5)) (.fork (leaf 0x1d21a424829) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1e230458831) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba35469895)) (.fork (leaf 0x1f21e43b875) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ca2d452885) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1d638c658ab)) (.fork (leaf 0x3105209411021441004) (leaf 0x110619268))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11b886)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d42a835) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822844c891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1021fc30841) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1822f4588ad)) (.fork (leaf 0x17e2dc59897) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d62b45582b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a23445885) (leaf 0x138840))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc257d23c)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 5 2 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1aa33462885)) (.fork (leaf 0xf21a433849) (leaf 0xccd92242))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c49887) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfa1d43685d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x820e418829)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1b635c69853)) (.fork (leaf 0xee19c2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x18a29444885) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xb4561234)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3346588d)) (.fork (leaf 0x1de1fc37867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13225444885)) (.fork (leaf 0x17a2d452835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23644c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x7c078)) (.fork (leaf 0x1d22a444829) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1c220430851) (leaf 0xbf57723a)) (leaf 0x1fe3045f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1b633c668cb)) (.fork (leaf 0xd618c2582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1422644b889) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c237c50861)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf21a42c849)) (.fork (leaf 0x1762d459893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2a453827) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x12e23c43883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xba56d2d8)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1de37c6788f)) (.fork (leaf 0x102175) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x110a1f)) (.fork (leaf 0x1c629c528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12622c42883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10117b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11e22c0780b)) (.fork (leaf 0x17a2b45582d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1a625449883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc5d84306)) (leaf 0x1822f458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 2 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 2 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x19a32462845)) (.fork (leaf 0xee19c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3e47a875)) (.fork (leaf 0x13225442815) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1c228430821)) (.fork (leaf 0x1622bc5588f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1e238468851)) (.fork (leaf 0xfe1dc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x15229451885) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1f23a4648a9)) (.fork (leaf 0x14a23442883) (leaf 0x10c611420))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb355f2bc)) (.fork (leaf 0x17a2ec5583b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ba344668cb)) (.fork (leaf 0x10616d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d474879)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1021f43c875)) (.fork (leaf 0x1ea2d459895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e434839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19214424809) (leaf 0x64048)) (.fork (leaf 0x1d22a453829) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b46686d)) (.fork (leaf 0x19226448889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11d80a)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xda1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e25c43817) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1151df)) (.fork (leaf 0x1fe2043f87b) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xa213424845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1f21e43b869) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15229c51887) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11e22443883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb85692d0)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021e430841) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0x10614b) (leaf 0x11221404805)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1622844888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc3d802fe)) (leaf 0x1822fc5e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x19e32463847)) (.fork (leaf 0xf21a432829) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1111f5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1e2304588ad) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ca2a452885) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14a25442805) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xb5d642c6)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1e43a865) (leaf 0x12581a))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1021fc3e861) (leaf 0x105603404))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1b23244c889)) (.fork (leaf 0x16a2944a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23644c859)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3c4778af)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc157b2f4)) (leaf 0x37c3f85f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 66 [74, 82, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 4 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1181f7)) (.fork (leaf 0x1b22644a889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c234450861)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1b634c2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d42c839) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3185309611021c41006) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c22043085f) (leaf 0xbb56f238)) (leaf 0x1121bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1e43b857) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1c62ac538a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12621441803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x119802)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1021f43d85d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15e23c1780f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1a62cc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc7d8830e)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 112] (by decide)),(inc h 3 2 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16a2644a885) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1151dd)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc21741081d)) (.fork (leaf 0x1da2b44682d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e234464851)) (.fork (leaf 0x1ee1e43b857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a15424845) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x1e23a4648a9)) (.fork (leaf 0x18a22442883) (leaf 0x10be10266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb255d2b8)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1b632c4584b)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce38c51863)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235464899)) (.fork (leaf 0x1f22043c839) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x43)) (.fork (leaf 0x1161a7) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13222442809) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xbd5732e4)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 59 [60, 43, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 32 0 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1a232444849)) (.fork (leaf 0xf61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2644b817) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x10d1df)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131b1) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea35469895)) (.fork (leaf 0x1f22043c877) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x10e1a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb7d68236)) (leaf 0x1fa3045e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c230450899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1021f43c841) (leaf 0x107607262))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1ee2dc59897) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x10a20c02803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x114a27)) (.fork (leaf 0x19a24446885) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc357f2fc)) (leaf 0x1822fc5e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 100 [104, 68, 36] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x19a31442845)) (.fork (leaf 0xd219c24829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225c49817) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x106151) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1e2304588af) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1b634c49853)) (.fork (leaf 0x101177) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2a452885) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x12a23442805) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb4d622c2)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1a23346284d)) (.fork (leaf 0x1de1fc3782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x10113f) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1be2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x104e02262))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x15a29446885)) (.fork (leaf 0x17a2d44a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x7f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc7386f)) (.fork (leaf 0x19623c4688b) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xc057923a)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 1 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x123896))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1101f7)) (.fork (leaf 0x1b22644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c237450861)) (.fork (leaf 0x1fe2043f85f) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16a2cc51893) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d434859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212423845) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e29c51887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18e23c43883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x11c888)) (leaf 0x3783005e8ba1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1e2344678cd)) (.fork (leaf 0x108175) (leaf 0x12689c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23c4748e5)) (.fork (leaf 0x11621441803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1021f43d875) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12223c0880f)) (.fork (leaf 0x1622b45282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1a626c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc6d8630a)) (leaf 0x1822c450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 94 [93, 96, 90, 86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ca32462885)) (.fork (leaf 0xce18c23827) (leaf 0x121812))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a885) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1fa2043e86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x720dc14827)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1131d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15a29451885) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x18a25442883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11a884)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a46c879)) (.fork (leaf 0x17626c4988b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1021fc3e87b)) (.fork (leaf 0x17a2d452895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23846c899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x73)) (.fork (leaf 0x1622a444829) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xbe57523a)) (leaf 0x1fe3045f8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x360680c918c31044048)) (.fork (leaf 0xde1ac3182b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x19231c24847)) (.fork (leaf 0x16e2d459833) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1f21e43b839) (leaf 0x129822))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x16e2a453887) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14e23c44887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xb956b2d4)) (leaf 0x1fa3045e8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1942a835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1101a1) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14621c42883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11e21c07807)) (.fork (leaf 0x1622b45582d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc748b1)) (.fork (leaf 0x340580a012223044010) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc4581300)) (leaf 0x1822fc50841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 2 5 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xf21a424829) (leaf 0x122814))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ae2644b887) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf21d41c835)) (.fork (leaf 0x1e2304588a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21dc3a859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x105145) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3105209411822042804) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xb6d662ca)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1e43a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1822844f899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021fc3c861) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2d44a835) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23bc6786f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11e88c)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 1 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ce39471863)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1f23643c859)) (.fork (leaf 0x16e2cc51893) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23646b899)) (.fork (leaf 0x1f21e43a839) (leaf 0x12a824))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4c018)) (.fork (leaf 0x16e29c43827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15226444887) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xbbd702de)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1e2384688cd)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x1c629c51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10ea1b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb0559232)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fa3746685d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3a06c0a813)) (.fork (leaf 0x15a2944682d) (leaf 0x15a6ad558)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12163b272))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x120810)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 0 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc666138319983e0c6605b8ac08607316c181cc9906072f74181c0b91581004618080118022325a180cc8906030b04645401180220c0663b8c8685ff313462b402385fa008e0118c2e85fb0bf417fc2fb18310bf617e82ff857a302217ec2f905fb0bf45fc401185e2004217cc2f105f30be45f342f185e20bfe15d8bd285e30bc417fc01b05ff0bbc17fcbbd05ff2efc17fcbb505ff2edc17fcba705ff2e4c17fcb8d05ff2bac5c7401180220bfe17c82ff85fa0bfe01182ff85f60bfe15e82ff98e60bfe62682ff98ae0bfe63882ff98b60bfe5f382ff97f20bfe60482ff98320bfe61782ff988e0bfe61482ff98560bfe60f82ff982e0bfe60382ff97ee0bfe5f282ff97ba0bfe05d8ac08047008c17fc2fb1835008e01182ff857a302a011c2fd0047008c5fd42fd85f20bf617f8bea85f30be417ec2bb17a90be617882f985fa2f0a178c01b05e30be45d4401b9742006e15c8ba28023004400dcc4d18b10046008801b85fe006e011801b85f6006e15e801b8576006e17c801b9892006e625801b986a006e61b801b85e2006e5ea801b97d6006e5fd801b9816006e60d801b985a006e617801b9842006e60c801b9812006e5fc801b97ce006e5e9801b80360c065d48301977a0c065db83018c5e2afa00dcba10037006c5d142f185fa0bc617c82f197820bc65e182f1976e0bc65d482f181e22e8a008c2f100230bec008c2bd0023008c008c2ff00230aec008c2fd00230be4008c2ef002330c4008cc330023307c008cc1b0023302c008cbfb00232fa4008cbeb00232f74008cbd500232f04008cbc300232ed4008cbab00230044180cb8d17250bfe15d82ff86022f5a15dcbcb05770aec5e642f185f60bc61788c1c85f7303c17dc00318210bc615e82f185e2303215ecbff057b0af460042f180460bc61788bfc80470c64011c30100472fb4011cbef00472f74011cbd700472f2c011c02317990bc617882fb86322fc2178c2fb05e30bc45ed42fb85fe0bee17d8bc885ff0c0c17fc2ff17650c0e18d830386062e7a18dcf9306373e445c5431985e20c661808bd885e30bec178c2f1178d0bee17f82fb85f62ec217fc30305ff0bfc5ce43039f220c0e7c78b8886030bc4180c2fd17890bc617d82f185e22eba17dc2ff05f70bec5cd42ff9f1e0bfe7c68b8685fb0bc417ec2f917590bc617d82f185e22e6217dcf8d05f73e2c5c242f985e20be61778b9685e33e2c178cf8917050bbe7c482ef9f0e2e02176cf4d05db2b3c7a4400b8016381a175c00b1c090ba60058e0285cf002c70042d7801637fa166cdfd00172b1c6fd40098012002e5a4800a85970024165cb470015001e0048007968a002a002c005000f2cec00342c9800a0b2659c8006858f0014163cb37000d0b1600482c5961a002a001c00500072c0c00340018002000e57e800285870004161cafb00050b0600082c195f2000a15ec001057b2bdc00142bb80020aee57980028573000415ccaef00050ad656882b595922b8a150cacf05432b1c570429d95920a765688ade85372b1c14dcacf15b90a564d1800a851f2684005427b933a002a13cc99b001509d64cc800a84e7265c0054271932a002a137c993001509964b5800a84b7259c005425992c6002a12bc961001509564ae800a84a7255c005425192aa002a127c953001509364a7800a8493253400542439296002a120c00b04832524004423d801608f64a380088477002c11dc943001108de00582379282002211ac8e7000d08ce47280068447238c003422191c2001a10dc8df000d085e46e8006842b22e40034211916a001a104c8b3000d081e4588006840722bc00342019156001a0fbc8a7000d077e452800683b7228c00341d79142001a0eac89f000d071644e80068377226c00341a79132001a0d2c8730005068e4368002834321a4001419d8e26000a0c8c70f0005062e386800283031a14005417f8d06002a0bec67f001505ee33e800a82f319e400541778cee002a0b3c6730015055632c800282a7195c00141498caa000a0a2c5fd000d05062fd8006826317e4003412f8bee001a096c5f5000d049e2f88006824317b4001411f8bd6000a08ec5dd000504562ed80028223176400141078bae000a07cc5d3000503de2da800281eb16cc00140f38b5e000a078c5ad000503be219800881db10c400440dd8856002206dc42700110366207800881af103400440d588120022069c4030011030e2008008816b0ffc00440ad87ee0022054c3f5001102261f88008810f0024043c3ef00150216004808587d6002a041c00901070fa4005408186d6001203fc369000901f61b3800480f70d94002407986c6001203bc35f000901d61a2800480e70d0c0024071867e0012037c33d000901b619d800480d70cbc002405b865a001202cc3290009015e00280578646001a02ac00500ab0c840034053800a014e18f800680a30014028c31d000d013e002804f8636001a026c17b0001012e0bc8000809303cc004404781de0022020c0ed001100ee06e8000807303540004035810e0012019c081000900c603f8004805f01ec002402d80f20012015c075000100a60358000804f0164000402580aa0002011c04f000100860268000803f012c000401d8066000200dc0310001006601780008027009c000400f804a0002006c0230001) (ReplayFast.packedGroup 6 0x139e3e68ac2818f019c06344e195aa138652f83e289bf22f426fc8c7053913764dd8a8e89b71f4c26dc7cb09b72b0c26dc0fd09b7066c0f544d9820613660848ad889af1e8c26ac7c30ff9134655e84d18b5213465aa85a089131224268ca331585133e50084cf96ca27ea0f4cac303d3067c0f444cd891a13364fd84cd93fa13364b684cb93560ad2264c87f0993222c179c2f3159912fe4ff84bf96e627f225ecabf097b173425ec8d50c7d128e22184a3887e128e25189f889772b5c25dca610977139c56a43e795a60f9e4c183e787ce295a17ac2f5159912de52b8ad289130f9c244c48915a512be0678ac080ef192455f405980b201de03b84af805e0a6a256ca5115a512ae4418acc83cf079c56144a98e3612a6391816a894721fc56644a195ae128651084a18f962ada24fcacd093f0c2c24fc27f05e512760b5849d82e61276020849d81ba0a8224bcad3092f26045284495818e2b02248c69109231cc43b0448f95ae123e52f848f8f862ada167c2cf159512364e9848d939a0ad20f2c1e51585122e4f1848b93ca0ad21f8c6a907e111fe562847d8e361fe223dc8090b3d078e0f18ac2864b0c94569447588ea3ad223cc4751d6d11de23a8eb888e711cc78b44759d5e11d61648eb088e73c3c239c2cb1e2110ae2158ecc88e310ac767445d88563b4222dc18908b71c7c09e437986f20cc222cca0908b3282c0db445795aa115e0dc84578432147222aca2115ad114e562845395ae114e38f84538f961fea1fdc00707f51146040829a889f1f0c3ff41eb83d62b0a16ac2d515950b4e1698aca889b260c226c985026d1126505844988da2b52222c3a9088b2944222c255088b25dc15a4441958a10e63e587fe86530ca45694433941210ce50884318a3a2b52217c14d085f10dc0b6442d82e610b610981c088573b1c215c0051d9110a633387f8884f10641fd442581b610960768170882706340e1440f8f5e103e0c681bc881b2954569440b8986102e4c68a508813281c204c8fd1151101e55a8ad6880b024c202c607080b031c201c061157910064678a5487fb001c1fec9b507f908d656b8235956208d611a8ab687df08c41f7c23907dd0ffe18983ff936627e21fec81512b1039e0738ac087f3242c14e43f795860fde39583f78d721dfa1facac307eb23241fac8bf07e70a741f9c72d07e718543be43ef95ae0fbe50483ef95860fbe51083ef87de0fce2b583f394aa0fce52b83f38ad20fce4b683f387e60fd652e83f594b60fd615a83f58e560fd63be83f5840e0fd655f83f591920fd630a829c87e72b5c1f9cac307e72ad41f9cab707e708041f9c9e907e727341f9ca9907e70ad41f9c1a707e7085c1f9c72b07e70a741f9c77d07e7185455f43f18d620ad21f7cac307df2b5c1f7ca0907df28841f7c56b07df25dc52b43ed84620fb6125833487d71b6c1f5c6e105690fa62d38abc87cf288c56b43e58d3e0f9634682b487c72b541f1ca09152d0f7e22f83df88ca0f7654b8ad487b705c41ecc14707b3053415043d582260f5620a813a879f02ec1e7c20b02e50f2656083c991f60f2647c83c981960f060338acc877b2afc1dec615077b180c32243b785960a821dac9d3076b25b44ff4045957e011601e8045808a0ed655e83b58c0e18fa1d8cac507630cdc3fc43af81ca0ebe07483ad8ff22b121d4ca5515a50b6616c8aca874f3e147ca431f863e3a221d2c31f1d0d0e8618f8e84873f0c7c741431b863635021cdc31b1a7d0e5618d8d3c871b0c6c69d437d863634e21bbc31b1a6d00460088cce86070c0c65d4371860632e21b7c303196d0dae1818cb486d30c0c6594301860232521b3c30119250d961808c9086c70c04647436186023232011c02319090bf617e8c6a86bf0bf463442f985f231021aec2f9187d0c7618e8c2486ab0c7461142fb85f630521a9c2fb18250af615e8c04868b0af460142f185e22fd218cc31917c50d0e18c8be085770aec5e8434185762f3a00dc01b174d0cfe00d8ba485df0bbc5ca433d85de2e4a19dcf8716fd0ce65688a1885332b1c14c4297958e0a5a19bc669157d0cd63ff8ac4866707a4561432f81260cbe047832f8c7e0cb62e28abc86572b4c194ca0914a10c9e56983259442294a191cacb064709fc191c30b059d0c8652f8a92863f39f418fc0011cfd0c6e699831b858634d217fcd5305ff06646aa402385fa008e637802380460bfa17ec2f905fb0bf418d402385fa008e0118c4685f30c7417cc2f9184d0bf617c82fd85fa30aa18ecc1f063b3084049cac10127024c18ecabd063b182c55f431b98860c6e6268c5485f30be418dc2fb182d0be617c831b857a301a17cc2f105f30be45fb42f186320bc61788be486332f7418ccbdf00d301a45604011860600460088cbc860732bc181c2c519610046008830380460c0e17e830399560c0e64d8303989a0c0e181831998ae0c666228319988e0c6661b831998520c6661083198c5a2afa181c30106070044181c2f106070be4181c2bd06070bf4181c2fb060732ac181cc4d060732b4181cc95060731dc181cc85060731b4181c30306332f9418ccbf706330c6418dcc070637305c615431985e20c6617c8319857a0c6617d831999320c66636831998de0c6662d831998aa0c66621831986060c665f2831997ee0c666038319982e)) (q (ReplayFast.packedGroup 6 0x76074801d84f60076139801d8a4a00762a6801d8a6a007602e801d80be0076123801d848a0076153801d831a0076034801d8a460076566801d957a007617f801d95aa0076769801d9932007663b801d80460076180801d994e0076181801d802200760a9801d9b560076777801d9c6e007600e818b8002062e1ce818b87c2062e59e818b869e062e294818b8a7a062e1ac818b95a6062e7af818b9d46062e62d818b819a062e002818b957e062e250818b9eca062e1af818b8126062e491818b8cc6062e6c2818b9eba062e641818b924e062e1b3818b8afe062e652818b8d4e062e1b8818b999a062e673818b85aa062e14e818b8812062e7aa818b85da062e2a7818b8126062e75e818b95a6062e76f818b8002062e745818b959a062e55e818b8566062e733818b9ad6062e56a818b829e062e680818b9a36062e6ce818b9a8a062e6e1818b84e6062e797818b84f6062e79c818b852a062e728818b851e062e004818b9e46062e11b818b9e0e062e120818b8892062e65f818b9532062e528818b9992062e672818b99fe062e68b818b9a5e062e18d818b9aa2062e6b3818b9afe062e6cc818b9b52062e6df818b9ba2062e6f0818b9bee062e005818b9c32062e718818b9c96062e731818b9cf2062e18f818b9d2e062e7a1818b93fa062e4c1818b930a062e7a3818b90aa062e674818b8d4a062e78c818b9e7e062e2d0818b99f2062e79a818b8222062e2b6818b9a26062e795818b95b6062e695818b9e42062e0c5840b8736102e239840b99a6102e6a7840b9e1a102e66f840b9ac6102e67a840b9af6102e687840b9b2a102e6d3840b9a4e102e6dd840b872a102e6e7840b9a9a102e6ef840b9abe102e6f9840b9aee102e175840b9b22102e70b840b9b4a102e716840b9b6e102e723840b9b9a102e72f840b9bba102e73a840b9bde102e1d2840b85d2102e74a840b9c2a102e750840b9c52102e756840b9c86102e23b840b9cb6102e762840b9ce2102e22e840b8742102e76e840b9d26102e775840b9d3e102e77d840b9d56102e781840b88f2102e77b840b9d86102e773840b88e23b6a204cf4f081311247a842d59026102200ec209003b2b5c00ec489003b2b0400ec54d003b148c00ec01d05ab025409841af8b86167a098c18d026307c40e0401d9582007629a801d80ba007602f801d848a0076123801d95b200760c6801d80d20076566801d95aa007627f801d8a760076066801d800a00761c8801d812600761f0801d967a00761ac801d95a60076250801d8a9e0076224801d835e007654c801d94a2007647e801d853a007600e8131884604c626c8131806e04da00ecabf003b2af400ec5c3003b102c00ec643003b028400ec131003b079400ec3e9003b003c00ec01d05ab205c16a454f83e206fa2a3c14f0a8f09cc2a3c27b0a8f0a3c2a3c5470a9f12fc2a7cacb0a9f15342a742b39c120ace40b8e0a854f386c153ce1d054f0a9c159c2b315b1153e113854f8a86153e58e854f9586153e2b2854f89422b4a2a6c5230a81152e566854b80d2152e030854b90c6152e4048abc8a8f09ec2a3c28f0a8d15260c18ad88a8f2b042a3c0950a8f11ac2a3c5650a8f2b5c2a3cab70a8f2b4c2a3ca210a8f2b0c2a3c1f108251516560854581d215163f485458fe2151608f85458a4a1516139854584f6151614785458dc615163d885458f5a151656a8545870215162b2854593fa151656b8545956e15165698545897e15162998545944215165658545958615160c6854583e215162a085458a86151604a854588d606f22a1cac10a8713fc2a1c53b0a8713941124541873215061a483e08a7f063429fc1f1038114ee560853b89fe14ea29ecac10a7b0d3c29ec5290a770a6c29dc08d019914e61c08539870614e656a853996ce2a62113cac1044f13fc1134537958214de1c08537869e14de2948227819a089e1138537845a14de272853780620a6a291c53313f9147e291851e8a6b2b0429ac4950a6b032c29ac09509fd14ce1898533897e2b2a08fc525023f09cc08fc27b023f0a3c08fc11f0a672b14299c7e90a35147630a851d8c460a7208fc0eb023f1fd408fc51d023f2b5c08fc527023f146c08fcb69023f052408fc191023f1f7408fc7df023f15fc08fc66d023f19ac08fc11f0a6704844fe453194422aea292c5250a632b54298c28f0a6324dc298c2730a632a64298c93b0a6324cc298c27b0a6314c4299cac50a6715ac299cad30a67149c299ca3d140114c63338abe8a5f01a4297c0670a3d14b6031852b811e1252294c3490a530d3c27f452795722b5a292c5250a4f0624293c2730a4f24ec293c27b13f9149614a852584e6149649b85259276149629285278a3e149e21f8527829e149e13d85279582149e033852782de149e37789fc8a4b1bd4292c14f0a4b1494293c1890a4f01a40b9452592761496139852584f627f2291cacd0a472d64432452195262b5228fc8611599147611c851b95662b5a28cc4950a2b023c55e45138c822afa273c24b09cd142654a8ad48a0b1f2c282c18d158514063bf8ac2866f0cdc280c381019913fe05584ff81620a6a27ac10b09eb03f415044f3958a13ce19b87fc89e306340df44ef906a13be41f8ada89db2b34276c21709db08cc43244eb8c7e13ae02284eb8ba22b2a274c3810929) (ReplayFast.packedGroup 6 0xaee17882bb86320aee15d82ef80360bbe5dd82ef976e0bbe1778301957a0c0601f8bb485df008c177c2f905df0c74177c2fb05df0af4177c2f105df0c64177c2bb05df006c177cbbb05df2edc177cabf05df171c5da402380460bbe17e82ef989a314a011c02305df32a4177c36705df31dc641401b80360bbe177830186760c065be830196f60c0619e8301971a0c065738b8e80470c04011cc77004516166a185858312351211cc58504732b1411ccdd5047308e46e945859baa16162738dd28b073a8c2c1c2c71d49160656085819daa16061c18ed28aff3c142bfc0071e0d158e78d856385563c622b0cf230ac30024792455f9ed6157e25d8f688a8f3d3c2a3c5470abf2b4c2afc4651ea1151e7a785479ea2151e2a3855f94162b522aecf570abb3d64244c48915ad156e1c0855b870614822acc6010539155e2208ad6820b043c082c10515b1015e70480579016382a02aca210819014602b805180aa0146028853a8aab2b0c2aac0710aab01bc0f045538efa2b0a2a8c4a11585152e002829c833f1cbc0cfc19f1585151e7a7854788da3d42299c21705391496569852583f2149624184d28957190c55f40ff958603fe04980ff8c5a03fe0dc80ff83321df207dc0ff01f703ec56c42af855e2b62243c469090f13d409d44498202112608982a0861f0c3c255442393fa108e5b08a00803b1e2c00e440f9586103e51f840f8c6a1df2147c98313fd09ee2b5827b95a609ce2248ad683eb01840b940eb986a03ae3128c3681d3000c14e401d81d200760c4801d803a03ae3fa80eb81d607d613d81f5851e07d62b581f595a607d624381f583f609da0d0ccd103431acc66941918d5e2b6a0a9c0670a95048615589fe823f2bb4065411d86e604761bd829a81d30074074c7f501d303ac074c27301d309ec074c28f01d327f4074c4bf01d314cc074c0e9023b103c08ec11f023b068408ec121023b007408ec7f5023b03ac08ec153023b149408ec273023b09ec08ec28f023b090408ec569023b15ac08ecad5023b2b4c08ecad7023b1ecc08ecb67023b2b0408ec66b023b102408ec14f023b14e408ec66d023b19c408ec217023b07d408ec57f023b160c08ecac3023b2afc08ec6ed023b223c08eca21023b101408ec88d023b062c08ec3a9023b23f408ec191023b080408ec635023b1bac08ec29d023b0474211c1110847000c211c72d0bfd103e211840f890e103a074c12101d115162cf8abc8a57024c295c08f0a572afc295cabd0a571874295c5bd0c85121e11884878472121e56b848795861126510818a88472b4c2b5442195ae1086244818a81d30074074c7f501d303ac074c11f01d3054c074c52501d31bcc074440f830a09da204ca9915a90a5651e818a81d319ac074c7b701d319bc074ca730f71007613d801d84e60076147801d958a00763f8801d8fd20076560801d81d200762a2801d829e007600e82958a720a561bf829586f60a565668295852a10260308409811e1026067840982e610260538409815e102627f840993fa102625f840993fe1026441840995961026294840888170b44205cae905b1102615582a385462b2a155c9850557108456942a3807a0a8e0c182a3830e0a8e16882a385460aae1558ad886bf0aec18c42ff85520a8214acac1052b0dec14ac273052b0e0414ac28f052b2b5414ac383052b2a6414ac37f052b03a414ac27b052b0a5417fcabd05ff0bfc1afc35f08132b5c204c4890813102c204cad308131194204c409081f27fc207c421081f07fc2694409959a10265608409869610261ab840989fe10265658409819e1026404840888172884205c13115851026034885e86bf09ec1afc28f03150bfe1c182ff87020bfe56a82ff95320bfe1bd82ff86e60bfe04682ff85360bfe17f835f93fe0d7e51e818a85ff2b4c17fc46505ff2b4c17fc34b05ff2b5c17fc9ff05ff108417fcab705ff121c17fc1ff09a50076562801d95820076074801d8fe2007608f801d8a4a0076139801d84f6007611b801d803a0bfe03382ff8a6a0bfe2a682ff897e2b2a11bcac1046f0184295401d958a00763f8801d84e6007613d801d803a08de25f8aca803b2b1400ec525003b047c00ec7f1003b1fa400ecac1003b03a400ec273003b09ec00ec28f003b007411bcac3046f128411bc54d046f148c11bcad3046f0d5c11bc3e1046f0e4411bc9ff046f108411bcad7046f14ec11bcab7046f118c11bc489046f07fc269401d84f60076139801d8a4a0076562801d8fe20076560801d81d200762a2801d823e00763f4801d8a8e007656a801d8f5e00762a6801d897e0076291801d803a08de569823783e608de1ab823787c208de1c882378a7608de04a823788c6103a00ec27b003b09cc00ec28f003b007411bc9ff046f2b5c11bca45156d0076560801d81d2007613d801d84e60076292801d8a9a0076291801d9bc60076562801d803a08de1ac823787c208de1c882378a7608de04a8130803b063400ecad5003b375400ec01d046f282c2a7418b956e2b5a00ec18d003b2b0400ec0e9003b09ec00ec273003b149400ec54d003b14d400ec14f003b103400ec01d031708b40c5c0bb02610076147801d9ed600767b8801d9f0600761d3801d9ef600767bf801d9eee00767b7801d95ae0076244801d9eae0076104801d9582))) (q (q (ReplayFast.packedGroup 6 0x360218dcd19063500460088cfe86cf004467e42fd85fa0d9a1afc35f18a10af615e8c508bf33dec7bf433b971a0cea238cb8d08e10e6e1cd85f88bfb0e6c77645fb87363b9a1cac3951dc917e61ca8ee8857b0af461d42bb857a0aea1afc2bd06bd157e7b2855e85db3d1c176445d9dfa11722fbcefb08b910ae74c842a8beb3a5c215431f9cf60c7a2f9ce79063d0e9673b83a48be339d41d243a19ce60e822f7ce7107410e7e737839e8bdb39b41cf45eb8bd6388a166c2cd1c2117ae1668e0c801737e400545e79bee002a175cdf505d517966f982ea85d337c417445df9bde0ba2173cded05cd17766f582e685af177416b42f19bce0b5a166c2f1059917761788de8871b37041c645db9b7e0e321becdbd06f917666dd837c86ef36e41bb45d79b6e0dda1b4cdb506d117566d983688473175411c43619b5e08e2178c2f106c117561788db08ba7366c2ee45cb9b3217722e4cd970bbd16fe6ca85de8b77364c2f245b99b2217922dbcd8f0bf116166c685f88b07160c2fd43559b1217ea178c2f106a9160e6c582f185e235b22c0cd7105e30bc46ab457f85e2356a18dcd3106350d4e69683528ac734ac1a943459a520d122b0cd2706890d0e69283428abb348c1a143418aba0d0219fcd1f06810bc6178833e8abb3484178c2f11a09151e68482f185e233aa23cccef05e30bc466a447799b20bc61788cc088eb0bc46624371994a0dc21b7cca306dd0dae23a836a863b327c1b542f185e20c7223ac2f119410d9e641836686cb32041b2447398fe0d921b1c47306c50bee63d836285e30bc417d447398fa0bc61788c5e85f30bc463142bb85f20aea1aec35d05750bc662782f185e230e21afc2f11879006e00d835e874f3e0c1d3433b96f60cea238cb7d06750bb62ae82ed85da151a22ec56108bb158c22ec47308bb3c0c2bf442b885616ea1cdc39b0b7d0e561ca8580885711d422e439b873611c21cac395085511d623a8ec487370e6c7614395872a3b0223ac58308ed0e6e1cd8478872b0e5423a45839d4217221cdce9f0b950e5674e8582859b3794166438d8bae16da1bec5d90ba50dde2ed85d486d317cc2f742398bea08e21b0c5ed06c336b42f843559b0e17da18dc31b0b710d4e1cd85e6868b0e542f54343871a17f21a0c37d0bfd0cfe2c2833f9a3a0dda18ecc9d06d10bee63c8360857b0af418e42f185e20d5215ec2bd05f50bc619f8352857b0bc415e433f868a0cfe5f9833f86860cfe5dc834086770cfc19dc33b17210d661ac859f8b3e2b2a32dca0b0cb711b456a4537869214da29ec3490a79033e3d780ce8b5b1a842d644e98cd213a219bc337158113ae2758abe88a715a42294445888a2b4a2d7c9bb0b5d135e26b8ac485ab0b1c16a44f381ca13ca26ec7b109b914e629c855a884f001c213442988522b121bcc2c706f110062008ad286db00141b6430580020c120f0c1e1158519663fe8ac485870b0c38a46578ff62b12168c2d1159519565588ad68ca71de4561465194a62b4a327c781158519363bf8ac28c971dec5614649951e2b52323c00913490b06162868681bf0b0406f434785920d1a322c8631599190e4328acc8c83001c4ac45a18b422af213bc2771589134e2698ad28c7f294456945a98b522af2065c0cb158118ee31f8abe819b033456042f785ee2b32198c2c7066103260648ac08c6f191455f4017802e2af2317c8291595064e0c9862f8e7a2b0a310c5c7157d187e569861f941a186e4bb84b68c232174566460f95aa183e5048a8e8c170b1c454460593b218164ed8ada88230b2c208401b80362eea2c2c5851a8d17fe2c28d488bfb16146a545fb9b3a36822fccd9d1b4517de6ce8d9e8beb370c6e445f39b86372a2f8cdc31b8d08e611c8dd88bdf08e46ed45ed8472375a2c1c5831d5116062c08ed88bd716146a645e78b0a353a2f2cd9d1b49177e6ce8da68bbb36746d445db9b8637322eccdc31b9d175e6e18dd08bab08e46ee45d38472377a2e5c5831d5517262c18eac8b7f160476d45bb8b023b722bfc57f1e19158e2b18f208ac3158479545b98b0a35422dbc2391bc1157e2af8f6e8047008c66545478a8e3d522aec55d1eb900460088ce68b6b1b8c2dac6dd056916ce20a85b3821604ea2d8cad30b63233c52a43c1937a0f064dc83c1878205b22d7c9bd0b5f26e42d7c3c102d516b640785ad936e25622d5c5750b5715bc56d45a780ce169e21f816a83eb13fc11440cf9582033e3d880cf83ea033e03080cf8372033e10980ce8b4b26ec2d2c71b13f1080e34b82038d26080e55e820380c205aa100cad704030804101c2031569168e35185a38d220ad22cfc8d9157d16764c1859b944212da28ccac10a3301a428cc5e90a31166612d859782fa0ad22cac06d053516464dc8acc8b1f0c4c2c7ca010b1f2d8429145158b861452264c87f09932b34264c06309911636046829a899321fc264c4c90b1b09fc566458b8d360ff2032cacd00cb019424f45898d321626344848c8b0f06540df42df8b462af211fc23f05bf1f6456142db85b60b7e16f8ad8867b2b0419ec0ab067b023406443038b860c0e2e38302863307ec18cc98306330aac181c18502650c060c6830183320c06561830194420bbe1f8877e8577313462940118022008e181802380460aee17c82bb863a0aee17d82bb857a) (ReplayFast.packedGroup 6 0x1b260d886c983560cca340ce510d0320f4727466b9c5e19ae715866b8cd61a02362c8f31535191656986458cd2191235bc96d0d67287425b411182221592358c1f915851a9e4b686a7943a2962088c1110d4f19a4353cad30c891a9603086a580ce1a92322c4430c8b1c04322cac10c8b0e04322c4bb0c8b15a4322cad70c8b1914353c7ed0d4f0624353c9eb0d4f062c353c16b0d4f169c353ca1d0d4f0184352cacd0d4b2af4352c9a90b45191622186458e02191656086458882191619a86459586191627186458f8619161f686458bd619165668645935219161db86458d0e19160b5864587b61916030864585961a921dbc16d076f01841dbc0bb076f2af41dbc22d076f168c1dbc19b076d17ae56085eb80ce17ae2d385eb8d0e05b2088c565022304442f5c5eb0c8b2b4c322c8d50c8b2b2c322c6450d4f0484353c4170d4f15a4353cad70d4f0cd4353c3b50d4f2aac353c9cd0d4f138c353c61f0d4f0ad4353c2c50541191656986458cd2191633386458222191646a8645917e191646486458c7a19162f586458cc6191632f86458d4e191656186448d03391c340ce430d03397c340ce5b0d0317c4340c5ef0d033a54340ce930d0319b4340c5fb0d033bdc2fb4645959619160498645958219161c086458976191627c86458ad2191656b8645866a19161da86458f86191633e864589c6191627a86458c8a1a063438681843a1a060a7868182721a060658681807a1a06034868180ce1a0655e868187d21a0656686818d221a0635186818b461a0624686818c8e1a0641c868189de1a062b6829c8c8b0fb4322c3b50c8b2b2c322cac10c8b1a04322c6af0c8b2af4322caed0c8b00f4322c16d0c8b1a14322c64507c91abe1f686af8d3a1abe0b686af81761abe0c6822c8d4f19cc353c3350ad1044608886a795a61592352c5a3157919ce3e58ad6822304442b2445588aa101a12cc96d04b327fc12cc2590ca1044608886738bd619ce0498673958219ce1c086738cc619ce33486738cbe19ce25d867389f219ce2b4867395ae19ce33d8673866a19ce3e58673876a19ce34a867381da19ce33e8673958619ce565867389ea19ce0a38673843a19ce0a78673854219ce0658673882e19ce034867380c219ce0338673827219ce55e8673959a19ce01f86738ce61a9634886a58d461a962d186a587d21a9624686a581ea1a96277864682231594088c5eb02230614088c33502230444352c2ab0d4b0484352c6510d4b2aac56b4645861e191629186458616191613c86448d0301a4340c6ff02d904462f58111830a044619a81118d02044656181118cfa04460498111958204461c081118cc6044633481118cbe044625d811189f2044656b8111876a0446271811189ea044634381118d2a044656581118d32044601f81118ce6044601e8111957a044634881118d46044634e81118b460446246811182da04464fe811180d20446033811187d20446566811181ea0446277811190ee044656d81118222191a34ccac30d3307c409b469593021a5625f868995561942343c1570d0f0874065468595961a1629b868595821a161c0868587c21a16167868585a21a1602d868580da089a341c05b05351a062208ad68cff1bfc0b5467d8f9e2b5a33dc1710cf705d433dc69d080519e604984aa8cef13d433bc1f9027517ae2f5867795a6159210dc6110437191410dc1a70437086c14e4675807a2af2317c87d0c5d19ce0498673807e12aa338c1890ce3116c338caf1027519be561866f8ca619be5108ad68c432b5c310c4a10c4327bc193403f807e18863108abc8bd71c5c2f5cac10bd71bdc2f5c1890bd7169c2f5cacd0bd71fb42f5c0930bd7198c2f5c65f0bd712ec2f5c4f90bd72b5c2f5c1710bd705ac2f5c0690bd701842f5cabd0bd71a442f5c6a30bd712342f5c18b0bd728742f5ca1f0bd7168c2f5c14f0bd7191c2f5c8390bd713bc2f5c5bd0bd70fa42f5c0f50bd715b42f5c29d0bd7232425545b7828a0a72048c0f50955022e045809181220a6a2d6c8bf05390d6e1ad85ad91a22b4a2c1ce3b1cb1160671d8e5286c3383c71042cd859a389a178ce0f1c4d0b9e1b082e6847308e4178457f86c20bc22a3cd6f0b6d0d566b78354867f0cfc6ac447588ea341a26ecced1a0d11e66768d0c88ef330c66b431d9986337217cc2f906390bee17d831c85af17ac166c2cd05af0b5c11cc2390683160c1a0c581068315fc1a0c34108ef151c23ac47906d711dc1b5c47506d70be41b5436392f216b217cc2f906c50af626e8ad48037006c15e435d80360d7215dc01b057517f600d85fc8bd7006c2f542cd80360b3216bc01b05ad08e600d82388b07006c2c14581803616022bfc01b0afd0d0600d83408a8f006c2a34479803611e223bc01b08ed11d600d847486d7006c1b5436380360d8a1afc01b06bd0be600d82f8893324b448342fd9472286a14fc499053d0aee15d82fc8bfb0aec632435d86ba17f21afc35f18c10af615e8c608bfb0af463342f9857a0be22afc55f1eed0bb679f82ec88bb117479a45f78bee3cd2215c42b0bf919b62158eea8beb17d4775431f9cca0c7a2f9ce650be519ae73185f28ccb38cc72546619c62392a2f3ce331c99002e0058e188ba7179c70c438d8ba60e322edc5d30bb5172e2e585da8cbb359c6bf45ff9ace)) (q (ReplayFast.packedGroup 6 0x663a880198fd200663f880198e9e006625d80198d2200663518019820a006624680198942006628d8019831600662108019958600661048019943a006615a80199352006600e80198c8e006618a801993fe006625f80198a46006609080198a9a00664258019909200661198019948600663058019853a00660018019853600661a7801987c2006633c8019843a006610c8019815e0066107801982e200660b68019844e006601480198306006627a8019873a00660f08019806e006600c82d08cf32b0433cc095066d019603286798d2e19e655e8679958219e63348679870208da032c0650ac914de14883fa84b32af408fc11f04b3018412cc21d02d90196569806580ca096600382599582096656b825984b214de34e85378d1a14de38d8537899a14de55e8537822214de1878537823e14de56585378a5214de01e8537883a14de14482ce84b32b0412cc53704b3169c12ccacd04b313e412cc16b04b3018412ccabd04b3019412cc4f704b32b4c12cc10504b3107412cc3fb04b3205c12ccad704b3001c12cc69104b3123412cc06904b319a412cc38104b3101412cc17104b3198c12cc65f04b312ec12cc21d04b3053c12cc33704b3096433cc7ed0cf31c5c33cc51b0cf3062c33cc2090cf3287433cc6a50cf30ad433cc6470cf320e433cc4ef0cf316f433cc3e90cf303d433cc56d0cf319e4343c8c905390966560825980c2096655e82598d220966034825995ae09662b482598cc6096632f82598976096619a825984b21a1e33e8687876a1a1e15a86878c8e1a1e41c868789de1a1e2de868787d21a1e07a86878ada1a1e33c8687919216b2322c5690c8b0c5c56b462f90fa2b3229bcad70a6f1c8c29bcad30a6f019429bc0070a6f199c29bc6690a6f13dc29bc4f90a6f15a429bc3170a6f110429bcac30a6f0fb429bc2270a6f1a7429bc68d0a6f2af429bc1110a6f2b2c29bc41d0a6f0a241fd411195a6044646a8110823f2b0408fc381023f19a408fc11f066d089e56b8227800e089e56082278702089e2f58227830e089e0c182278d0e089e566822782da089e030822780ba089e55e82278d22089e0828227891a089e20e82278a6e089e12c822787f6089e2918227897e089e141822787c2089e113862f872e18be1c9862f80da18be56c862f806e0b4218bc7c306690c5624689fc85332b3414ccabd0533205c14cc2bf05330a6418ac315062f0a7c18b406580ca1912082cacb020b2354082cacb020b2024082c981020b171431740fb81f6041608282a08cf700fc09c46458cd21916560864587021916066864589f21916322867b8e3619ee391867b843a05c2322c6690c8b15a4322cad70c8b1104322c4f70c8b2b04322c3810c8b2b0c322c0cd0c8b086412944cb922e0a7212ccb7704b31a9412cc96d13f5094e0f881c282232b4c088c98102231944088cad70223164c088ca1d099501962b280658222019633380659582019633480658976019656980658c8a0196032825391aa094e565825384b2094e37b82538fda094e0c482538b4e094e566825384a613e2309c10b05410ede0c583b794862802129cad704a7094c1dbc67b076f05ac1dbc061076f2af41dbc691076f12341dbc18b076f290c1dbca1d076f28041dbc5a3076f21241dbc14f0c8d096656b825984a6096656082598702096627c82598ad209662208259866a0966561825989c609663e1825989ea09661f682598c2609662468259939a0966346825984b20ede34383b68c271394309cad70c270ed4309cac10c270e04309c4bb0c2727fc309c9fd0c27290c309c5270c271534309c08b0c272af4309c69d0c27168c309c6af0c2717ac309c14f0c272b34309c8490c8d019656b8065822201963228065958201961c080658cd2019603286139596184e2c986138dee184e0c486138b4e184e56686139012184e55e861395da184e0658613843a05ca2c9cad30b2715a42c9c69506690e8e03c829a84b30b1412cc69104b30a8412ccabd04b3105c12cc03d0271019656b806595a6019608880658c8a019612980658126019656080658cc6019633480658cce019632f80658976019627c806580ca096637b82598fda09660c482598e2e09662d382598cf609660b58259959a09660308259957a096634882598b2609664098259891a096625582598a3609660c582598412096650e82598b4609660a782598c8e096641c825989de0966309829c80cb15a4032c4f900cb2b5c032cad300cb094c032cac100cb0e04032c4bb00cb0964032c33500cb138c032c7c300cb0e8c032c69d00cb1a34032c6f100cb0f94032cabd00cb1334032c48d00cb191c032c84900c90e8e56b83a395a60e8e2b483a388820e8e56183a389ea0e8e36883a384b20e8e27c83a384a60e8e56083a387020e8e25d83a38bd60e8e56683a387461a6633d869982d61a660a7869980c21a6655e86998d221a662d18699891a1a663238699909227f21d1cad307472b5c1d1c569074711041d1cac307470fb41d1c4f5074713e41d1cac107470e041d1c4bb0747061c1d1c18307471a1c1d1c16d074714dc1d1c3b7074701741d1c9cd074727fc1d1c1210747148c1d1ca3d07471a641d1c3e10747149c1d1c037073b0e741d1c3a315b11b462b486d188821b4656186d187da1b461d486d18912) (q (ReplayFast.packedGroup 6 0x5d4015c309005700ac26c42b98a6a0ae60d882b98d920a6603a81ea80cb032c032c15f04590076032801d803a2af2032c66900cb2b04032c38100cb1014032cad300cb2b5c032c4f700cb138c032c01900cb12ec032c0650533047c14cc29905731c5c15cc72305731fb415ccad305732b0415cc06705732b3415cc2c30573018415cc069057319a415cc3810573101415ccad70573198c15cc65f05730ae417fc48d05ff146c17fc18b05ff082417fca1d05ff0ad417fc9a905ff0bfc19bc171066f053c19bc647066f20e419bc4ef066f16f419bc56d066f151419bc81305390bfe4d482ff8b520bfe2de82ff89de0bfe32382ff829e05c215cc71705731fb415cc7f105732b5c15ccad30573198c15cc65f05730ae417fc18105ff15d417fc57905ff15bc17fc5ab05ff1d8417fc60505ff283c17fc51b05ff062c17fc20905ff245414e42b9858a0ae639182b995a60ae656082b980ce0ae656682b9820a0ae603082b980d20ae62d482b98c7a0ae631082b989a22b0a14cc01905332b4c14ccac1053319a414cc38105332b5c14cc4050533019414cc11f053315a414cc4f705330a6415cc3370573110415cc219057302ec15cc25315850a6600c829995a60a6656082998cd20a661c0829995ae0a662028299823e0a660338299959a0a66161829989ee0a66271829989760a663f4829985320ae610e82b984320ae605d82b985720bfe24682ff89420bfe1298ac285732b0415cc06705732b3415cc1050573199c15cc529057302ec15cc0a70573017415cc05f0573018415cc06905732b5c15cc6690573198c15cc65f05730b1415cc1710573060c15cc67905731a5415cc30905732b6415cc2b905ff0bfc2a8c5750aa318142a8c2530aa10bfe33c82ff8b420bfe2d482ff902e0bfe19882ff87f60bfe34382ff85fe13fa34acad70d2b0f8434ac1e10d2b15d434ac56f0d2b089c34ac6050d2b247428d4679883a19e620b82a083c316840f0c81703c119be79c866f93ba3cda19bc3370cdf0064337cac10cdf019c337cacd0cdf0b0c337c1050cdf0184337c0690cdf19a4337c3810cdf1014337c5690cdf13dc337cad70cdf1394337c4e30cdf198c337c65f0cdf12ec337c4410cdf0cd4337c3170cdf2b0c337c67d0cdf092c337c18d0cdf08b4337c1570cdf053c337c1470cdf1344337c66f0cf3060433cc5750cf315e433cc56f0cf316ac33cc7610cf3181433cc8770cf3025433cc53b0cf3283c33cc9fb0cf30b2433cc29d0cf328f433cc9150a4d19be331866f8cbe19be246866f8cde19e618a867993f619e64d4867992da0ad2337c48d0cdf2ddc337c3b50cdf0ad4337c6470cdf2124337c4ef0cdf16f42a244d18b4213462d484d1902e134601f84d189a219be150866f89ea19be20b813885330cdc14cc01905332b4c14ccac1053319a414cc38105332b5c14cc4050533019414cc11f0533019c14ccacd05330b0c14cc105053313dc14cc6630533197c14cc4bb05331fc414cc7e9053319e414cc3c705330ecc14cc30f05330c2414cc2990cdf1234337c3150cdf062c337c9fb0cdf26a4337ca3d0cdf290c222429995820a6608f829980ce0a665668299820a0a6602e829980be0a66030829980d20a66202829995ae0a66272829989760a6614c866f883a19be1fd866f902e19be141866f856e19be15f866f8a8a19be2d0866f8c6619be2de866f82fa19be2ba866f8cde1a56302869583621a5629d869588421a5609b8695868e1a5604d84d885332b0414cc40505332b3414cc1050533138c14cc2c505330a8414cc41705332b5c14cc4e505332b0414cc4bb0533025414cc1b1053314ec14cc2c905330aa414cc2990d2b1a1c34ac5450d2b16a434ac8130d2b15d434ac5790d2b15bc34ac2270d2b181434ac29d0d2b245428d4687807e1a1e2e282d285332b3414cc2990d0f205c343c1370d0f1514343c4f50d0f1124343c6330cdd19e63f48679866e19e600c86798cce19e656086798cd219e61c0867995ae19e608f867980ce19e65668679858619e6082867989ca19e633186798cbe19e625d86798cf21a1e24686878a361a1e2a08687812a14ea33ccac10cf30e0433cc11f0cf3019c33ccacd0cf3041433cc0610cf301a433cc4050cf313dc33ccad70cf3139433cc4bb0cf319e4343c41d0d0f0fec343c8170d0f0a0c343c5450d0f1684343c5bd0d0f15d4343c6050d0f14ec343c5410a3519e65608679870219e60338679959a19e6082867980ba19e602f867989ca19e62718679897619e656b8679958219e629e867980a219e604a8679836219e60d5867987c219e614d867980e219e60378679872619e62a08679872e19e6203867981f619e651081e489a310741fd42c3941a09664bb83fc844f05f4113c575044f05fc113c56f044f16ac113c6050585078626881e18b52078601f82ce80cb2b04032c5c300cb1c7c032c98300cb1b54032c11f00cb0184032411f8196047e10e816c80cb260c032c06900cb019c032c54500cb16a4032cacd00cb2054032c17d00cb1234032c28f00532ddc4fd40198032159200ec11f15810066569801980ca00665af80199582006627c801984b2006633480198cce0066560801987020066032801996be00663d1801989f200662f58019959a006627b801995ae0066272801989c6) (ReplayFast.packedGroup 6 0x115415bc30f056f27e415bc977056f1a5415bc5ab056f1a6415bc633056f154c0bdc17b0ca5063e0c784f6839701740b641a59306069615581a583e2069626c81a5889a069609d81a5806e15220c7c015031f2b4c0c7c669031f2b040c7c381031f08dc0c7cabd031f12ec0c7c4fd031f13e40c7c569031f2b5c0c7c6af031f164c0c7c3c7031f0ecc0c7c457031f024c0c7c1a5031f0cd40c7c71f031f1c8c0c7c16b031f10940c7c5a7031f01a40c7cacd031f04140c7c2b7031f2b0c0c7c1f1031f153c0c7c18f039719c40e5c67903950ade38b82b795ae0ade55e82b795a60ade33182b78cbe0ade31082b789420ade31e82b793b20ade4e682b793a60ade34c82b78a8a0ade2d582b7902a0ad20e7c669039f2b040e7c381039f08dc0e7cabd039f1c8c0e7c5a7039f2b340e7c105039f1c7c0e7c4bb039f0aac0e7c9ef039f12840e7cac3039f07c40e7c1cb0ce1069627c81a58cd2069656081a5870206960d281cf8bd62b320d2c7f1034b12ec0d2cac1034b0e040d2c015034b13f40d2c4f9034b19a40d2c237034b2af40d2cad7034b1abc0d2c457034b024c0d2c593034b0c3c0d2c663034b197c0d2c1a5039f27e40e7c9fb039f09540e7c9d9039f089c0e7c699039f18f40e7c327039f156456141a58fe2069625d81a5958206961c081a5802a069656981a589fa069627c81a58cd2069611b81a5957a069656b81a58d5e069622b81a5812606962c981a5861e069633181a58cbe06964bb81a58d2a06960e781a58c7a069652181a58d32069620381a5831606960d28226839f12ec0e7cad3039f164c0e7c30f039f00540e7c669039f2b040e7c381039f08dc0e7cad7039f1abc0e7c7f1039f25dc0e7c695039f13f40e7c4f9039f115c0e7c2fd039f156456141cb802a072e2a781cb8622072e18481cb9582072e33481cb839e072e0e582b7856e0ce605d833980ba0ce606f84d8856f005415bc54f056f073c15bc1d1056f114415bc16d056f0d1c15bc0ed056f0adc19cc3fb09e90bf656982fd92ee0bf604982fd95ae0bf655e82fd95820bf633182fd8cbe0bf629582fd94420bf625082fd8c0a0bf61d482fd8bc60bf62ba82fd8d320bf62d082fd8c660bf601f82fd90260bf619c82fd85fa1a963dd86a58f6a1a9639c86a58aa61a960f886a58a9e1a960e9844c88af19a422bc4570199164e00a859395a6164e33485938cce164e56085938702164e11b8593957a164e56b85938d5e164e2b485938d4a164e2c986c9812a1b2619a86c98e461b262d386c9959a1b2622a81048d5f19cc357c5050d5f153c5614593802a164e33485928d4b2b04352c6690d4b0e04352c4f90d4b17ac352c0150d4b2b04352c6670d4b19a4352cad30d4b0e04352c2370d4b2af4352c7e90d4b164c352c0950d4b2b34352c45502091a6655e869985be1a665ac85a88b2b0f842cac2d10b2b01e42ca469595ae1a5612a83148d0f074c33fca210aa5115656084558702115625d845589ca115629d84558ab211562a0845588aa2b0a2c9c4f90b2713f42c9cac10b270e042c9c457019915be244864c8ab307c4278455580d219fa2a8c80909951146560845187021146334845189d211460658451811a114604a845089a30334268c2190371133e4b984cf92fa0ad201acac1006b023401ac0cd006b00d40dc44cb8126132e04785448917063c0df447b94422b0a1cbc6090ab1005600a84f8852b27bc14a4015802a159212acad704ab26a412ac9b504ab0ad412ac48d04ab27ec12ac25503150d8e4d482b4866f3b7c19bc02b1dc10c5e79c831789163cda17fcabd05ff1714088c0690223019c088c06102210ae6566801980322af20bfc4ad02ff095420641118a8a04464048acc812302442d4406595a6019646a8496803b2b0c00ec397003b13642aa40198b8a11ea00acac1002b005400ccabd0033018400cc08f09d1005600c80158ad2005600e80158e36005656b80158f5a00562208015958600560c68015958200561c08015866a005612580158cfa005618b801589ee005627180158cd200560328015843a005600a81118176094a015c91b0995005633480158cce00565608015870200562b4801595a6005638d80158f5a005618b8015888200565618015866a00561258015831a005603280158cc6005632f801589d2005600a802b805604465658111822205fe003817f941a0d8a015cac1005713a4015cad30057199c015c56900571c6c015c7ad00571104015cac30057181c015c18d00570e04015c3350057092c015c317005719a4015c529005705fc015c9bf00570b0c015c5e900570c54015c11100571234015c30f00570484015c68500570f84015c03f005700f4015c5450057205c015c2d9005701b429a40158c0e00562b4801595a6005622080159586005619a801584960056560801587020056015801595960056082801591aa00562e28015930200562c980158ca200563838015955600562678015861e005643c801585e600562d58015802a16a2015c2c500572b04015c0a7005702bc015cac300570634015c529005719e4015c17f005708dc015417f8a5205fe561817f959a05fe185817f87c205fe179817f80b605fe13e817f89fe05fe27a855480572b0c015c18d005726fc015c5e900571c24015c17f00570784015c2b90057))))) (q (q (q (ReplayFast.packedGroup 6 0xbd417bcb2b05ed1de62218779937a2b5207cc0f915b51dde2d787778ad22b5211fc23f0eef1f2c13b477580ce05d23b9c6c10c991dc624183328e7b106c39e416f886e05be0a6816e8edf051c0b946af83361aba3b5c30915b11da60a6822a8ecf089c3b3c7d70b55106621e84188ecb38743b2cb2f1c350a4e70482938526382a0c9cd530327064c6aa47638912134a3a9c16d0ea710bc3a9c1470541106620c875388c215223a7ce510e9f2cd4727458b92f6162a3a3c2cb0e4d1d0656b8741856a1d062468741945e062a2bdc4710af715ec19d473f9c121cfe4088e0a8c830ad4320c48d0c8325bc500432192f20c86407864085a70b44169cb2b05a50a5e5668297957a0a5e40b829685cb2b54172c7a906410b7672882dd9c9e0b7617282dd85ba2b6239ec41505411ce624281e68e6b25c439ac97b05690ab670e82ad855a386a397c3750e5f13fc06547278e560ad2392c0690e4b1bd424a4723831a0cca2bec4710afb15f419d471d89fe1c56257871595ea0332389c42109a51a6e345869b8d361c4e15a8713891a1c4e4b889fe8e2312344ff470f80ba1c3e05784ae8e1b1bd4386c8f90e1b031c566437586ea1c361c2829a8e17084c257470780d21272171ce5105c70b8c72747019442193237fc5850ba91bee56a86fb8c921bee5b684088def357c6bb46f591fe1bd656086f586fe2b32378c18105691bb6164829c8dd725b450046e992da1ba651384b68dcf2b54373c7ab0dcf297c1ee46e59dbe1b964898ee08af31cfc2bc46e3935e1b8e4e382b48da308fc56b46c18d821b42370c3930dc30e2c14d46df860e0f822b9c57305391b765108ad685c33944170c2e11c9d15e62bc82c08db701bc0f346d994b60ad236bccd30daf112466846d39dbe1b4e77086d387221b4e1cc829a8da31ae415a46c9953a10220cac1950d5f051c11546ad8ca61ab60a0864c854b0a9416846a585da157a310cacd0c4339a4310c6210d2b382434ac2811c151a166818685829e3402341ca650d0726b41ee427b95ae09ee52d827b939a09ea096c12d0d05064635681908d07049c2a942119586084651482118422194a336c71f0cdb07ec33846219c2618862f886219c56188674a86219c86188633686219cb618862fb86218bde188677b86219d2617ea2f5cac10bd713fc0664405880a2b022c9c5050b27092c1994575812618ea2a4c27d07f5134637484d18dca0ad2205c40b15950c8e01e832288ab260c22a402d958600b60f8802d89ca00b60c6802d89e200b60e0802d88d200b6235802d89ea00b60f5802d866600b601684d180ea0a6a09ac03f026b170c09a426984d20eb2201c6070807100c5604467976a119e01f8bb688af394422bce4f08af073c22bc83715b511561558455930211561fc8455808a2b2a228c7d115ad03d655e80f58b7a03d603b80f581ea1a62226ccd3089b043466843f982660fe658781388767051c1d9c19b04590abe55e82af80d20abe03382af8a8a0abe40b8acc8507119c141c28307f50a9615282ae86732b2c19cc2d106730b3c19cc2a90d05072e0a581ca856f181c15bc5c50c750ac648783f8814718dc04cc0a30133026414d420f861e27e2059cc5d016702cc62d41cf9ca2073e4218e4e824b3874092c2b11c35005600a856482472b5c091cad302472884091c4a1024727bc25b411f836e047e58c81b8802b083c00ac015023f13dc08fc569023f2b5c08fc11f02471c6c091c44102471564561411f95a6047e334811f8cce047e560811f8702047e00a811f846e047e55e811f8246047e27c811f95ae047e107811f823e04960338125959a049608281258ad2049627b81258d5e049619a812589760496272812589a204962ac81258a7a049609281cf9586073e1d981cf9442073e25081cf839e0ade10c82b7896e0ade128848c841f048c107cad3041f0054107c669041f083c15bcad7056f2b0415bc381056f12ec15bc4f7056f134415bc559056f023c15bcac3056f2af415bc4a104ab1a3c12ac6a10919083e334820f9582083e1c0820f89f2083e10782558bd62b32107cad3041f13dc107c015041f048c107c7e9041f1fc4107c4bb041f083c12ac30f04ab156412acad704ab2b0c12aca2104ab128412ac21904ab123412ac255056f09344fc421982ee08660b3864c841f2b4c107c7e9041f19a4107c667041f2b04107c381041f0054107c237041f2af4107c105041f13dc0924029805227fa0bcc17907d1063e2498332824b2b04092c381024b1344092c09508a9048e27b8123802a048e0c781238e36048e091812595ae04963578125866a15a2091c01502472b4c091c6690247199c091cac102470e04091c18f02471c6c091c4bb02471fa4091c7b102471e94091c705024713e4091c4e502471564091cad70247115c091cac30247024c091c09502472884091c53b0247101c091c39902470adc091cacd0247019c091c0cb02470874091c20f02470864091c175024706fc091c123024b049419cc339078f0c3c1e3c30b078f27e41e3c98115950ce6569833995820ce61c0833987c20ce6342833986b20bf64c08326856f2b5c15bc4bb056f005415bc669056f199c15bcac1056f0e0415bc237056f2af415bc559056f2b0c15bc4a1056f276415bc9db056f288415bc663056f197c15bc105056f) (ReplayFast.packedGroup 6 0x5e637b817982f208ee0d4823b8fde08ee3e5823b8f6e08ee561823b812a04c20d4cad703532b540d4c335035315ac0d4c9bb03530ed40d4c1a9047725dc11dc48d04770ad411dc6e30477296c3d941a995aa06a638881a993fe06a650281a987ba06a654e84b682f32b040bccacb02f309fc0bccad502f31ec40bcc66902f3199c0bcc37f02f30c2c0bcc3e102f32b5c0bcc6f702f30c8c0bcc65f02f3198c0bcc7b502f31ea40bcc1790353024c0d4c0950353170c0d4c7b703531fbc0d4c9bb03530a3c0d4c983035327640d4c6d50353089c0d4c6ab035316a40d4c5e10c0905e656a81798f6205e63348179958205e63338179959605e61bf8179861605e61f0817995ae05e637b81798f5205e604a81798f6e05e613581798fde05e63bf817982f206a60cc81a9835208ee2ac823b848208ee11d823d958608f6510823d8d8214020bcc66702f319a40bccac102f32b2c0bccad502f31ec40bcc37f02f30c2c0bcc3e102f32b5c0bcc6f702f308f40bcc7a902f302540bcc7b702f326ec0bcc7ef02f3098c0bcc56b02f3024c0bcc2c502f31ed40bcc24102f308ec0bcc27f02f30c8c0bcc65f02f3198c0bcc1bf02f311940bcc6e702f30f740bcc4bb02f308a40bcc22b02f313fc0bcc5b502f31b6c0bcca2102f31b040bcc14d02f310340bcc57902f319e40bcc63d02f323240bc47b795821ede19a87b788821ede3cb87b78f861ede28287ba8f532b043d4c37f0f511ed656087b586fe1ed603187b5811e125213fc27f15790c8e560832395960c8e3da832386461ede34787b7957a09fe031827e8f6b1a843dac0670f6b2af413fc03d04ff09fc3dac08f002d0c8e56a83238cce0c8e334832395820c8e565832386fe0c8e185832387c20c8e56b83238f6e0c8e3d883238f720c8e15583238f7e0c8e3f783238f6a0c8e1918abc8f7f2b543dfc7b10f7f0cd43dfc4410f7f1e5c3dfc7c30f7f14143dfcac10f7f1bdc3dfc1c10f7f02543ddc6db0f7714ec3ddc4ff0f7701e411446db80e21b6a371cad50dc71b8c3ddc2b50f77296c1ee47b98e222b523dbc69d0f6f1a7c3dbc68d0f6f2af43dbc3230f6f0aac38847b595aa1ed64dd87b5876a1ed635087b58d1e1ed612a87b5856a1ed638887b594b61ed61ee87b3947a062a2a0c06d05b105e65608179812a05e6046817995aa05e64dd817986fe05e65658179861605e61f0817995ae05e655e817982f21506034854196ae1506065854180f6150614d8541859215062a087b380da1ece14e87b385b21ece52e87b385021ece1ee87b38a361ece16f87b3940a1ece24687b393b2089a0bccac102f302540bcc08d02f32b540bcc9bb02f30dfc0bccacb02f30c2c0bcc3e102f32b5c0bcc06702f3032c0bcc07b02f30a6c0bcc2c902f315040bcc06d02f30a740bcc2d902f329740bcc28102f30f740bcc51b02f305e43d9ca0509191ea656087a980ce1252191c32315951e7e2328366806700cc14d479d99e61e7622684768f3709443cdc16705691bde0fd86f783e21bde2208ac28bef233c55f40998132079a16dc2db05350dbe1b7879a85230fec148c2911579064e2ec819386fa064e6d581938b72064e0c986f688573a54215c42b0bef17ec2fb4293807e04ca0edc29303b7076c55e436b88560dae1b585f79dee17da289ccd30a271b0466841278c76049e09385128c972b0c325c64f0c972da4325473981321ce239fc08d0e7f02541d1462f887e18ba2a5c6170a9519ae33584ae8d730dfc24a466b86f613fa313c4650c4f117c324454b8c4e152e2a580988c432b4c310c98b0c432354256437988d60de225cc0611581119e1558467897212b2024c173009301240b542b7856e2afa1cdc6b907371cfc33543718d720dc639f862086d71cfc1cd42d7997e0b5e23382d6868332fc1a0c46706810c6e65f831b88ce0daa008c0110635006e233801a86bb119c1ae435f88ce0d7a18eccbf06390be623382f885770aec1b845fd88ce17f2166ccbf059b119c166442b8e7e10aa22ec6b908b911de65f84768bef1ae42fb45f58e7e17d22fdc73f0bf50e5639f839488eb119c23accbf08e908e62338239997e08e23cdccbf198d164665f8cc88047008c672438386fe0e0e2c8822280930374024c0490541088e1c1822387021922097c12f0447088c14e479983321e660c687998a0a1e66561879994421e6628e855288cb196c232c46515a5129e24484a7894e19423cbcad70f2f1f2c3cbc3ed15851c464dd87108887110c4ff479595a61e5645f879594520ea21c3c063070f0e1c24a479390761e4e4198ada8f1f2b5c3c7ca210ca9160672885819082393a1cfc5ed073f0e7c2c0c74f0b010d9e04983678ebe06da008c02300230d9c008cce9002300443c7ccd10f1f2c4466942bb88ce0aee63b82ba8e9f399c3a7c74f1cd11cfe75d873f86b23af235ccf2f0d731de47964023997e008a008cce300211a5666986958d7233420edc69503b71cfc56541d583b607560ea85448f03173431d4179812605e60bc84ca8eff04ec3bfcaf1027916c651085b08eef06143bb477d986a1df604c8c3685173824145c28b1c15025e04b877d813e0a6a00fc495003f007c0664549883a15223bdc08f036d173e2e685cf9596173e2e185cf957a173e04785cf8b9e1dee2e182f7957a0bde13f801685eb)) (q (ReplayFast.packedGroup 6 0x95656a82558626095632d8255940e095650282559412095613f8255865a095612a825b94ba096e12d84cd8f96133212dc8d504b7156412dcac304b7288412dc21904b7133c12dc2b504b70c9c12dc1ff04b706fc12dc19904b7140412dc25b04e50956560825595aa095650482558cb609563d88255935e095652d82558ab60956290825591e6095610b8255959a09560d48255957a09562ac8255958609563e5825584aa14c2196cac1065b2354196c799065b1564196cac3065b06e4196c7cb065b2884196c51d065b03fc196c08f065b0cb4255427f958209fe56a827f862609fe504827f940e09fe32d827f812209fe46a827f8f6209fe13f8551935e154652d85518a4215462a885a58f3216960dc85a58126169604785a5957a16962e285a58956169628e85a58ab22b0a2a8c7b10aa328242a8c65b0aa315442d2c7ed0b4b14142d2c6f7037d154610b85519412154652d85518cb615462ac8551958615464e6853084ff2b5413fc7b104ff169413fca5d04ff09fc2a8cacd0aa327242a8c8f30a4109fe56a827f8b4a09fe048827f862609fe334827f8cbe09fe331827f84fe154656a85519582154646a85518cb6154650285519412154652e855186fe15460d48551957a15462f0855180d2154624a85518b7a15462a8867f8a9e2b0a2a8c52b0aa116f628285bd833216f60c685bd958616f651085bd8a5616f628085bd8b7a19fe15a867f8d6a19fe56d867f922a19fe3028aba8b7b1aec2dec25b0b7b2b6c2dec9150a6109fe334827f958209fe1bf827f835209fe502827f84fe16f628285bd833216f60c685bd847a16f656185bd82f216f651085bd8a0216f60be85bd856a16f612d823484ff1c6c13fc7b104ff1bdc13f45a58122169656085a595aa169618985a59412169650385a58cb6169646a85a58f3216960dc85a58126169604785a5957a16962e285a58956169628e85a58a9e2b0a2a8c71b0aa326ec2a8c605097d0fae04783eb957a0fae2f4855086271c6c189417b958605ee510817b82f608f21a7c70115850c4e189834f81220d3e56a834f8f620d3e1ee834f91aa0d3e4c0834f94b20d3e54e84be862726ec56a409195aa0246334809181220c4e46d831395960c4e1ab831386920c4e1a7831395ae0c4e1f583138b4a0c4e3d8831395ae0c4e32d831394120c4e50383138cd20c4e5608313862616f629d85bd800a16f63cc85bd8e3616f637b81be8b4b2b042d2cad50b4b1ec42d2c2230b4b0f742d2c40d0b4b1b9c2d2c4bb0b4b28842d2cac30b4b13fc2d2c5350b4b06342d2c15f044913362ac8ac287d726ec56a4367874a0d9e21583679d260c8e2f7832387420c8e3a78e568627088c189c11d0627196c189ca0906270234189c1970371090618985a482f318b40bcc6330b51024656b809195aa02460bc8091959a02464e480919596024656080918cd2024632f80918cc602463d880918482024618980918b4a024638d809192ee024637b80918a460246266809181220c8e55e8323811e0c8e22c8323844608da048c9d90123276c048cad501231ec4048c71b01231bdc048cac1012325b4048c97701232724048c5e901230954048c5ab01231c24048c3eb01232b6c048c5bd01230244191c22306471924191c3dd064708dc191c221064723f4191c5a906471e64191c0930647181c0e0409188ca02465048091949202461b380918ef60242120c24106472b54191cad7064705e4191cacd06472724191c6690647199c191cac106471ec4191c3e10647156c191c22306472974191ca0706471e64191c71b06471bdc13f424182f2090656682418cd2090612083238e360c8a2daca1f0b6b22fc206432395aa0c8e3d8832393920c8e560832384460c8e56b83238dce0c8e28c832387ba0c8e324832384420c8e47e83238f320c8e52d832389760c8e19185b5811e16d655e85b58b6a19fe3cb867f866a098a2dac7b10b6b08ac2dac52d0b6b1a3c2dac6a10b6b0ed415a452d962e1c22191cac106472b54191c6e706471ec4191c3dd064712ec191c22306471254191c3230a5b14b42dac15f045514b63cb852d87de0cd2191cad506471ec4191c6f70381090656b824195aa090623282419412090638d824184820c8e3e583238a0a0c8e2a78ac284832b54120c7b104832b5c120ca0704830cd4120c24106472974191c799064707ec13fca0904ff11940df424195aa09063d88241866a090656b824194120906503824188ca09064e482418a4209064798241848209fe203827f944209fe561827f83de13c2120cac10483000c120c09504831e640dc41798e3605e2001c399000508f633f8ac280070e44001c02b0007000c14d423b94ba0a720d4c52d158105e656a81798f6205e656081798cd205e63338179959605e61bf8179861605e61f0817995ae05e619181798dee05e613f817982f206a630381a9941206a63b081a9833206a60d4823b8e5608ee561823b87da08ee36d823b80ce14d20d4c17903530c8c0d4cad503531ec40d4ca0903532b040d4cacb035309fc0d4c60703531d840d4c199035319a40d4c66703530dfc0d4c30b03530f840d4cad703531bdc0d4c1a904771e5c11dc7cb04771b6c11dc0670a6905e65608179959605e656a81798f6205e633481798cce05e61bf8179861605e61f0817995ae) (ReplayFast.packedGroup 6 0xb062b282c195aa0b0656082c1959a0b0607382c18eee0b0619a82c180ce0b0656282c184b60b062d782c1967a0b0656b82c18f960b0656182c184820b0624282c18b260b0608c84d284b72b0412dc0e704b706c412dc37f0929090656082418a6a09061ba8241870a0906046836080b3119402cc75900b31d3402cc75d00b31d7c02cc09900b310cc02cca1700b3285402c41dd897608a202cc0e700b32b4c02cc67100b3159402cc56b00b32cf402ccac500b32b5c02cc24100b301640eec2ff03bb2afc0ecc6a103b3096c0ecc71f03b32b4c0ecc1ff03b31fb40ecc18903b3039c0eccac103b3023c0eccabd03b31aac0eccad303b306240ecc71f03b304d40ecc0c503b302ec0ecc05f03b301740ecc11103b32b2c0ecc65b03b3107c0ecc2c103b304240ecc10303b3134c0ecc48503b307740ecc1d90e030a6c380c6f50e030e3c380c38b15b11bd61f086f581be1daa355cac10d572b4c355c1ff0d5705ac355c1730d571dbc355c0dd0d571cf4355c4d30d5704ec355c4890d570524355c48507ef047429a414995ae05260a48ac285ff039c17fc67105ff2b4c17fc56505ff15ac17fcb3d05ff2b5c17fc24105ff2b1417fc05905ff07fc17fc7ed05ff062417fc41305ff2afc17fcac105ff1aac17fc2c105ff018417fc2ff15950b0656182c195ae0b0656982c18cb60b0620f82c189a60b0624481498aa605261fb81498a3a05262468234826b171409ac5c7026b2b2c03cc41f02650166562805995a6016619a80598f9601662828059958601660f980598386016656980598f960166561805983e6016628280598f2e01664dc805981ce016602c8079890a01e636d807989a601e61558079824201e64fc8079954601e65608079861e01e629c83e080b31a8402cc25b00b31f2c02ccac300b31f0c02cc7cf00b3141402cc79700b3052402cc9b900b3039c02cc29b00b3016403cc52100f31bd403ccac100f308dc03cc53500f302c403ccabd00f32afc03cc22d00f308a403cc66300f3053c03cc15700f301e409ac3e1026b0c3c09ac9f9026b27f409ac315026b0aac09ac9d9026b16ac09ac2c1026b1a6409ac10d0269016625d805995460166114805993fa016602c870180f61c0618783e08d430234560425b812a2b02120c9b904832b14120cad304831c6c120c33504831e5c120c7c304831f2c120c50504832b0c120c1f30483070c120c24104b712ec12dc22904b708ac12dc52d04b7146412dc0bd158109065698241958609060f982418a42090637a82419582090628c8241812a09062968241957e0906116824184b6090627f82419596090624282418db60906269824187c2090615582408ce32b4c338c6710d411b8e1ec822a8d6b084c0b946ab83861aae38581728d4315ac56246718cce2afa219c09908672b4c219cad50ac9039e0738abe813319c404ccac50133282404ccad50133283c04cc74d01332b5c04cc56501330264219c7ed08672afc219c4330d4307c4350cac30d4308f4350c40f0d430c9c350ca210d4110ce504843395aa10ce3388433958a10ce04c84338e3610ce0c484338fda10ce5a0843395ae10ce3a6843381ce10ce00a8433958210ce11b843388661aae2d386ab957a1aae21d86ab886a1aae56686ab820a1aae32d86ab89ea1aae22486ab95861aae510850081331ad404cc0990d57023c560409981321aae56586ab8d562afa35dc3110ed51aae35a86ab83621aae50486ab95aa1aae35586bb8ce21aee56286bb8eb21aee32286bb866a1aee3cb86bb95ae1aee28286bb88821aee56186bb96821aee07386bb802a1aee21986bb84521aee56086bb8a521aee05786bb814e1aee04a86bb8f6e1aee1f086bb841e1aee18886bb8612069204ccabd01331ad404cc1b10133282404ccad5013319c404ccac501331d6404cc64501330cd404cc79701332b5c04cc5050133110404ccac301331d7c04cc98101332afc04cc0150133235404cc5c5013308a404ccac10133129c04cc4ab013302c404cc09501311ad633886b5958a1ad63ac86b595ae1ad619a86b58a0a1ad622086b595861ad623282528d5719c4355cac50d57199c55f427584ea101a1a7c113069f042c1a746a18a3a1a3e4f782348ce32824334462f8c5e27e2334cad50ad1188e55f8623917e188e31186368047008c67d4591804633e215dc2bb0b210e2637a838987122b52073c66901cf039c56241e183c22af2128c72f158100b6271802c803b0e4c00e417784a205da2c9c7cb0b2503d607a8abe8cb71c7c33845b58b6a2b4a23ec47d15890e1e1c38ac0855f0184157420f8ef2083a1e0c9bb0781119e32d84668cff1c5456042c38d460b0a2bec57d1579067e0cf822a8bc3260c31f4363936a0d8a13fce3f04ff390413fc27f1c6d16f656a85bd937214822d8cac50b631c7c1d6405783b6015e02b8acc81531274054c0a902d5140e23285038a0616c625d83dc8b4b2b142d2c7bd0cb10e561ca8ef88aa3199c31d44cf958a133e3e58658899b16c4569446f9aa611be0cc8d5487d711bc1f5c28d07f50d8638e8ac0865b0f8c196c2210c9102460488ad68627196c189ca09037d096e047825a84ff38d413fc76506c105de15a81778f3605de0bb864e84b72af412dc5c507d50956749842a83532b040d4c37f0351024604882558cd2))) (q (q (ReplayFast.packedGroup 6 0x288456b44878ad2121e08b84878cb2121e3e58ad6808b119c022403380f600ce038803284d3039c134c18904d10d3e27a877e808b01140994117822e13da0c7c40d031f122435041178f46045e3a2811788be045e56981178366045e0d68117836a045e23481178e9a045e15581179306045e08b818f844a063e1ec818f8452063e125818f844a063e560818f8702063e064818f82ae063e09d818f869e2b5a08bc45f022f2b4c08bc74d022f260408bcacb022f260c08bc2ab022f1e8c08bcac1022f1d1408bc1b3022f06b408bc46b022f06d408bc469022f11b408bc0af022f029c08bc4ff022f0e0408bc117031f017c0c7c0b9031f2afc0c7c18f090f14a4243c72f090f1034243cad7090f121c352c6a50ed318d43b4c553034b1c540d244878496121e3e584878456121e5618487829a121e0ab84868d4b2b5c352c7ad0d4b1d14352c5690d4b195c352c1890d4b196c352c34d0d4b0d3c2fbc43507b5063e22f818f95a6063e3a6818f9306063e0d9818f957e063e155818f8eae063e333818f8bee063e0c786a58d4a1c060c48701830a195a0c7c133031f2afc0c7c5d10aa1045e0da81178f46045e24a811781ce045e23581179582045e27f811788be045e56981178e9a045e4c081179596045e4c181178556045e3d681178eae045e3a281178366045e0d6811788d2045e294811781ca045e380811787b2045e0a681178416045e08b818f8cae063e0c4818f8cb6063e099818f869a063e52184ea822f045c0c7c16b0a15045e56581178552045e1e8811795ae045e16881178f96045e08b818f831e2b0a380c22b0e0305cc380c24b0e011d363d1874d8f5a1d3622f874d95a61d360d9874d835a1d36235874d836a1d36236874d895a1d3625b874d957e1d36032874d919e1d361ac874d95961d36397874d8e9a2b5a3b2c15d04491d3622f874d95a61d36236874d896e1d36510874d95861d36560874d88be1d36236874d81ca1d361c0874d80ca1d36565874d896e1d36244874d88d21d363a6876581921d96285876582da1d961ec876584161d9608583328e9b039c3a6c4690e9b02e43a6c2290e9b08943a6c24b0e9b0f643a6c14d0e9b055c3a6c6570e9b105c3a6c71f090d1cbe560872f87021cbe244872f8bd61cbe24a872f819a1cbe00f872f80be1cbe053872f95ae1cbe510871d8e121c56184870b87260f82384cac30e131364384c3330e130794384c2450e13027c56c47018312195a355cad30d57288420646a58d4a092e12586ab95861aae3ec8ad68d4b11b4352c45f0d4b1034352c4890d4b1e8c352cac10d4b1d5c352c1b30d4b06b4352c46b0d4b08a4352c0b10d4b1a84352c76d0c6d1a8656186a18146079a03cc03d00f119c646a84ea8cdf0e04560436186c2112212fc25f0cdf0624337c79706690986073826184c219622a8cabf0aa3233c2a845d18b8e17462e8866f957a19be01e8aca8043008456c462f8b8e18be303807689271fa4249c7ed09271e5c249c4930c5f2b54317c4e30c5f1fa4317c7ed0c5f1e5c317449383e2124e56a84938fd2124e3f6849389ea124e55f8493802a124e56084938c8a124e56b84938d5e124e28284938b26124e15084938452124e24984fe8c9b2604219462f95aa18be322862f95ae18be28287688b9f06242e7c65b0b9f13d42e7c10b0b9f10d41ed42f595ae0bd62fc82f58cde1a92077cacd01df0374077c0ef05e910ce3bc862e87130e2456043a380de0e8a1c2cabf070b147431b436180121b021a6c4f5069b112432642ff8ee62b0a160c189058306141d6425b875a096e0c4820587b205ca076c22d01db03b4114408184560206040822c83fb38dc0fec7651c6907664c38aca813312ec290405988ca01663ac80598eba01663af805981320166569805980b207662b281d995aa076650a81d9942e076656081d9959a076607381d98e9a076616081d98ef207660fe81d98ad6076659e81d986fe076656281d980ce076612d81d9892a07660d581d9957e076617f81d98e3607620fec1fd040b2b14102c667157d07f604c81fd95a607f607381fd83fa081655f82058cce0816102834d830a09da12ec48504bb0d3426942059582081623282058eb208163af82058132081602c8205959a081656982058aca081656a8205942e081656b8205858208163bc820580ce08161b0820584ba081655f820596ba08165608205840a0e161c284338b9e12aa102c1fd040b039c10242c181320b0656982c180b20b0656082c1959a0b06160843386ea10ce2b58ac4840b0814219cabd08672afc219cb5d08670e14219c135095508165608205811e081633f8205840a070a1c2c51d070b08c4561437583120dd638d837580ce05aa160c46505831d64160c09905830164160cac105832b34160c2c106eb019c1bac25b06eb2b341bacac106eb019c1bac0e706eb0dd41c2c37f0929095e0be8257891a095e15a825784ae27fa1bacacd06eb2b041bac37f06eb2b041bacabf06eb06ac1bacacd06eb019c1bacad306eb0bfc1bac56b15890d8656a836191e20d8652e852085ff039c17fcad305ff199c17fc56b05ff2cf417fc33505ff2b5c17fc79705ff1f2c17fcac305ff090417fc48505ff1b6c17fc4d305ff0f8417fc2ab05ff0c3c4fc42c188ca0b063ac82c181320b0656982c180b2) (ReplayFast.packedGroup 6 0x9023b5cc350ed72c1461b47699c7e0d9e22f83668b072b142c1c1fb0b07061413b439f8b060e7a3a6c2bb0e9b14cc3a6c46f0e9b015c3a6c45f0e9b337c3a6ccf50e9b343c3a6c5610e9b357c3a6cd770e9b16e43a6c35d0e9b11cc3a6c36f0e9b336c3a6ccf10e9b342c3a6c55d0e9b35743a6cd730e9b16143a6c3770e9b177c3a6ce150e9b36ac3a6c0b30e9b17543a6c01b0e9b17743a6c2fb0e9b384c3a6c4770e9b38ac3a6c4dd0e9b390c3a6c33f0e9b39843a6c3550e9b0c7c3a6c57f0e9b0bc43a6ce3f06cf39741b34745815608a2397c0950e5f3134397c01b0b2303ac2c8c77d1585095615d825580220956011825588de095602b825588be095668982558ac609566b182559af609562ff82558bb609562e9825599d20956670825599ea095668782558ac209566af82559aee09562e482558bb209562f282559c2e09563328255863a095667882559a1609562ae82559aba09566b982558b7609562eb82558bbe095670a82559c5e0956723825585a609562ea82558bba095670982559c56095672182559cc2095618f82558b22095671282558e9e095671f825485a711bc16942ef85de2b0a2c8c2bb0b23008c2c8c0110b23117c2c8c0570b2311bc2c8c65d0b23344c2c8c5630b23358c2c8cd7b0b23176c2c8c5d30b2319842c8cce90b2333842c8ccf50b23343c2c8c5610b23357c2c8cd770b2317242c8c5d90b2317942c8ce170b2338b42c8ce470b2317cc2c8c31d0b2333c42c8cd0b0b2315742c8cd5d0b2335cc2c8c5bb0b23175c2c8c5df0b2338542c8ce290b23390c2c8ce610b2317c42c8c42b0b233a4c2c8c5ef0b2339742c8ce3f0b2338942c8ce130b2317742c8c5d505a71614169c54705a7360c169c33f05a71134145c47709b9076e1698aca8023008c008c6850021008e15d80238046076e66f81db83b60a2e2268ac283b70aec0edc02303b7337c0edc59103b70684674405780ae076e56581db83b60a2e1458acc8023344c008417d82fa1cbe0c085008c372b4c30dca050c35135656284d58f4e1352378c6cf0de300fc1fc46ad93fe1ab65518ad68d4b0c2c352c1d9041d1a8638f83ae861b0c1c186c30d15b10aee15d8533993614ce0738c9885670d74159c47305670d94159cc75056702cc00d428b85660a2e1458abc814b0ab4052c2a7014b029414d4209841214ca341c0e50d070e04202467581ca19d61bf84048cdf0dfc24a45f7868a17de3428d0a8ba3297456b45cf887a0f62197c667065f2334197458d942a16363518320892702542c644879582121e033824088db21f4236c9b913f10e860c6854e84ab396c12ace5704ab0e9412ac3a104a9117e746845f861e3a2a188c2ab0623107c31f42f7883e0bda063c0c71581084610883118d5a0a7217bc8851595092656a82498a1209265bc83dc81a71a0c56a402d8ce600b6125802c8113034c044c16b0113022424e41eb9c4a07ae2f781eb9c8a396a0d9c2c1036702a409d401f803e06ce5628568822f19d417b40ef88aa2b0a03acad300eb233c25640459586011627a8332803f117c00fcad3003f11b400fc01f008b12b4022c983008b045c022c04500eb121c03acac300eb062403ac46b00eb11a403ac2c100eb061403ac33500eb124c286404588be0116569804588da011600f804582fe01162338045895a011624380459586011608b8045836601160da804588d2011609980458276011627a80458012011603a80459596011602280ef807a03be55f80ef957a03be2e880ef8c0e03be2d180ef8ec203be56080ef89d203be03480ef8a8a03be2d480ef84921bc203ac45f00eb2b4c03ac01f00eb11b403ac981095900e60a684f4803f121c00fc117003f117c00fc1b3003f06b400fc46b003f06d400fc469003f11b400fcabf003f03bc00fc1eb003f007c01cc06500732b2c01ccac300732b0401cc3af00731c6c2e7401f95a6007e55f801f919e007e032801f9596007e1ac801f9586007e560801f8702007e00f8039819a00e60198039807201d61f08075861201d6188807589b201d6199807580ea17aa0f5c45f03d711b40f5c06503d72b2c0f5c48703d72b0c0f5c11703d706cc0f5c46903d503be22f80ef88da03be03280ef959603be24380ef958603be08b80ef836603be23480ef81de07ae12f81eb87da07ae38f81eb8e3607ae3bf81eb869e07ae08585f681df117c077cad301df11b4077c06501df2b2c077c48701df2b0c077c4f701df045c077c1b301df06b4077c46901df07ac077c1e701df1224077c3e701df12dc077c61f01df0aac077c96d01df13d4077c00901df0ad4077c6a101df04cc077c5d101df00f4077cabd01df181c077c5a301df1244077c76101df08ac077c18101df16a4077c69901df01a4077c66f01dd1a8624386a195861a8623486a1822e1a8623586a183121a8628686a18ad21a861d686a189260cd2243c4870d432b2c350c45f0d4311b4350c065157d121e08b848788be121e0d9848788d2121e2368487890e1a8635086a5957e1a963ca86a595a61a96352872f8e5e1d163558ad68e5f25dc397c8c90e5f18d4397ca430e5f15a4397cad70e5f1f2c397c4410e5f0624397c9ef0e5f1dfc397c2350e5f0d84397c29d0e5f1cb43c146a595a61a9625b86a594422b5a350cad30d43260c350c4b70d43)) (q (ReplayFast.packedGroup 6 0x1da23ddc5df08051ed638c8757958a1d5e04883ac8e9733a43a5cd0b0e9715743a5c7b90e9735cc3a5c5bb0e970b4c3a5c5d70e9717543a5c5df0e9717743a5c4030e971edc3da46838aba1ee232ec01b05f5092656a824994be0922306c5dd0f6d032625780c9960e0322301c6810c07180c306c4770c1b0bec306c0b30035180e23c86038aba180e3dc86039ae6180e2c2860386ee180e2ef86038806180e0f586038f6e180e2ee860386d2180e1aa86038d0a180e26e833e8ba301840b54539958614e652e827e8a670aac4fc446f88da2b2a1f8c3f10da9005e23780178d06005a202c68f0539005e56b801788de005e56a80179372005e07280178eae005e00b8405846210162028533958614ce36885338c1a14ce3018533870614ce29c85338e9614ce2e8827f853a09fe28e827e88df005c237cac508df139c237c75708df181c237cabd08df024c237c26108df0cd4237c71b08df0184237c4af08df082c22f43a995860ea656983a9847a0ea651083a98c620ea222fc18902e509fe518855281bb2b4c06ec98300e9005e3ab8017802e037606e827f870209fe303827f957a09fe049827f8d0609fe030827f880a09fe562827f819209fe0d9827f84d209fe10e817281bb037413fcad304ff005c13fcad504ff12ec13fc9b904ff14e413fc3e304ff1ebc13fcac504ff0394202405780ae09fa1b7c53306dd10ae22f842a8737117c1cd437188be0dc216bc46f05af14cc16bc05705ad0d0623783418a660d0218dc53306350be629982f885f714cc17d400b80ae002a166c46f059b14cc16642f180ae0bc22fac45f0be911d62998474847311bc11cc5330471174e02b85d2867f11bc19f401180221976237865c8bff11bc2ffc0110bfd1ee62378d5c8f6f015c709476988be3a42011c0231a250aee15d8ce08ddb008c68a46b188de357a357c46f1ac5100e02b8e148797015c70b432b88be3a4a152c45f1d290a1615d8cde81bb100c06e425b9e860bd206ec0dd0ac906ce07281b3958a06ce3d681b38e360eba06ec01701bb024c06ecad501bb03740d9c389036712540d9c0c9036703940d9cac503671ebc0d9c3af036709a40d9c71b036708740b940ef9c8603be71280ef9cc21da206ecad501bb12ec06ec9b901bb148406ec7550811005e00b80dd958a037630680dd8c0603762b480dd83662b5200bc0dd002f03bc00bc683002f005c12dc0dd04b703bc12dc09304b71d5c12dc40304b713a412dcad704b7133c12dc1f1158503be56980ef8c0e03be55e80ef8c1a03be30180ef95aa03be4dc80ef8f5e03be50480ef865a03be11180ef80ca03be14e80ef959603be45f80ef8f2a03be19580ef958603be15580ef930603be01e80ef880a03be13483f881bb005c06ec56501bb0374077cb2501df2b5c077c23b01df039c077c40301df024c077c0ef092908ee26786b081df2b54077c9b901df0374077c60d01df180c077c09301df0e24077c52101df2c1c077c37b01df2b5c077c0ef095d03763d780dd8aca2b5200bc0dd002f1a0c00b40b58b6202d626780b584b602d62d98ac2802f037400bc7b7002f08ec00bc403002f2b5c00bc0e7002f0e0400bc093002f032400bc017016b0ebc05ac269016b16c405ac47d016b133c05ac4a9016b2b0c05ac43b016b10d405ac4f5016b096c05ac173016b04ec05ac0b5050b084c199401795ae005e073801789ae005e1c080178126005e06480178156005e058801787a2005e1e580178aca005e3038017957a005e3d680178eaa005e03280179596005e01e801783fa005e1528017802e0a1621a8285850a1abe14d86af8dda1abe32b86af8f961abe56186af8d5e1ee615087b98cf21ee6154840a8ddb0624376c71f0ddb196c376c08902650a9656582a5807a0a9605782a581ce0a9625482a58cae0a963e582a595860a9635782a582d60a960c182a582da0a960a682a587b20a9633c82a484770e0420240dd8c1a037630180dd95aa037606e81b3847606ce2b581b391e606ce56981b38f722b5a077ca5d01df1bb427f40dd8f6e037656a80dd9372037630680dd8c0603763dd80dd8712037647980dd853a037606e80ef81ce101206ec2c901bb1ebc06ec60701bb2af406ec09301bb16c406ec3ad01bb062406ec71b01bb018406ec40501bb032406ec4a901bb0f2c06ec0dd01df2b4c077ca0901df22fc077c79501df03bc25640dd875a03760c480dd82e6037606e81b395ae06ce26781b3958606ce27f81b3828e06ce2d981b38e7a06ce1ec81b383661efe05683308f772b543ddc7af0f771d7c324466b8cd6125223fc7ad08fd1ede30687b78c061ede56287b78f6e1eee2b487bb8ad61eee56a87bb95a61eee56b87bb91e61ee650487b98b6a0a723dbcac50f6f18343dbc603047715a411dc56b04772b5411dcad304772b5c11dc9b90477282411dc409047716d411d47b59c5e1ed62f381ea83fb2af40fec289002d07ae22f81eb9c5e07ae71581eb9c9207ae72f81eb8be207ae18f81eb885607ae1cd81eb9d2607ae0fe81ea8f6713d414c42a595960a961e882a581c60a9607082a587960a923d4c23505391e6e27386568b2f260c2cbc5c30b2f12dc2cbc6d50b2f16a42cbca1d0b2d0a6614c83328f2f11943cbcad30f2f12dc3cbca2115ad1dce76f87739dc21dce1dc87738732) (q (ReplayFast.packedGroup 6 0x2ae68d80ab8d0a02ae01180ab8ac602ae35780ab9af602ae2df80ab8bb202ae67480ab98ee02ae05980ab8bfa02ae23980ab86de02ae15d80ab99ea02ae68780ab8ac202ae35880ab9aee02ae2dc80ab8bae02ae17580ab879602ae00880ab8b9602ae00580ab825a02ae0ff80ab838202ae0cb80ab957e02ae56180ab81d602ae0db80ab896a02ae7b080ab95ae02ae28280ab833202ae23180ab896202ae3cf80ab874e02ae7b880ab8ad602ae36980ab9e8602ae6f180ab85ea02ae2ef80ab880602ae71780ab8bce02ae11980ab819202ae07380ab8c5a02ae3f880ab838a02ae62680ab8aa602ae56680ab9cce02ae00d80ab946202ae17d80ab863a02ae67880ab9a1602ae2ae80ab8f7202ae6b980ab8b0a02ae2ea80ab8bba02ae055827f8cce09fe3db827f872e09fe777875481572af4055c0ab04ff08dc13fc4bf04ff0e2436440c98126032656a80c98382032628280c9846603260cc80c98f3e032638080c98cae03260fe80c9957a032630080c98c12032613f80c98a72032620480c991e6032656680c980ce032621680c8846716bc119c2330787039c38043bf95ae0efe3e383bf825a0efe0ff83bf81260efe0e083bf8a0a0efe3cf83bf836e0efe56a83bf957e0b8e23182e381260b8e2b582e38cb20b8e1c182e381ce0b8e11982e38bd60b8e11b82e387be0b8e31382e385920b8e55e82e384420e5a119c9b904670f04119cacd0467084c33f42059b560816332820599d208163a682058e96081617186d6836706240d9c1b306e907de239836e825b024c096c7c7025b04c409640ff958603fe3e580ff95a603fe51080ff8c7203fe07f81f788ca1aaa096cabf025b2b4c096cac3025b1014096cad5025b04b40fbc1f7040b0814119c639046718c4119c8d504672b2c119cad704672884119c7cb0467133c119c61b0467194c119c66d046709ec36042058f8e08160968205957e081656982059586081656b8205944208163e582058d56081623282058f3e081607f820584ce19620fec71b040907de09681f7957e07de56181f783ee07f631c81fd900607f63e58ad683ef04b40fbcac303ef2b5c0fbc6f703ef1e7c35541c580ce1ed2096cabf025b2b4c096cac3025b1014096cad5025b1f1c096c093025b07f4096c189025b1f9c096c5af025b2b5c096ca21025b04b40e2c61b038b07dc0e2c631038b0714119c8bf046705ec119c23d04670a74119c48d04670664119ca5d046714c4119c1b90467085c119c465081107de0c481f78b5e07de3f381f78f6207de56981f7812607de35581f7864e07de23281f783ee08ce542823394ee08ce4fb823393de08ce0dc82338a6208ce3cc823384660efe29783bf8d6a0322102c061040b117c102c213019107f655f81fd95a607f656181fd880a07f656a81fd83fa08163188205838a081645f820595ae081651082058f9608160bd8205825a081630d8205891a081614e823483fb1f1c0fecabf03fb2b4c0fecac303fb2b5c0feca2103fb1f2c0fec6ab03fb11940fec79f03fb03fc0fec2670cad02ae56580ab957a02ae01e80ab80c202ae11b80ab819202ae0fe80ab878602ae1df80ab86e602ae1bd80ab815e02ae0558205814e08161688205853608161548205854608123ecc50515ad1f5e11b87d7872e2af2202cad7080b15a4202cabf080b1f5c202c199080b1414202c18d080b2b4c202cad7080b2b0c202c4050fb308f43ecca210fb307dc3ecc62d0fb318c43ecc51d0fb319443ecc2350fb327bc32b47d78f8e1f5e55f87d78ad21f5e04987d783721f5e23287d7880a1f5e0f881c08fa71e94322440595ae101656984058b6a101656184058d56101651084058f96101631c8405838a101625b8405825a101620286568f9f139c3e7c2630cad1f360c487cd88ce04ca3e3c017157d12a603084a88eab1a040f5445f80c2117a303c43d0c0f10dc27a4387882a0e1e20d820483cb0e240f2c8f903cb12540f2c0671599066e0cd833283c72b140f1c7cb0cb1045e0f18117963a079205ac5ef0655018e17d8476802f0e1c00bc755002f02d400bc607002f2af400bc01700c72b34031c063022f024c08bc065022d0e1e1c387c78c0e1f1e55e87c7802e1f1e56687c780c61f1e04987c68f93386c12a43878c0e0e1e55e8387802e0e1e566838780c60e1e04983878f6a0e1e3e683878f920e1a3e6c0930f9b005c3e6cacd0f9b181c3e6cabd0f9b018c3e6c0b50f9b2b4c3e6cad50f9b28243e6c065022f045c56547c9958a1f2613487c988fa169a3dac0e70f691f1e07286b88f6b0dfc24a467584762b5a299c7b5158902d605a8533802e14ce33a8acc85ef0bdc29947c5958a1f1633384ce8f8310c45a540b5816a1592227cc35089f152c61b423b889e2b120d9c437036710f433b40b5958a02d656a80b58f5e02d630380b5957a02d600b80b5959a02d603180b5812602d61bf80b5892a02d607380b595ae02d61d880b584d202d60d980b5847602d625480b5887a02d2394c57f00ad01fe03f8e4e804f38bc013ce47004f38ac013ce43004f3984013c5f3004f07ac013c367004f393c013ce3f004f009c394c0a51c490bc656182f18e5208f202bc2f100af391402bc0570f7f39843dfc31f06cd09fe13f8ac2808f001c15040418082011e023822a817302e411445ed8bda) (ReplayFast.packedGroup 6 0x33d4316cd0f0c5b1584316c6b10c5b35dc316c5b90c5b175c316c5df0c5b100c316ce2f0c5b391c316c01b0c5b0bec316c31d0c5b33c4316cd0b0c5b1574316c7b90c5b35cc316c5850c5b1754316c5dd0c5b1edc316ce2b0c5b390c316ce610c5b0b34316c0110c5b172c316c00b0c5b1994316c31f0c5b15f4316c69504fd17ce3e588028b2f2b342cbce670b2f115c3a54533816e08a2043c087069d0d7e626835e83171e140c5c78d0315120e56b84838faa09ca23fc71b15890c7e2f9831f863e11fe3a78e5e85fb2b4c17ec8d505f911ae2b88604887310e45624459891a12fa0f7c7cb03df07bc5614405958a1016333847e86e307c41b8c18d06e315641b8c46506e311ac1b8c18f06e3014c08f42e19b560b8600882e180460b862b182e18d5e0b866bd82e18bb60b862e982e181660b862fe82e188e60b861b782e185760b8666d82e199ee0b8668782e18ac20b8635882e19aee0b862e482e18bb20b862f282e187960b8633282e19cd20b8667882e19a160b862ae82e18f720b866b982e18b760b862eb82e18bbe0b8620182e19c5e0b8672382e18be60b8656682e18b0a0b863a682e18baa0b863be82e18bba0b8617083719cbe0dc21cbcabd072f165c569427788722b12138c0690a6909be24084d283df120c0f7c10b0b2506f613781bd84e2128208fc4e7023f0a6c08fc4e503e903fe47780ff91ea0a72055c0ff015715ac05540c78da209da055c0ab018f047c063cac3018f2b4c063cad7018f2884063cabf018f031c0dec189037b005c0dec0ff037b024c0dec983037b1c7c0dec651037b12dc0dec631037b03940dec465037b07ec0dec277037b06f40f7c6d103df066411e411f81fe047e0f7811f818e047e0c4811f8156047e38f811f81ca047e1188276818f02ac063cad3018f2b5c063c0ff018f024c063c405018f031c08fcac3023f288408fc983023f12dc08fc1fb08b1031e20280c7957e031e05580c795a6031e56b80c7802e031e07f80c78126031e29980c7917e031e08f80c781ca031e3bb80c78ad2031e14780c79306031e25b80c7953a031e20480c78712031e11b80c7818e0e5a299c0930a6703fc299c1ef0a671014299c0ab0a672b4c299c9830a672b4c299c4590959101607f84058ad22b5207fc0ab01ff2b1407fc71f01ff03fc202cc77080b2b5c202c3a7080b02ac202cabf080b2b14202cde3080b005c202cd6b080b024c202c4050a672b0c299cd830a670684299c0eb0a671f2c299c2850a67195c299c0e70a67199c299c6630a67197c299c62d0a673bbc299cc4d0a671594299c35d0a672b54299cf710a673d0c299c4730a6708ec299c3a50a670dbc299cdab0a67346c299ccdb0a6702cc299c2e30a6714cc31cc6850c7333dc31cc01b0c732b3431cce670c733d8431ccd0f0c730bec31cc2f50c73158431cc4770c731ac431cccf30c7335dc31ccd0b0c7316e431cc55d0c73175c31cc7b90c73177c31ccd730c73100c31cc5850c73175431cc5dd0c731edc31cc62b0c733b7c31ccee10c730eac31cc9170c73246c3eb462b9b0618ae6b5862b804618ae2b1862b8d5e18ae6bd862b8b7e18ae2ec862b8bca18ae1e5862b9c5e18ae008862b8b9618ae2e9862b8bce18ae561862b83d618ae728862b9c9e18ae0e7862b906e18ae0c8862b8c9618ae0cc862b83fe0702202cabf080b005c202c0ff080b024c202c1f3080b06340e040ff815603fe56280ff8e3e03fe55f80ff802e03fe56b80ff958a03fe04980ff81fe101632b84058f9610160988ac2823f119408f4397959a0e5e55e839791e60e5a07fcabf01ff005c07fc0ab01ff2b4c07fcac501ff2b5c07fc98301fd08ee562823b8f4e08ea07fc63901ff024c07fc63f01ff101407f4629843e36aa300c58103d514f63b68ac28a6712d4299c4c7036d14c625a8531898e1dea297c53d07c110b656a842d958a10b63d88532880b119408f43df80460f7e2b183df8d5e0f7e6bd83df80220f7e2df83df871a0f7e2e983df850a0f7e2fe83df88e60f7e1b783df99b60f7e67b83df9a1e0f7e2b083df8d620f7e6bb83df8b720f7e2eb83df8bbe0f7e20183df9c5e0f7e2f383df99e20f7e68583df8aba0f7e3dc83df9ae60f7e2c283df8baa0f7e2ee83df8f6e0f7e71583df83d60f7e72483df80ae0f7e2bf83df86aa0f7e19f83df89ba0f7e23b83df85f60f7e00d83df986a0f7e61b83df8c520f7e31584568787296c1e1c9a7081109263d38248877f126c0f343a989760ea627e83dc874b2b141d2c719073f1ec419a436b866217aa191c0af0647052c11642e380ce19ba16bc1910da90b362f882cd874a0b363a78e5a84ff0a9413fc2d704ff0b3413fce4104ff397413fc32304ff0e7c13fc32b04ff1da41b5424b958a092e073824b8762092e5b5865681931eac064ca5f153502ae05580c9958a03262b580c884670dfc1f041978cf21042096c6070ee9032605580c98f8e032656b80c9958a03260fd80c9812603260e080c9833203260c280c98f3e032655f80c9826203261d480c9849603260728276815704b4055c56501572b54055c0ab019304b4064c7b101932b5c064cabf01931f1c064c1ff0193024c064c1b701931e7c064c1c10193141417140ab95aa02ae1df80ab8f4e02ae6d580ab812602ae3e380ab826202ae6c180ab9ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86e055821b82d6086e2e8821b8862086e034821b957a086e25d821b8942086e203821b93d6086e4e9821b939a086e4f8821b8486086e11e821b82f6086e0bb821b891a086e127821b8436190e0a285a084872b34121c61904871874121c51d04871e4c121c2170a3d068e05581a388ca068e0b481a3818e068e1cf81a395aa068e1c081a38b4e068e19281a39dde068e2b281a3957e068e56b81a385fa068e56581a38cda068e6c181a39cce068e56681a39c6e068e56981a39442068e56281a38f96068e1d381a39ee6068e7af81a384b6068e62681a381d6068e1ae81a39bc6068e68d81a399d2068e6b581a38022068e19381a38556068e12181a38c86068e07381a38cbe068e33181a3802a068e11b81a38862068e63b81a3806a068e55e81a38ef2068e21a81a38876068e23981a38dae068e34281a386de068e14281a38046068e66d81a399ea068e2b181a399e2068e68781a38d5e068e68581a38ac2068e6bd81a38aba068e35881a38b7e068e3dc81a39aee068e1c681a38326068e6b981a38b72068e2e981a38bca068e2c281a38796068e1bb81a38cca068e2ef81a38806068e71781a39c8e068e33081a38c3a068e30181a3858e068e0eb81a383be068e36981a38e9a068e33d81a38e2e068e4fb81a393de068e28f81a38c22068e0d1878e8cf72af433dcad30cf72b5c33dc3270cf7288433dc4410cf7041c33dc9ed0315041e4fe81078a3e041e3088107820e1812337c199069919863298661895619861b0867a8c0703ac301c35d0c0711cc301c36f0c07336c301ccf10c071854301c51d0c070cdc301464395ae190e5108643958a190e3e58643957e190e32b86438c6e190e39086438e2e190e4fb864393de190e4f986438c32190e30e8643846a190e3c78643870a190e0eb864383be190e30886438c86068e0d18661820e2b6a192cacd064b2b54192c565064b2afc192cad7064b0bf4192cac5064b1f2c192cad3064b1194192c667064b0f4c192c3cd064b1544192c8cf064b0c94330c87f0cc3195c330c03f0cc318dc330c6610cdf0aac337c2950cdf27cc337c2d10cdf1854337c93d0cdf04e4337c4bb0cdf0364337c2b10cdf10c4337c1df0cdf10ec337c7070c2119b60f8866d8a9e19b60e9877e8cc3075c330c8ef07090e7e232839f8ab22b0a063cad7018f1194063c1fb018f06fc063c39f018f15a4063c56b018f2b54063c199018f07ec063c185018f2afc063cad3018f2884063ca05018f0bf4063cacb018f1dfc063c1d3018f031c330c7cb0cfd031e56980c79442031e0fd80c7830a031e07280c7818e19fa1cfc465073f1564561423f80ce08fe0b5823f887a01220b4c66f02d308fc0b4c169073f2b5c1a2cac5068b1f2c1a2c565068b2b541a2c71b073d05a6337816988ca05a611f816995ae05a67af816995a605a655f8169958a05a66f1816981d605a6626816999d205a66b58169802205a61d381698f9605a634a81699dde05a635a8169870205a617e81698e3605a656581699c6e05a619a81698cae05a633681698de605a63d8816981ce05a600a81699b5605a663b81699a0605a67b98169806a05a62188169816605a61d08169856605a6011816984b605a621a8169887605a60b4834580360d166c1834586de0d1636b834589d20d1629a834585f60d162e5834585760d1623b834599b60d1604a8345855a0d162e9834599ea0d16679834588f20d1626e83458da60d1633083459a1e0d161a1834586a60d161a286c98f721b2635786c98d621b266b986c99af61b266bb86c98b0a1b262df86c98b721b262ea86c98bb21b262eb86c98bba1b262f286c98bbe1b263db86c987961b2620186c99c561b2671286c99c5a1b2672486c99c861b2671f87be8d6b2b1435acad50d6b024435ac7b1099d1a5656286958f961a563e286958cce1a5637c8656847f19bc11fc465047f07ec11fc1bf047f15ac11f457b8af62af211fcad7047f2b4c11fca21047f2afc11fc199047f07ec11fc185047f0bf411fcacb047f1dfc11fc1d3047f15a411fc0e5047f2b5411fca05047f08fc33fc5690cff2b5433fc27b05fd19be232866f8ab22b0a336cac50cdb1e94336c7d30ead08166d5820599d2081605982058bfa0816239820586de081615d820599ea081637682058ac6081635782059af6081600d820585f6081618e820599e2081668882058ac2081635882059aee08162e482058bb208162f28205879608162dc82058bae08162ef82058806081671782059c8e081600882058bb608162e98205959a081673482048c9712ac325cb5d00ed17ce56185f389ea17ce3b882a08a7f2b5429fc7b10a7f02442f942eb8dba12da174c51d05d305ec15a42e1811e14fa005cdab0017008c005c56300171abc005c285001733d4005cd0f00171584005c6b1001735f4005c0b3001717f4005c47300170dbc005ccdb001733c4005cd0b00171574005c7b9001735e4005c5c900171764005cd73001716ec005c5d700170bac005c3cb00171614005c5d500170ba4005c403001738bc005ce47001717fc005c5db0017002c170c66505c31d34170c2e10c970b54227463f897607d231cc2ad04a918c62e183f08c5b008c316c5630c5b1abc316cd7b0c5b16fc316c5d90c5b1794316c3cb0c5b17f4316c4730c5b0dbc316c2bb0c5b) (ReplayFast.packedGroup 6 0x281c0d1c0f303473dc40d1cac503471f2c0d1c0eb034731340d1c3a70347133c0d1c4d5034729dc0d1cdab034731dc0d1c773034712840d1c407034702cc0d1c2b303470f640d1c5d7034712340d1c01b03470dbc0d1c5df034705ec0d1c2fb0347336c0d1c403034718540d1c477034733c40d1ce2f03470ac40d1c479034713740d1c5e703473bbc0d1c55d03470cfc0d1c7b9034735d40d1c54703470d540d1c5d5034715fc0d1c2e703471edc0d1ce2b034739240d1c0570347096c0d1cf5f034707fc0d1c3d5034706fc0d1c1990a01065e0f881978a9e065e0e981978cda065e09d81979596065e26182fc81e701ec079c5af01e7031c079cac501e70e7c079c7cb01e71194079cabf01e705a4079ca7901e72a24079c50f01e7169c079c4cf01e70cd4079c5d101e72b34079c66301e71c5c079cabd01e71594079cad301e72814079ca0701e72884079c4a101e70414079c48d01e7101c079c9f101e719b4079c24302f501ee232807b989a01ee55f807b873e01ee075807b86ba01ee063807b958a01ee6f1807b82d201ee68d807b99d201ee6b5807b802201ee1d3807b95aa01ee7b9807b8aca01ee1c0807b95a601ee7af807b95ae01ee12d807b8f9601ee510807b85fa01ee565807b9c6e01ee079807b831201ee380807b888201ee073807b8cce01ee00a807b98ee01ee01a807b9dde01ee218807b88e601ee21f807b886a01ee21d807b82c601ee0ac807b86de01ee566807b8dae01ee274807b819601ee680807b857601ee66d807b812a01ee011807b99ea01ee678807b8da601ee2b1807b9a1e01ee685807b8d5e01ee2b0807b8aba01ee6bd807b8d6201ee3dc807b9aee01ee6b9807b8b9201ee2dd807b871a01ee1be807b8ba601ee2f2807b879601ee332807b834601ee1ac807b919201ee524807b805201ee107807b93ba01ee1f0807b800601ee03d8197880e065e14d8197855a065e037819780da065e71681979c8e065e0cb83259b060c9620783258f0e1d320cbc1f1032f122c0cbc54f032f074c0cbc1970541068e06381a39bc6068e6b581a382d2068e68d81a381e6068e23281a395aa068e1c081a3957e068e56281a3873e068e56b81a38f96068e38081a3802a068e21881a382b2068e68081a38046068e2b181a38d5e068e6bd81a38022068e67481a3989a068e07581a386ba068e0c481a398ee068e23981a386de068e15d81a399ea068e68781a38ac2068e35881a39aee068e2e481a3871a068e2e981a38aca068e17e81a39c6e068e21a81a38876068e36b81a399b6068e67881a39a16068e2ae81a38f72068e6b981a38b76068e1be81a38bca068e1e581a38cca068e07381a3806a068e0b181a389d2068e04a81a38da6068e21f81a39cce068e56681a395a6068e3bc81a38cce068e77781a3846e068e33181a38cbe068e22081a3874e068e7b981a39ebe068e12d81a38a56068e2ac81a39b06068e2c281a386ee068e2ef81a38806068e71781a39c8e068e3a681a383460c960eb832583be19ea0d1cd830347180c0d1c789047903ce56a80f38aca03ce23280f3957e03ce1cf80f395ae03ce17e80f3959603ce56980f3944203ce06380f3958a03ce3e580f3870203ce0b480f3815603ce2d380f3959a03ce33680f3864a03ce0d180f386b203ce46480f3949203ce079849981ce126632f84998cc6126600a8499881e126631e84998c6a126611b8499886212660cc849982f6126632984998ef212660dc8499812a126610d84998f1e1266500844980060d9618783e084372af410dc9d30437273410dc48d043705dc10dc24f04371a6410dc4cb043703dc10dc5e30c0903ce56a80f38aca03ce56980f388ca03ce55f80f3834603ce46480f386b203ce05580f382d203ce06380f3873e03ce1c080f38b4e03ce19280f39dde03ce56b80f385fa03ce56580f38cda03ce6c180f39c6e03ce51080f3958a03ce3e580f3874e03ce7b980f39ebe03ce12d80f39bc603ce68d80f3989a03ce67480f38cae03ce10d80f3886a03ce21d80f38dae03ce1b280f3847a03ce32980f380ee03ce0cc80f3889203ce01f80f3837203ce09c80f3812a03ce33c80f381e61266187849993e212663c78499800612661f0849981821dba079c46501e7031c079cac501e72afc079c39f01e72b54079c56501e72b4c079cad701e70bf4079cacb01e719b4079c7cb01e733a4079cc4d01e705a4079cd1b01e7378c079c3a701e73dcc079cf5f01e7096c079ca2101e738dc079c5a701e7360c079c0ab01e70e04079c32501e73bbc079c1a301e72324079c65701e71c5c079c21b01e71de4079c43501e710ec079c6d701e70d94079c07701e700fc079c65301e71124079c13901e719e4079c0f3093305ec24cca490933280424cc9d30933123424cc6c30933093c24cc6c709331264276c4ed0c871844321c0690edd13b648084ed89da190e110840686cb35ac1b2c28506cb33d41b2c6ed06cb158c1b2c6af06cb35ec1b2c01106cb16fc1b2c38d06cb174c1b2ce6706cb2b341b2cad706cb03ac1b2c35d06cb02cc1b2c01b06cb0d94321c36f0c87336c321ccf10c873444321c5610c871ac4321c1930c8735dc321c5e50c8716e4321c3cb0c871994321cc770c05086e38b821b8e42086e45f821b9192086e56b821b9442086e3e5821b88ca)) (q (ReplayFast.packedGroup 6 0x41e07581079bc6041e2328107866a041e11d8107820e044653b81119b56044643e81118166044634281119596044671b81118c5a044620f8111891a1c4a024c16900931194024c03500932b4c024c1ff009306fc024cabf0093031c024cac500930e7c024c7cb00930664024c07b009316bc024c0f30093033c024cde30093068c024c359009307f4024c23f00932b34024c77b00932af4024c135009306dc024c09500930234024cf6100933dc4024cd1b009335ac024c3a7009302ac024c25b0093090c024c6350093154c024c489009328bc024c4d300930aac024c41f0093106c024cacb00930124088c87d022304440a9c15302ef28040bbc27902ed090e0558243958a090e3e582438486099636982659dde09965668265957e099607582659bc609966268265899e099632b826589aa099603b8265950a099639082658e2e09966d582658c32099630e82658a3a099663b82658f26099605982658d0a09961598265800a099628f8265803609961b782658536099643e826585f6099656582659c6e18e2121cacd04872b14121cabf0487199c121c8f9048721fc121c64b0487195c121c51f04871864121c61d04871474121c72104871c5c3c941fd95a607f61ea81fd882a07f63b185008347360c0d1cabf03472b4c0d1c1ff03471dec0d1cabd034704d40d1c1bf034706640d1c1b7034702540d1c08d03473d840d1cf7103471f2c0d1cc4d034703ac0d1c35d0347346c0d1cce9034735ac0d1c01103470e9c0d1c0ab034718ec0d1c4ab0347199c0d1cc77034718540d1c51d03473bbc0d1c47303470cdc0d1c0b3034714e40d1c00503472cf40d1c36f0347006c0d1c29b0347096c0d1c2bb03470bec0d1ccf503470c740d1c6ed034733c40d1c563034734440d1c6af034715840d1cd7b03471ac40d1c5bf034735dc0d1c38d0347064c0d1c5d3034717940d1c3cb0347065c0d1c23f03472b340d1ce67034723cc0d1c681034716f40d1c7a7034736ac0d1c6850e95065e5698197882a09ba067c4650ab100d607980359ee200d603d80358b5e00d60638035958a00d61cf80358f9600d62328035989a00d655f803581d600d61ae80359bc600d60b480359a3600d66b58035874e00d60558035940a00d65038035944200d60cb8035806a033e56680cf8346033e77780cf83fa033e63b80cf88e6033e1b780cf8486033e7af80cf85fa033e71b80cf819e099645f82658c6a0996207826582f6099632982658332099624682658372099611a8265894209962478265811a09960478265812a099614e826585ce09966d582658da609962bd826584ca0a5605982958d0a0a5617c82959c3a0a5612a825a819f1194067c39f019f031c067cac5019f1f2c067c07b019f2814067ca07019f090c067cf43019d090e55f8243832e090e510824383fe090e2618243837e090e09d82438332090e343824385fe090e28e8243939a08d2067c0c7019f2b14067c465019f2afc067c39f019f01ec067c5af019f065c067c0ab019f00d4067c1fd019f31dc067c0e7019f281c067cacd019f068c067ceef019f360c067ca05019f03cc067cf71019f1f2c067c0eb019f05a4067cd1b019f3134067cce9019f35ac067c3a7019f3d7c067c2fd019f0c9c067c2f5019f38dc067c96d019f0b9c067c295019f1104067c243019f023c06742e794ba0b9e52d82e884872814121cde304872b14121c441048708ec121ca77048736ac121c4a1048702cc121c685048718b424641fd944207f650381fd940a07f656281fd8f9607f623281fd899e07f632b81fd94ee07f639081fd8e2e07f625081fd880e07f64f881fd891a07f60bd81fd848607f655e81fd811e07f60fe81b883472afc0d1c6670347233c0d1c8f9034721fc0d1c3850347242c49e403588ca00d60638035873e00d603d8035957e00d60cb80359b0600d65108035940a00d607980359ee200d656280358f9600d6626803581d600d61ae80359bc600d60b480359a3600d667480359ad600d60088035874e00d6033803582e600d60b580359e8600d621e8035886e00d636b80358d0a00d61428035804600d667a80358ac600d668780358d5e00d62b080359af600d635880358b7e00d66bb8035871a00d60c980358b7200d62e980358bca00d61e5803586fe00d60d1803581ce00d633380358f6a00d60658035806a0b9e77782e798ee0b9e04a82e78c520b9e23982e78da60b9e2eb82e786de0b9e2ef82e799b60b9e20182e799e20b9e71782e79a160b9e2f382e78aba0b9e3dc82e79ae60b9e2c282e78baa0b9e2ee82e78f6e0b9e71582e79c920b9e17383259ebe0c9617e832583a60c9617a83259c6e0c9631a83258e9a0c960bd832594be0c96246848285cf07fc173c4c305cf06fc173c66f0275074e56281d38f96074e07581d39bc6074e7af81d385fa074e19381d385ea074e71b81d38e9a074e11d81d394be0a520d1c0c70347378c0d1cd6b034711940d1cabf03470e7c0d1c1970347360c0d1c1690347346c0d1c07b034728140d1c067034705ac0d1c43d03471a140d1cce9034710dc0d1c6d703470a140d1ccf50347343c0d1c5610347008c0d1c56303471abc0d1cd7b034716fc0d1c193034717940d1c3cb034700440d1c38d0347174c0d1c6b1034735dc0d1c5b9034705cc0d1ca210347) (ReplayFast.packedGroup 6 0x39c0cbc465032f15940cbcad5032f161c0cbcb3d032f02ac0cbc067032f0dfc0cbc2e3032f09040cbc0cb032f02540cbc4ab032f07ec0cbc3a5032f10bc0cbc1bf032f084c0cbc16d032f10f40cbc197054107ee02981fb89ce07ee3e581fb8a0a07ee39c8ac283bf11940efc65703bf1f2c0efc50503bf153c56141d7818e075e56981d78aca075e56a81d78376075e0dc81d78056075e38f81d788ca075e54081d7866a075e21c81d78a0a075e2a78ac2839b06ec0e6c1b9039b00ac0e6c71f0399074e0df81d389e2074e26981d38332074e282856e839b199c0e6c465039b195c0e6c7cb039b14140e6c54f158506ee06381bb8ad62b4a0dcc0c703732b4c0dcc56b1589068e23981a3816617f2063c0c7157d05de03386b882d32b5c0b4ca2102d309d43c74153861e0b62083c199020f141411e40f78afe03de14e80f78af60d02079c77902d5031e07b80c7940a031e56b80c781e6031e01580c7818e041e23281079306041e38f8107820e054e3e581538882054e53b815384e6054e4e68153891a054e18081538372054e0478153957a054e3458630820f1194083c3a1158503de56b80f781ee041e2638107820e054e06381539586054e3e581539442054e56a815381e6054e015815388ca054e05581539306054e38f8153864e054e32b81538c7a054e31a815381ce054e32f81538cc6054e00a8153881e054e329815382f6054e0cc81538702054e0dc81538862054e11b8153887e054e221815384362b32083cad7020f07c407bcad501ef00ac07bc0c701ef119407bc0ab01ef1dec07bc10701ef2af407bc65f01ef198c07bc01501ef170c07bc38101ef10c407bc98301ef1c7c07bc77901ef10fc07bc44301ef2b3407bc9cd01ef06dc07bc69b01ef1b5407bc69901ef095c07bc0f702a7093c0a9c60502a7178c265410781e6041e0158107818e041e23281078e3e041e32b81078a0a06fa079c02b01e71194079c0c701e7099c079c56901e72b54079cad701e72814079c77701e71c7c079c28f01e72734079c1bf01e7141418040c7958a031e0fd80c78056031e56280c7818e03ce2b480f395aa03ce07280f395ae03ce51080f38b0603ce50280f38da203ce13d80f3862603ce0cc80f3839a0bba067c317019f0ad4067c60105d9031e23280c78ab22b0a03dc2af07f500ae0158ad680930c2c29740358be20a92015c0c700572b14015c39f00571f2c015c07b00571194015cc4d00572afc015c0eb00570d74015cde3005705a4015cd1b005733a4015cd6b00570044015c3a7005700d4015c18900571c04015c335005708ec015c65f0057198c015c66700572a24015ca77005731dc015cdab00573bbc015cf71005711cc015c0b300571a14015c3a100570dbc015c01b0057008c015cd8300570aec015c2fb0057158c015c5cb005733d4015c31d00571abc015c5d30057343c015ccf1005735ec015c5610057342c015c5bf00571ac4015c19300571574015cd7700571794015c7b9005716e4015c3cb005735cc015c5d700571614015c5df00571754015c40300571774015ce2f00571edc015c5e7005738ac015ce49005700ac024cad300933d84024c1ff00932cf4024c25b009306dc024c77b00930234024c09500932af4024c6d30093015c024c57f00930d54024c33f00931374024c47700930c6c024ccd300933344024c47100930cec024c11900931afc024c5770093134c024c605084100ae063802b9bc600ae6b5802b88ca00ae562802b957e00ae1cf802b80f600ae01a802b831200ae11d802b874200ae6c1802b82d200ae68d802b8d0a00ae011802b8ac600ae357802b9af600ae2df802b99d200ae626802b81d600ae1ae802b8f9600ae63b802b88e600ae1b7802b857600ae67a802b9a1e00ae2b0802b832600ae2f2802b879600ae6d5802b8d6200ae6bb802b8b7200ae2eb802b8bbe00ae201802b9c5e00ae059802b803600ae17d802b863a00ae678802b9a1600ae2ae802b8f7200ae6b9802b8b0a00ae2ea802b8bba00ae3db802b9c5600ae724802b802200ae2e5802b8ba600ae2f3802b866a00ae544802b9ee200ae380802b8cce00ae777802b950200ae53b802b81ce00ae7a1802b874e00ae055802b940a00ae503802b944200ae250802b880e00ae4e6802b891a00ae289802b82fa00ae10c802b82f600ae30a802b8c6a00ae319802b866e00ae015804983a6012629880499496012626280498d3201264fc8049959a01261878232806b031c01acac5006b0e7c01ac7cb006b01ec01ac465006b313401acabf006b03ac01ac35d006b378c01ac169006b346c01acce9006b35ac01ac3a7006b02ac01ac5af006b03cc01acf71006b00d4024cad300933d84024c1ff009306dc024c77b009306fc024c08d00930254024cabd00930664024c1350093033c024cd8300930124083c1bb020f075c083c1df020f284c083c63b020f14ac083c65f020f198c083c667020f31dc083ceef020f11cc083cb3d020f1b4c083c36f020f096c083c1fd020f0aec083c23f020f33d4083cacd020f399c083c6ed020f158c083c6af020f35ec083c5bf020f041c0a9c71702a71fc40a9c52102a7296c0a9ca5f02a7144c0a9cdab02a702cc0a9c68502a717640a9c3df022317941e54107959a041e55e810795a6041e56281078f96))) (q (q (ReplayFast.packedGroup 6 0x49609281cd855a073615381cd87b2073627f81cd848e08ba042c34f010b02141ed41bb820606ee6f181bb9ad606ee22681bb850a06ee67a81bb8dda06ee2b181bb8d5e06ee6bd81bb802206ee63b81bb834606ee1b781bb99b606ee67881bb9a2206ee2b081bb8d6206ee6bb81bb8b9206ee1c681bb8ba606ee56981bb805606ee25681bb8f2e06ee46481bb9b0a06ee22781bb816606ee2dc81bb832606ee00d81bb8bca06ee17d81bb879606ee23b81bb8cca06ee23c81bb8aba06ee3dc81bb9ae606ee2c281bb86ee06ee2ef81bb880606ee71781bb9c8e06ee18f81bb8d0a06ee26e81bb867e06ee1aa81bb86d206ee2ee81bb8f6e06ee71581bb80ae06ee72181bb847206ee73081bb86ce06ee2bd81bb9c7e06ee14e81bb9c4a06ee00281bb855a14ea01cc4e70073141401cc7c300731f2c01cc039023d00b6081802d818e00b632b802d8f9e00b6282802d8f8600b63e5802d823e00b601680398a9e00e614c8039845600e623480388323040c0c8c0c70323039c0c8c0b70323092c0c8c65703231f3c0c8c505032300b411441278262049e0478127957a049e0468127818e049e56981278056049e05581278cce049e2668127919e049e03a81278aa2049e15581278b8e049e09981278312049e38081278f9e049e3e18370821b1a2c1cb4103957e040e06381038ad2040e56a81038eee040e2b5810395a6040e56b81038056040e081810d958604363e5810d85d60436355810d84f60436510810d92da04364bb810d9192043615a810d85ce04360bd810d881204360c884068207031c081c77702072b5c081c56b020700ac081c1310207023c081cabd0207040c086cad3021b098c086c267021b1c7c086c28f021b0f9c086c983021b170c086c9cd021b0bac086c69b021b1b54086c10d0e45040e0158103818e040e13381038376040e2b581038ad2040e56b810384da040e56a81038eee040e0988103811e040e55e8103812a040e046810380ca040e56581038b6a040e135810384c6040e05581038efe040e08581038212040e081812781fa049e0e681278f4e049e3d881278fea049e0c681278ab2049e19181278152049e033812780be049e06281278176049e5668127832e049e114812781da049e479812791fa049e33c8127853a049e1818127824e074e03b81d386b2074e28e81d38a96074e0f381d387461bd20e6c1bb039b15ac0e6c02b039b031c0e6cad3039b01940e6cacb039b099c0e6c26b039b1dfc0e6c0fd039b040c0e6c109039b042c0e6c569039b2b5c0e6c26d039b2b540e6c777039b04c40e6c095039b098c0e6c3a9039b0f740e6c383039b297c0e6c18d039b15640e6c323039b08ac0e6c229039b07d40e6c14d039b02ec0e6c0a7039b14a40e6c679039b02a40e6c133039b1c6c0e6c53f039b010c0e6c6db039b2b640e6c30907c106ee55f81bb8ad606ee06381bb805606ee05581b995a606e633381b9919e06e625681b9863206e601f863a818f031c56b41978056065e37d81978812065e25d8197831a08a20c2cabf030b192c0c2c63b030b230c28e40c7958a031e2b580c682a32afc0a8c38902a323dc0a8c23702a314740a8cabd02a304d432540c782a2031e56a80c7818e061655f8185958a0616015818595a6061607281858b0606163688185830a065e56181979442065e1758197881a065e30d819792da065e13d81979192065e15a819785ce065e0bd81978812065e2038191842e14720c2cac5030b08c42c141518ad22b12063cac5018f0614063c0c702a316bc56a40c78ad22b12018c6ef006305440b8402b957e00ae56b802b818e00ae569802b88ca00ae015803183fe1dea015c0c700572b4c015c1ff005700ac018cabd0063170c018c1d7006306ec018c1b900631c7c018c465006302ac018c1df0063197c018c663006300c40c8c635032306440cbcacd032f07f40cbcac3032f1f2c0cbc1bf032f06dc0cbc199032f193c0cbc6a9032f1b2c0cbc21b13fd06460dc8191837606460158191818e064656981918e3e06460ef819181ce064659e819188ca0646033819186fe064606581918742064656181918f9606461a28191837e06460cc8191842606462a9819182e6064624481918256134a018c1b9006306ec018c02b0063031c018cad300630734018c71f00632af4018c1df0063198c018c65f0063075c018cc7700631594018cad5006308ec018c0b3006317f4018c47300630dbc018c2bb00631a14018c023006336ac018cf4300633d84018cf7100630e9c018c2f500632cf4018ceef0063378c018c465006335ac018c0110063065c018cacd0063399c018c1fd00632b0c018cd83006303ac018c1a100630d14018c5cb0063336c018cd1b0063174c018ccf7006306fc018c1b70063158c018cd0f006300c40c8c095032314ac0c8c6af032315840c8cc4d03231b4c0c8cd7b03231ac40c8c01b032316fc0c8cd7703230bec0c8c5d9032316e40c8c477032317940c8c5d7032333cc0c8c3cb0323177c0c8cd0b0323100c0c8c55d032338bc0c8c7b90323179c0c8cd73032316140c8c5d5032317740c8c7b7032307ac0c8ce510323393c0c8c1cf032320dc0c8c605032306440e9c12103a507f623283a0832f06e40cbc1bb032f00ac0cbc0c7032f2b4c0cbc71f032f170c0cbc1df032f) (ReplayFast.packedGroup 6 0x20671780819c8e020604680818da6020600580819ee202067af8081874e096a005ce3700172b2c005c44d001733a4005c00b01031d34040c8c9089d00e65698039919e00e62a88039878a00e61eb8039831e00e623380398b8e00e60298039810200e6099803982ae14d2016cad7005b00ac016c0c7005b2b4c016c131005b023c016c085005b02ac016cabd005b170c016c551005b1c7c016c09d005b3134016c095005b1784016c8c9005b113c016c35d005b260c016c4b7005b2884016cd85005b0234016c6d3005b0e04016ceef005b1884016ce37005b2b2c016cf5f005b040c016cde3005b35ac016c011005b0e9c016c44d005b0644016c02d00730a1401cc65f0073198c01cc015007331dc01cc039014311cc050c33501430dbc050ccdb014333dc050c6ed014302cc050c68501431564050c01b0143343c050c50d0143142c050c2fb01430d4c050cf7301431e74050c6af0143096c050c5f70143342c050cd7b01431ac4050c5bf014335dc050c38d0143064c050c5b90143174c050c5e501430f2c050c6650143032c050c53501430ab4050ce2d0143391c050c31f0143028407bcdab01ef175c07bc5df01ef100c07bce2901ef390c07bce6101ef0d9c07bce3f01ef389407bc7b701ef177407bc5d501ef161407bcd7301ef1ee407bc55d01ef0d0c07bcd1b01ef11d407bc70501ef0cec07bc47101ef0a3c07bc57708d502863e980a1843e05b204ecad3013b260c04ecabd013b02ac04ec069013b019c04ecacd013b162c04ec029013b123404ec9cd0219021608180858056021603280859596021604e80858312021623f80858ab20216285808588d2021204ec0c7013b2b4c04ec02b013b049c04ec065013b38dc04ecacb013b04c404ec08d013b025404ec6d3013b0e0404eceef013b113404ecc4d013b023c04ec5b5013b3d7c04ec103013b378c04ecd6b013b0e9c04ec191013b00b404ec015013b31dc04ec039013b0cd404ec18d013b153c04ec50d013b142c04ec469013b3dcc04ec25b013b0274050cdab014302cc050c685014317f4050c47301430dbc050c0a101ef03dc0adc18702b7059c0adc35902b723240adc44f02b700140adcd1b02b7056c0bac22502eb150c0bac0a702eb02bc0d24167830e059e2a7816788d2059e1c081678056059e3558167881a059e244816782ce05d61ec817582ae05d60858175819605d629a817584160a620b3c38102cf08940b3c54302cf029c0b3c0af02cf14a438e40f7869e03de0a680f7844a03de05d81748143031c050cc77014317f4050c47301430dbc050c6630143197c050cad3014300ac050c065014338dc050cacb01431134050c08f01432af4050cc4d01430254050c08d014316d4050c1030143378c050cd6b014302ac050c4ad01432324050c63d0143113c050c0050143346c050c70501431c0c050c6fd014327e4050c9ff0143132c050c5a901430c3c050c9d90143276c050c5ab01431234050c3fd01432064050cacd0143019c179409d874e02767af809d824e02760c6809d8a9e0276286809d9ee6027612d809d818e0276569809d82060276098809d811a027604a809d805a027600a809d8072027619a809d83220276015809d80ca027671b809d95960276369809d87020276777809d99d20276626809d811e02762da809d815602763e9809d9a3602760dd809d92ee027604e80a19b0a028635580a1944202861ac80a19192028631e80a18c6a02863c680a18f1202860c580a1880e02863c180a193d202864e680a1891a028600180a18b3202860b380a187c2028634c80a1878e2b32002cce9000b0a14002ccf5000b1bb4002c563000b1abc002cd7b000b336c002ccf1000b3444002c561000b1ac4002cd77000b1724002cd0b000b1574002c7b9000b35cc002c5bb000b0df4002c5e5000b0f2c002c01b000b0bec002c2d3000b0ddc002c5df000b100c002ce2f000b391c002c011000b0e34002c5d3000b1994002c5d5000b0954002c5dd000b0ab4002c7b7000b0a6c002ce2b000b015c002c00501ed0276081809d9bc602766b5809d99d20276226809d850a027667a809d8dda0276569809d824e0276063809d8fa6027668d809d8ac60276357809d9af60276008809d82620276046809d812a0276016809d98ee0276626809d834602761b7809d99b60276678809d9a2202762b0809d8d6202766bb809d8b9202761c6809d8ba60276015809d80ca027671b809d831a02762a7809d88d202762da809d811e0276777809d87020276369809d959602760c8809d802a027601c809d874e02767af809d8a1a02767b9809d84b602760dd809d92ee0276342809d9a1602762ae809d8f7202766b9809d8b7602761be809d8bca02761e5809d8cca02764b6809d8a16027619a809d8b0a02761bb809d8bbe0276201809d9c5e0276723809d863e0276059809d8f1a02763c5809d83960276042809d830602760c3809d824a0276714809d9c860276730809d86ce027671f809d9c4a02763db809d8bba02761b4809d86aa027619f809d89ba027623b809d85f6027600d809d8e5e02761af809d986a027661b809d80a60276058809d8afa0276050809d813a073629a81cd891a073656c81cd80ce07361c581cd959a07361b681cd86c607360e681d38c6a11120e6c8410c8d)) (q (ReplayFast.packedGroup 6 0x361a0800d8676003600680dd861a03763858ad880270254009c08d00271b4c009cce900271134009c285002733d4009c6ed00271a14009cd0f00270d4c009c6af002735ec009cd1b00271584009c6b1002735dc009c5c900271764009c5e500270f2c009c0b3002717f4009cc77002711cc009c36f0027336c009ccf100270044009c5db0027174c009cacd002739a4009c06700270dfc009c2510027032c009c42f0027014c009c0a7002719dc009c4f500271cbc009c1830027061c009c13700270bec009c74b00270b74009c0370027004c06ece350f91036e08180db8a9e036e5a580db95aa036e11d80db88c2036e24d80db8262036e06380db8cae036e3e780db83de036e2c980db87b2036e27a80db8456036e11680db81b6037605d816c81430624050c5b301432b54050c1310143031c050c02b01431c6c050c5af01430f74050c3a90143297c050c18d01431564050c4b101431184050c13b01430f64050c0a9013b02ec1124039818e00e6081803980720276015809d866a0276273809d83de02761ec809d878202761d4822a80731f0c01cc7a7066900b625a83a0801723cc2044005818e00165698005800a002e38f800b805a002e015800b831a002e0e0800b811e002e278800b8206002e216800b95ae002e0058039823600e60858039813a02a2005c1030017378c005cad30017031c005c02d00172b54005c005001700ac005c62100172b2c005c0dd0017260c005c4ad0017002c01ccdab007335ac01cc011007310b401ccd1b00731a1401cc0230073158c01cc6af007335ec01cc5db0073174c01cce3700731c7c01cc18d0073313401cc8c90073070401cc0950073113c01cc2b300730dbc01cc2bb0073113401cccdb007333dc01ccd0f0073158401cc6b1007335dc01cc5c90073176401cc5e500730f2c01cc665007312dc01ccad70073288401ccd85007316e401cc5d70073177c01cc403007338bc01cce4700730c7c01cc0b30073006c01cc08d00731b4c01cc08f00733bbc01cc3e700733dc401ccf5f00730e9c01cc5930073195c01cc0e7007331dc01cc2fb00731e7401ccd0b0073157401cc7b9007335cc01cc5850073175401cc5dd00731edc01cce2b0073390c01cce610073096c01cc09d00730d9c01cce3f0073389401cc2ad07ed002e063800b8e3e002e081800b84762b5a002c02b000b0014005c065159500160058005831200163bf800580720016626800585c2001655e80058262001604a8005811a00162ac80058d0a001601680059ee2001656a8005818e001656980059ebe001608180059bc6001601580059ad600161d380058156001603280058e36001604280059a36001656680058102001663b80058da6001605080059dde0016002825a8143233c050c551014300fc3e64039801600e6016803995a600e60c4803980722b5a042c60706e900e656a8039818e00e63d38039820600e60158039849200e626a803994be00e65668039812200e61ee803980ce03ca005c03915ad001622780059c6e00166d5800599d200162268005850a001667a80058dda00162b180058d5e00166bd80059a1e00162b080058d6200166bb80058b9200162ec80058bca00161e58005816600162fe800588e600161b7800599b6001667880059a1600162ae80058f7200166b980058b7600162eb80058bbe001620180059c5e00167238005802200162ed80058ba600163328005957a0016565800595a600160058005800a02163ca8d848103232416a407f959a01fe1bf807f959a01fe033807f86160bca013c39b004f01fc0134039805a00e656a8039820600e6063803995a600e611d8039816600e62fe80398072020663b808188e602061b78081826202060468081812a020633380818da6020604880819a36020677780818056020603280819c6e02065658081989a020617080818d0a02066d580818b6a020622680819ee202067af80819bc602066b58081874e020604080858ed60216355808591920216002825a810338dc040c1030103378c040cdab010335ac040cce901031134040c285010333d4040c6ed01031a14040cd0f01030d4c040c6af010335ec040cd1b01031584040c6b1010335dc040c5c901031764040c5e501030f2c040c0b3010317f4040c47301030dbc040ccdb010333c4040cd0b01031574040c7b9010335cc040c5bb0103175c040c5df0103100c040ce2f0103391c040c0110103176c040c5d301031994040c13101030234040c09501031b4c040cc4d01030b84040cabd010300b4040cf7101032b54040cf5f01032b4c040c3a7010302ac040cd850103002c12d4039818e00e6015803980ca00e6016803995aa00e60818039847600e61708039957a00e60988039812a00e60c680398ab200e605580398cae00e63e78039875a00e63e580398f6200e663b80399a3600e601c80819dde020605580819ad6020608180819bc602065698081805a020656a80818d0a02060988081812a02061708081957a02066268081818e02063e580819b0a02066d58081802202066748081889a0206142808199ea020637680819a1e02061a980818d5e02066bd80818bb602062e980819c6e02062b080818b7e02060c980818bca02061e580818cca020635880819aee02062dc80818bae02062ef80818806) (q (ReplayFast.packedGroup 6 0x1f6156807d8e5e01f6716807d85f601f6723807d8f3a01f618f807d9a1601f62ae807d8f7201f66b9807d8b7601f62eb807d8bbe01f6201807d9c5201f6721807d9cc201f6166807d86ce01f6215807d9c7e01f6195807d9c4a01f62f7807d8f6e01f672d807d8bba01f6728807d9c9e01f62c0807d8baa01f641b807d8d3601f62c2807d8d3201f66c2807d8ece01f639a83f080e32b54038c02d00e32b34038c07300e32b2c038c24500e3091c038c13100e30254038c08d00e30b84038c13f00e30f3c038c07100fb017403ec05f00fb031403ec03700fb2b6403ec30900fb1b841f04073930e11b2038cad500e32b34038c9b900e32af4038c02b00e3162c038c3f700e301c4039c17300e7032c039c11700e70f64039c38900e70eac039c3c300e70d1c039c69b00e70fc4039c2a903b100ce56a803395ae00ce0168033959a00ce4dc803385c200ce55e8033805600ce2c580339cce00ce68d803398ee00ce7a18033826200ce04a8033811a00ce36980339dde00ce0c68033989a00ce2268033815600ce1918033866600ce0f68033960a00ce255803380e600ce05d8033817a00ce0538033816200ce019807d80e201f604b807d87c201f60c1807d830e01f6187807d95b201f64fc807d86120762039c10300e7378c039cdab00e735ac039c01100e71a14039c02300e7158c039c6af00e735ec039c5db00e7174c039c28500e702cc039c5fd00e711cc039c36f00e7336c039ccf700e7343c039c56100e71ac4039cd7700e71724039c5d900e71794039c3cb00e71dac039c01b00e70bec039c79d00e7342c039c55d00e71ee4039cd7300e716ec039c5d700e7177c039c40300e738bc039c5e700e72b5c039cad500e72af4039c18d00e708a4039c22d00e7065c039c4bb00e7053c039c3d900e723cc039c8fd00e70804039c2cb00e70a74039c57b00e711d4039c33f00e7151c039c5d500e71774039c7b700e7033c039c68b00e71aa42bc407195aa01c65668071937201c61fb807182e601c60b5807180e601c60a6807187b201c62238071882201c6225807193ba01c614f8071897e01c62118071852e054a016c2e1005b2af4016c131005b0634016c02b005b019c016c37f005b0904016c0cb005b029c016c0af005b00b4038c11700e307b4038c3cf00e3082c038c12900e30f04038c16d00e31a94038c3e100e301b4038c1db00e3261c038c4bf00e32734038c69b00e30c841f8402d813e00b6038802d87c200b6186802d8d4a00b60c1816a804b0014012c0c7004b040c012c559004b2d2c012cad5004b0634012c667004b10a4012c7b101b5004e56b8013831a004e11d80138a9e004e5a58ad4801b0014006c0c7001b2b5c006c131001b0034009c1890027004c012cad5004b1c6c012c0a1004b1e9c012c18d004b1564012c4b1004b118406e40138aca0012006c103001b378c006cad7001b0014006c18d001b153c006cb4b001b2b54006c23b001b36ac006cd6b001b0044006cce9001b1134006c285001b33d4006c6ed001b1a14006cd0f001b0d4c006c6af001b35ec006c5db001b174c006c0b3001b17f4006cf71001b1184006c4b1001b12cc006c131001b3134006c095001b0234006c02d001b3d84006c0c7001b00ac006c3a7001b096c006c039001b1ec4006cc77001b346c006c473001b1584006c36f001b1ac4006ccdb001b35dc006ccf1001b1724006c5d9001b1794006c3cb001b036c006c0e7001b197c006c663001b199c006ceef001b1b4c006c013001b26e4006c00d004b399c012c0dd004b060c012c187004b009403ec4ff00fb0a6c03ec3f700fb055c03ec22500fb12ec03ec07d01e71024079ce4f01e723f4079c74b01e7113c32e402595aa00964dc8025820600966f180259ad60096008802599d200962268025850a009667a80258dda009634280259a1e00961a980258d5e00966bd80258bb600962e980258ac2009635880259aee00962e480258bb200962f280258796009605980258bfa0096239802586de009666d802599e2009668580258aba00963dc80259ae600962dd80258bae00962ef80258806009671780258bce00960478025957a00966268025812a009601580258592009602980258b220096397802585f600963a5802585a600967278025839e009634080258baa00962ee80258f6e009671580259c92009602b80258afe00961a080258af6009619d802588e2009614e80258ae2009601280f391fa03ce30280f3881203ce25f80f3897603ce56580f39c6e03ce092825481bb16cc06ec13b01bb19dc04ec425013b0f6404ec09d0939003604a800d811a0036369800d9dde0036008800d99d20036226800d850a003667a800d8dda0036342800d9a1e00361a9800d8d5e00366bd800d8bb600362e9800d9a3600362b0800d8d6200366bb800d8b9200362ec800d8bca00361e5800d816600362fe800d98ee0036239800d86de003666d800d99e20036685800d8aba00363dc800d9ae600362dd800d8bae00362ef800d88060036717800d8bce0036626800d811e0036033800d86fe0036128800d81960036217800d80a60036053800d815e003633b800d89ea00362c8800d8e5e00360c1800d830e003609b800d85f60036169800d8baa00362ee800d8f6e0036715800d9c92003602b800d8afe) (ReplayFast.packedGroup 6 0x1c60338071835201c62178071957a01c62388071867601c615080718aee01c60038071883201c630280718d8201c65658071934e12fa01cc1030073378c01cc0050073360c01ccd6b0073004401ccad70073031c01ccac3007308ec01ccdab0073172c01cc5d300731f2c01cc33500731ec401ccd1b00731a1401cc0230073158c01cc6af007335ec01cc5bf0073176401cc5e500730f2c01ccc77007302cc01cc5fd007311cc01cc36f00730aec01cc1a10073336c01cccf70073343c01cc56100731ac401ccd77007316e401cc5d70073177c01cc403007338bc01cc5e700733dc401cc6570073199c01cc02b0073009401ccf4300730e9c01cc00d00733d8401cc2f500733bbc01cc6630073197c01cc0e7007303ac01cc0ab0073313401cc01b00730bec01cc477007333cc01ccd0b0073157401cc7b9007335cc01cc5850073175401cc5dd00731edc01cce2b0073392401cc03900e31734038c98700e311b4038c4ab00e32b34038ce6900e31874038c06700e31dcc038c1a900e307ac038c05700e33944038c57f00e30d54038c33f00e311d4038c57d00e311c4038c11500e31814038c4bf00e326cc038c9a700e329ec3a04039820600e66f18039800a00e66c180399ad600e6008803995ae00e60638039958600e611d80399b5600e62e580398ba600e63e58039866a00e63d880399a3600e63428039804600e62b180398d5e00e66bd80398b7e00e62ec80398bca00e61e5803998ee00e605980398bfa00e6239803986de00e615d8039834200e666d803999ee00e668780398ac200e635880399aee00e62dc80398bae00e62ef8039880600e671780398bce00e60758039989a00e600d803985f600e623b803999e600e668580398aba00e63dc80399ae600e62c280398baa00e62ee80398f6e00e671580399c9200e618f80399ee200e632b80398cce00e60158039804a00e67a18039874e00e600680399ec200e617a80399dde00e633180398cbe00e60738039959600e671b80399c8600e6730803980a600e6028803986ce00e671f80399c4a00e61568039890e00e65668039807201c64dc800a80a33b7c028c6d300a30eac028405383fe014e04a805388c606da01ccacd007326e401cce670073040c01ccde30073001401ccd83007335ac01cc0110073172c01cc5d30073008c01cc56300731abc01ccd7b007316fc01cc5d90073179401cc3cb007338bc01cc5e700732b5c01ccac3007300ac01cc0ab007307ac01cce510073073c01cc03900a71874029c51d00a71814029c8fd00a7182c029c849084500e67338039959a00e625580398a2a18aa019c1030067378c019cdab00670014019cd83006735ac019c6850067008c019c56300671abc019cd7b006716fc019c5d900671794019c3cb006731dc019c0b3006717f4019c47300670dbc019c2bb0067336c019ccf70067343c019c56100671ac4019cd77006716e4019c5d70067177c019c403006738bc019cac3006703ac019c01b00670bec019c477006733cc019cd0b00671574019c7b9006735cc019c58500671754019c5dd00671edc019ce2b00673924019ce4300673984019c2cd00670044019c5cb0067174c019c5e700670c7c019c74d006709fc019cedf00673b84019c3ab00670e44019c399006708dc019c05100670a6c019c57b00670b1c19b400d818e0036333800d967a0036073800d800a0036561800d95ae00363e5800d80560036055800d94420036263800d896a0036298800d89860036353800d94b200364bb800d93020036565800d836e00360df800d811a003604a800d820e0036319800d805a00360be800d843200360bc800d8d32003616f800d80d20036566800d85020036128800d861600362a0800c805b1234016c2b5005b296c2504025958600963e5802595a6009635580259442009646480258c6a009625b80258c3600960bd802592da0096246802585ce1282009c56d07d10036033800d86fe0036120800d80a60122005cad500172974005400583e200160638005801a001638f8005800a004e06380138206004e0068013802600962ac80259696009656a802588c200960988025831a009656b8025807200963d88025804a00b608d802d821600b604e84f4804b35ac012c0c7004b0014012c103004b0034012c013004b1564012cb4b004b2b54012cad7004b1184012c18d004b0094016c039005b1ec4016cd1b005b1a14016c44d005b0a14016c0b3005b17f4016cc77005b11cc016c36f005b336c016ccf7005b343c016c561005b1ac4016cd77005b036c016c7e9005b198c016c65f005b039c016c3a7005b12d4016cf61005b3dc4016c25b005b04c4016c095005b0234016c6d3005b3bbc016c5f9005b157c016c2e1005b2af4016c5c3005b12c4016c4b3005b126c016cdab005b00ac016c0ab005b00b4019cacd0067399c019c58b006726e4019c03300e301cc038cacb00e338dc038c07100fb04a403ec07d012f13fc04bc11d012f0fdc04bc157012f089404bc595012f0c3c04bc58f012f27e404bc315012f276404bc6cd012f089c34c407d820601f66f1807d9ad601f6008807d804601f62b1807d8d5e01f66bd807d8bb601f62e9807d8b9201f62ec807d8bca01f61e5807d8cca01f655e807d805601f62c5807d8b8601f6055807d80a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1774005c7b7001738ac005ce4900170274005c0510017002c038c06700e30dfc038c37500e305bc038c48700e305cc038c76f00e30e1c038c0cb00e310f4038c2a100e31b5c038c48100e304ec038c21300e30364038c47700e306fc038c34700e31374038c4b500e30eec038c33f00e33d84038ceef00e30d54038c72905e9002e566800b80fa002e005807180e23bba04ec0c7013b1c7c04ecce9013b02cc04ec5fd013b31dc04ec473013b0dbc04ec31d013b33c404ec005013b2b0c04ec625013b35ac04ec71b013b346c04ec685013b0aec04eccf5013b343c04ec561013b1ac404ecd77013b040c04ecde3013b360c04ec023013b158c04ec6af013b35ec04ec5bf013b176404ec5e5013b0f2c04ec011013b0e3404ec5d3013b2cf404ec053013b07fc04ec721013b1c5c04ec189013b3d0c04ec02b013b0f5c04ec0e3013b038404ec3b9013b0f4404ecb07013b3bbc04ecedf013b01f404ec067013b0dd404ec16f013b0cf404ec173013b1dbc04ec387013b10f404ec2a1013b052c04ec143013b04ec04ec0d5013b036404ec10f013b035c04ec0fb013b0d1c04ec2db060901f630c807d8c3a01f67b8807d874e01f6566807d8b2e01f6005807d85ea01f628e807d91923d82006cd6b001b031c006c025001b1c6c006cd1b001b2b5c006c189001b1c7c006c5af001b00ac006c07d001b1fc4006c3dd001b297c006c685001b33a4006cc77001b02cc006c5fd001b11cc006c36f001b0aec006ccf5001b343c006c561001b1ac4006cd77001b040c006cde3001b36ac006c005001b360c006c023001b158c006c6af001b35ec006c5bf001b1764006c5e5001b0f2c006cf71001b00e4006cf43001b0e9c006c00d013b3d8404ec2f5013b004404ec5cb013b174c04ec0e7013b014c04ec051013b297404ec649013b088c04ec667013b3bbc04ec1ff013b01cc04ecac3013b03ac04ec0ab013b313404ec4ab013b006c04ec51d013b0bec04ec8fd013b0c7404ecacd013b39a404eccf1013b019c04ec375013b05bc04ec74b013b05cc04ec76f013b0e1c04ec0cb013b10f404ec2a1013b050c04ec13b013b04cc04ec0a7013b081404ec10f013b0b7404ec0431c6901f6063807d804a01f601c807d83fe01f6039807d815618ea039c71f00e71c6c039c18900e700fc039c13500e704cc039c45b00e72af4039c061011101c64668071918601c656580718a3a01c620f80718526192a01cc0250073062401cc0c7007316bc01cc00500732b0c01ccad700731f2c01cc02b00732b4c01cc6ab0073288401cc8c9007312dc01cc61b007325b401cc9f7007327bc01cc2e7076d00967b88025818e009600280259586009656b80258f9600967a18025820600960158025874e009632b8025804a00e601c8071989a01c603980719ec201c617a807180e201f6081807d9bc601f6002807d9b0601f66b5807d802201f656b807d818e01f6561807d847601f66d5807d8b9601f62e9807d8f9601f619a807d8f6201f668d807d8d0a01f6011807d8ac601f6357807d9af601f62df807d8bb201f62f2807d879601f663b807d816601f62fe807d88e601f61b7807d857601f6075807d8cae01f6626807d803601f617d807d863a01f667b807d9a1e01f62b0807d8d6201f66bb807d8b7201f62eb807d8bbe01f6201807d9c5e01f62f3807d8c6a01f631e807d8cce01f6777807d8cc601f632f807d81ce01f60d0807d88ee01f6679807d9a1601f62ae807d8f7201f66b9807d8b0a01f62ea807d8bba01f63db807d9c5601f6724807d863e01f6029807d80a201f602b807d8afe01f61aa807d867e01f623a807d80fa02760d4809d890e027655e809d8afa0276238809d8af6027619d809d8ae202762bb809d8c0a027604b809d89be027625f809d94ba02764d9809d934e1d0204bcacb012f38dc04bc2ad01dd01f66c1807d9ad601f6008807d8b9601f62e9807d804601f62b1807d8d5e01f66bd807d8b7e01f62ec807d8bca01f61e5807d9c5e01f62f3807d958601f6566807d9cce01f64dc807d8c5601f60f5807d811e01f6728807d9c9e01f60e7807d8b0201f655e807d8afa01f641b807d8d3601f639a82d680e7040c039c0c700e70014039cac300e71f2c039c65700e718d4039c4c700e712d4039c107037d00e60638039820600e60028039958600e656b80398f9600e632b8039805600e601280399ee200e67a18039874e00e600680399ec200e617a8039807201ce6268071820601c66f18071800a01c66c180719ad601c6008807195ae01c60638071958601c611d80719b5601c62e580718ba601c63e58071866a01c63d880719a3601c63428071804601c62b180718d5e01c66bd80718b7e01c62ec80718bca01c61e5807198ee01c605980718bfa01c6239807186de01c615d807199d201c667a80719a1e01c62b080718d6201c66bb80718b7201c62eb80718bbe01c620180719c5e01c62f380718cae01c607380718cce01c6029807180a201c677780718cc601c632f807181d601c600d807185f601c618e807199e201c668580718aba01c63dc80719ae601c62c280718baa01c62ee80718f6e01c671580719c9201c602b80718afe01c61aa8071867e01c626e807188ee01c618d807199a601c66688071822601c635f8071820201c635e80718b2e) (ReplayFast.packedGroup 6 0x56e2b2815b8eae056e33a815b95ae056e13b815b9586056e59e815b8156056e4dd815b821e056e0ad81658a060596230810c82b706340adc4d302b712140adc15b02cb19ac0b2cabd02cb05940b4c15f02d300cc0b4c22d02d30abc0b4c0bf02d30cc427f41678006059e00b816780d2059e033816780c20ae20adc06102af05040a9c37302a702c4065414180c20506045866a827f1e441ee413d87e62b0a09cc089027904d60338135886e05aa098c6970265014e0018053856a014e2d18053800e014e55e8053807a014e029813187f204c620b83d8824f23cc093c8fd024f045c093cac3024f0034093c4ab024f0854093c1410539049622a832881d303a414d411d95a60476532811d94ce04762d6844482370e2408dc5170c91045e51481178e5a0a72044c11901110456339865682270dfc089cacd022726e42ad410f8556043e20f846e821b0634086c335021b0fb4086c0510dc503be56b80ef958603be077810d8f6204361f680d8820f048c561410383e20d3a080c23b15ad03ee12d83a681ef220407bc72113f103ce2cc869881df297c077c7c3080d03ae502825881bb29743cc40db856a036e24686ea808f139c32a40318062011e02384d081b31b6c0fa40d592ee2962049c09301ab06e455f40cf957e033e3338184818f2b0c063c1f1018f11842f940c584621e6a04ecacd013b399c04ec457013902d61ad859e813b02d404ece57013b17ec04ec5ed013b0e5404e400380062afa04ec5f508b9008e011809c81431bb404e409f850a33d204ec5630d5d021e2b086b0809f013c0fd4031831200c2041c17715810206041808680fb0974569407185c62b0202bc0e704e1014e38d845e80a307fc0f740398c5e2afa019c5c3026900b630480808057192c55f40258f822b52008c9b30b1900360c486f08017139c130400592ee00164da89f88007002c001cad500071594001c0c70007000c002c71b000b346c002c189000b00ac002c005001b2b0c006c00b001b2b54006cad7001b0034008cce900231f2c008cf7300233d0c008c3a7002302ac008cad300233d7c008c4cd00230194008c79500231aac008ca2100232324008ceef002338dc008c4b700230e04008c2ab002325b4008c977002327bc008c12300230bd4008c655002308d4008c4bb00233134008c51d00230a74008c211002308f4008c17b00231cec008c2b500230024008c011004b1b5c012c361004b04e4012c03f004b01dc012c0e70065004656a801188d2004621d84308007031c001c00500072b0c001cad700071f2c001c00b00072b54001c103000700ac001c0ab0007195c001c0e70007199c001c56500070e04001cad300070194001c79500071aac001c23700072884001c8c900072b2c001c359000718f4001c635000712dc001c23d000705ec001c96d000725dc001c2b500071234001c1bd000705a4001c523000708d4001c54d00070f84001c29d000709c4001c00300230514008c09500230de4008c28707d1002e063800b800a002e081800b8056002e56b800b801600462b28011958600463e5801195a600463558011944200464648011896e004630d801192da0046016801185ce00460bd80118246004631a8656801b1594006c59d15a5002e006800b8072002e063800b804a002e38f800b80a6002e0ff800b8312002e2d7800b8e36002e68d800b99d2002e390800b8e2e002e7b8800b95ae002e7a1800b800a002e561800b81d6002e6c1800b8206002e6f1800b8056002e6b5800b8022002e1d3800b8166002e342800b8bfa002e011800b8ac6002e357800b9af6002e2df800b871a002e2e9800b8016014607380518cbe014633380518fe2014602880579dde015e63b80578c92015e1ee8057989a015e2398057834e015e52f805794ba015e00d805786de015e6d5805785f6015e15d80578bb2015e18e805799ea015e2f2805799e2015e68780578796015e68580578bee015e2ae80578d62015e3dc80579aee015e6b980578b72015e2c280578bae015e2ea80578bbe015e2ee80578806015e3db80579c5e015e71580578bce015e724805780e2015e7b0805785ea015e02b807d80fa02762bf809d80ce02761ba809d82de02761aa809d887a027619f809d8dae0a2a03ecd8300fb008c03ec56300fb1abc03ecd7b00fb16fc03ec5d900fb179403ec3cb00fb33a403ec5fd00fb11cc03ec36f00fb0c7403eccf100fb004403ec38d00fb174c03ecac300fb2b3403ece6700fb0f7c03ec59700fb334c03ec6bf19a101c625a80718f3206fa005c1030017378c005cd6b0017031c005c02500171c6c005cd1b00171a14005c0230017158c005c6af001735ec005c01100170014005cd83001716fc005c38d0017174c005cac300172b5c005c4d5001736ac005c5d900171794005c3cb00171c7c005cce9001702cc005c5fd001731dc005c47300170dbc005c2bb001733d4005cd0f00171584005c6b1001735dc005c5b90017175c005c5df0017100c005ce2f0017179c005c00d001700e4005c1ff001701cc005cb3d0017014c005c189001716bc005c72100171c5c005cf7100173d0c005c0eb001700ac005c3a7001702ac005cc4d001701dc005c01b00171894005c2fb00170c74005ccf10017342c005c55d00171ee4005cd7300171614005c5d50017)) (q (ReplayFast.packedGroup 6 0x2b2c010c021008f002c2994011957a0046024801183fe004603980118e3e00460c480118006004600b801182ce0046008804782d6011e1c380478276011e0238093959a024e0d98093887a024e56180938e8e1272023c87d008f1a64023c1810c8100860018021957e008600b80218f5e00860da8021811e0086024802183fe00861c180218ec200860cc8021967a00862b580218752008656b80218aca00861ee80218122008603980218e3e00860c4802194b6008632480218442008620f80218cb6008609980218086008602380218042024e26980938192024e04980d5959a035620c80d58366035624e80d59586035616580d580a2035639580d59442035615a80d587ea0352049cabd01271a64049c0eb0125032655e80c980d2032603380c98a8a03262d480c9959a032640a80938302036a010c00f0043000c010c01700431ebc010c095004306d4010c08f00430884010c76100430664010c3830043035c010c02101270f84049c30b01270afc049cacd012723f4049c69901270514049c29d01270b24049c4ff012714d4049c22501270574049c42707b1008604a802180de0086249802183ea008627f8021871e00861c58021809a008611280218042032a023c1ff008f0624023c71f008f107c023c133008f010c023c65b008f003c023c003008f06d4023cad7008f0c3c023c9f1008f0f84023c0470127134c049c09301932b34064c06701931064064c1b3019305cc064c49d01932b0c064c1430193052c064c05101930e743c7409390aa024e42c8544808f0254023c489008f01bc023c493008f07d4023c391008d02460ff8091875e024619a809184ee0246273809195460246561809193fa02460868091861e0246230809187c202461298091812a0362041c6e915a5012600180498f5e0126041804995a6012650480498706012638d8049875e012602480918122024e24a80938006024e34e809380c22af2048c00301230124048c69d0123023c55e4049809202460728091800602464dd80918106024656980918092024604880938226024e50480938126032600180c99412032638680c981922b5a089c00302271c6c089c7af02270ebc089c00302271ebc089c08302272b4c089ca09022726ec089c1130237024408dc1e502372a6c08dc4bb0237183c08dc04902370fbc08d41138122044e02481138006044e041811395a6044e50480928123000c048c7af01231c6c048c9bb0123020c048cad301232824048c09102271914089c6e715ad024604881138092044e041811395a6044e001811387de044e07281139412044e4dd81138e36044e3d781138ad2044e0778113857a044e392852c81df000c077c0ab01df0ea4077c19f0ec1024604880ef800603be04180ef95a603be50480ef8f5e03be55f80ef80ca03be56580ef835603be0d880ef811e03be55e80ef809203be1f780ef937603be38d80ef875203be2b480ef822603be56b80ef869203be3e580ee8123000c048c08301232b4c048c7af01232afc048c04901231c6c048c803012302442b44049800601263d780498106012656980499412012638d8049809204864dd8121866a04860018121815604863228121827e1d82024c00300930124090c405157d046e001811b8156046e288811b8ec2046e24a811b82be067a024c00300931ebc024c71b0093020c024c3350093139c024c00300932b4c024ca0900930e0c024c3b100930eb4024c9bb009302ac024c3a900931d84024c1990093067c024c229009314b4024c15f009302c4024c05700931464024c49500932b34024c1b100932afc024c06500932b2c024cad70093012408dc2770db5020e2b580838006020e041811b880a2afa08cc3c90233022c1144099800602663d7809995ae02663e18099831a026613380998cce02663e78099875202661ee8099845202663568099836a026604a8099865e026627f80998556026603e8aca811713f404c40839376020e38d80838006020e3d78083967a020e2b5808395ae020e13b80839586020e041808b8d3e022e346808b8d26022e34e808b891a022e18a808b8e22022e22c808b957a022e090808b861e022e565808b83f2022e030808b80f2022e01e808b8816022e09b808b859e022e144808b89ea022e004808b87ca022e4b6808b811604661d781198cd604663878119895e046605382a28117000c045c7af01170ebc045c1530117022c08cc07d023301b408cc4650233046c1f040838006020e38d80838f5e020e2b5808395ae020e13b80839586020e0fc8082822708ac089c1f5022714b4089c1610227016c089c5e900fd02f600180bd8f5e02f608980bd817a0772041cabf0107020c08cc00302331ebc08cc71b023315ac08ccad7023309dc08ccac30233063408cc3ad02330cd408cc56502332cf408cc05901df000c077c7af01df1c6c077c3af01df2b5c077c9bb01df0ea4077c38301df0f74077caa301df2a9c077ca9f01df0254077c9fd01df03bc1b2410f9586043e252810f882a043e20d810f821e0466199811987b204665668119823204b20adc00302b71ebc0adc11302b70dec31f40838ad6020e00180838f5e020e38d808395ae020e13b80839586020e0fc80838006020e3d780838e36020e1d780838ad6020e041815b959a056e19a815b89ce) (q (ReplayFast.packedGroup 6 0x1a6402dc63d00b70c440064007801e001e00e8007957e001e03280079596001e38f80078312001e04880078006001e3d780078156001e3b080078332001e1d4800795a6001e1c1800780b6001e0ca800781de001e11480078646001e0a680078286001e0588007814e001e29480078cf2001e02e800780be001e52d8007856a001e00380718c3601c6081847a80bf0f7402fc01f00bf094c083405d800601760d8805d89260176099805d806e010a02dc04900b7000c02dc7af00b702ac02dc76100b7066402dc3a900b70e0c02dc23700b72af402dc05b00bb01c402ec05f00bb2b3402eca5b00bb0b0c15a405b8092016e001805b846e016e55e805b8f5e016e0d8805b879e016e06a805b844a016e034805b80ce016e0a6805b828e016e0a7805b959a016e33c805b8586016e099805b891a016e15a805b807e016e52d805b8a8a016e54d805b909a191a00ec003003b1ebc00ec00f003b02ac00ec761003b066400ec3a9003b2b4c00ec383003b00ec00ec6f7003b03bc00ec229003b0c8c00ec143003b02c400ec0a7003b2afc00ec065003b16d400ecacb003b14a400ec01d00b71cac02dc73700b7014c02dc1c300b7007c02dc64900b70cb402dc29d00b723f402dc0711599014e56180538926014e01080538532014e1f0805382121aea00ec199003b000c00ec7af003b003c00ec3a9003b00ec00ec229003b019400ecacb003b02c400ec14f003b053400ec6f7003b014c00ec569003b007c00ec277003b070c00ec01d00b72b0c02dc49300b7001c3d940538122014e569805387ba014e196805394b6014e2228053856a014e4648053800e014e30d8053822e014e1ec80538912014e5618053821607a2025c71f00970624025c09100972b4c025c00300971ebc025c50f00970f74025ca5b00970174025c053009711ec30d40479596011e00180478f5e011e1d480478076011e11480478a52011e0588047829e011e3a28047803a011e0a680479596011e0a380478cf2011e0038047849a011e351804787b2011e1ff8047957a011e01e8338803b012400ec003003b1ebc00ec3a9003b00ec00ec229003b02ec00ec529003b0c8c00ec00f003b2b4c00ec383003b123400ec047003b0074025c04b00b701fc02dc05b03e9024635b8ad280bf0f7402fc50f00bf05c402fc20b01990176569805d94b6017606d805d856a01764fb86b2809b020c026c123009b296c2d1404b876a012e18a804b856a012e52d804b8c8e012e4258a9a803b1ebc00ec047003b05ac00ec26b003b061c00ec315003b09dc00ec30f003b00741f040478a1e011e1ee8047876a1b6201dc4e70077098c19a4011800600460d58046801f000c007c7af001f2afc007c017001f1594007c56b001f2b5c007c649001f0f74007c221001f00ec007c00f0023039c008c3af0023002c008c4f30023078c008cac3002307e4008c073002318ec008c0770023069c008c20700230a74008c61700231414008c3bf0825003e01d800f8006003e3d7800f8706003e24a800f80c2003e55e800f8006003e008800f8f5e003e2b2800f87ba003e56b800f94b6003e2d1800f8596003e348800f8d46003e1c1800f957e003e59e800f8ad6003e1d4800f8096003e0c4800f83fe003e3a4800f8076003e324800f80ce003e02e800f959a003e47e800f8126003e066800f9596003e053800f883e003e32d800f8262003e007804d8a0a013606e804d831a01360d6804d8ec60522007c00f009b07fc026c1c3009b118c026c461009b17ac026c3d9009b010c026c04d0455012e048804b8a0a0cd201dc00300771ebc01dc3a9007700ec025c00b009702dc025c1ab045100ee001803b8f5e00ee2b2803b8c9200ee1ee803b844200ee56b803b94b600ee1d4803b8ad600ee59e803b802200ee024803b870600ee0ff803b811e00ee0da803b835600ee04a803b957a00ee048803b8d2e00ee351803b8d2200ee2d1803b831200ee165803b8076012e0b9804b82d6012e06a804b8286012e0a5804b87b2012e114804b83ea012e1c3804b887a012e053804b8266012e09d804b959a012e007804b8086012e0498aca8087010c025c71515b100ee165803b95ae00ee246803b80ce00ee05d803b80be00ee02e803b959a00ee114803b844a00ee47e803b89ce00ee025803b829a00ee0a3803b82ba00ee1ec803b8e7a00ee1fd803b826600ee09d803b801e00ee01d80d787c2035e18780d7857e035e3208aca81ab0f3c06540c980ce03260b980c98b9e05aa01dcad700770e7401dc03b01931954064cad9019328b4064c38b01930e4c074409390fa1902023c0b7008f0304023c229008f05ac023c4bb008f141c1ee4021812a008606c80218db61cfa008c00300232afc008c01700231ebc008c76100230664008c1ff00230e0c008cb3d00231594008c56b00230ea4008cad700231924008c3dd00230884008c091002301cc008c0110043070c010c46300430084023c0e7008f002c023c4f3008f01dc023c04f03e900860ff8021833200860e1802188c600860018021802e008639280218bd600861648021846e00862d4802183aa16da008c00300231ebc008c38300232afc008c01700231d84008c19900232cf4008c56b00230ea4008cad700231594008c3dd00230244008ca5b0023023c008c0110043) (ReplayFast.packedGroup 6 0x2b2c004c00300130024005cad300172824005c065157d002600180098f5e00265618009831a00260248009800200263bc800993720026566800986ea002601d8009864600262b58009866a00260f9800995ae00261bf800980ce00262d7800980a200260878009830e00261e08009885e00263a98009828e0026063800987d600262098009804200261f08009860e0026065800982a6002629d8009814e00262428708800f0004003c9b9000f2b34003c37f000f0124003c067000f269c003c779000f000c003c07f000f127c003c30b000f09f4003cabd000f0f84003c0070013168c004c2cb0ea5001e56b80078006001e3d78007800e00263e580098012002e3bb8334801326e4004cacd00131de41ba40079372001e566800780ce001e1bf80078ef2001e24f800780fe001e14080078156001e4d98007934e001e00180078f5e001e5618007831a001e003800995a6002650480098ec2002604880098eee00261ba8009856a002601d8009875a00260c080098b42002602b800983e21b6a003c56b000f000c003c7af000f2b0c003c18d000f07cc003c375000f00ec003c3ad000f00840e2400180060006004800181ca00063d780018d4200061d7800189e60006071800181c200060738001800e0006504800195a600062328001967a000656b800183c600063e88001958600060088001959600063ae800195a60006561800183f200060018001957e00063d78001801600060248001831a00060b380018002004e252801381120cca000c00300031ebc000c00b00030124000c18d00030c8c000cad3000307e4000c72100031c5c000c2690003039c000c52500030004009c08f04a5000655f8001957a00062e280018006000600b800182760006064800189b2000656680018002004e07a80138d32004e07c801880230124008c00300232824008cad3002307e4008c72100231c5c008c7af0023002c008c2690023285c008c4650023107c008c525002301e4008c75d00230634008c25300232af4008c00300232afc008c01700230634008c3230023039c008c0b7002308b4008c2290023050c008c08b002304cc008c03f002300dc008c575002300e4008c0c900232b64008c20700232b34008c001002303d4008c699002323cc008c57315b500260018009800e00263ae8009800e002600180098ebe002602c8009941200265698009942e00262328009809200263d780098ad6002656b80098cb200261d680098a0a00260f1800989ce00260c4800983fe0026561800984a600260478009812a002605e8009957e002655e800980e6002603b8009809e00262a580098a6a00260fa800989b600260048011884a1cf2007c003001f2824007cad3001f07e4007c465001f0124007c525001f134c007c485001f056c007c0d1001f13fc007c00f00230cc4008c22b00230f64008c0ad02d5003e10e817280132b0c004c1f90013000c004c017001302ec004c0ed001308b4004c3b3001317cc004c15d001300cc03d4007800e00260248009800600263d7800984d20026005800989e60026350800981ca00260088009801e002655f800980ca0026565800995ae002607380098092002600180098f5e00260f180098a0a002600e8ac2800f2b5c003c009000f003c003cabf000f0194003cacb000f000c003c7af000f0124003c3a9000f001c009c3830027004c016c047005b00b4025c05b009500b6048802d95a600b6001802d8f5e00b6254802d86ea00b655e802d959a00b62d1802d805a013652d804d9536013602f804d91e61e62023c71f008f0624023c003008f06ac023c1b1008f0c8c023c229008f08ac023c65b008f02c4023c0a7008f14a4023c0bb008f050c023c08900b9004e0078013957e004e0018013800e004e3a480138f5e004e0098047808e013202dc69100b708dc55e404d95a60136561804d8f960136401804d8d56013631a823c808f0244023c003008f1ebc023c383008f0634023c253008f007c023c3dd008f296c023c5a3008f08dc55e40138012004e0078013957e004e03280138006004e3d780138752004e0038013811e004e0d58013957a004e11580138d22011a004c00f00132afc004c00300131ebc004c00700130e0c004c23700132b5c004c00300132af4004c69100131a8c004c26300131ebc004c4e700131964004c65f001300ec004c72100131c5c004c25f00130194004cacb00131d6c004c04900130244004c5b500131234004c04b0013168c004c375001305c4004c55500130134004c0090027296c009cacd0027051c009c14f00272b0c009c67900272a6c009c647002723f4009c00d002723cc009c84d002713bc009c0130539001e00780078092001e00180078f5e001e003805b84d2016e005805b89e6016e350805b957e016e00b805b80ca016e3b0805b9596016e008805b8332016e00e805b9586016e3e58ad6803b07c400ec253003b1dfc00ec503003b042c00ec0b90151001e56b80078006001e3d78007801e001e05580078ec2001e1c18007803a001e0c480078e3e001e55f800780ca001e5658007800e016e162805b8e56016e0c0805b9586016e0f8805b8efe016e042805b959a016e02d807181de01c60a680718cf201c60998071801a01c601e869880b7139c02dc26300b7196402dc23700b7)))) (q (q (ReplayFast.packedGroup 6 0x41eb4007957e001e00180078f5e001e00080079412001e569800795ae001e003800b8ad61f12003c003000f2824003cad3000f0044003c00b000f2b2c003c41f000f0124003c7af000f0004003c667000f0b04003c0ab000f1194003cac3000f0064003c007001f04cc007c4eb001f02d400940078006001e504800795a6001e2b580078006001e50480079586001e56980078022001e00580079596001e20f800788ca001e0008007959a001e1ab800789a6001e3d7800791f2001e4dc800790fe001e33380078582001e00c800780f2001e55e800780fa001e003800f8cb2003e273800f8efe003e007801d83a20076034801d82320076308801d8176007605f801d902e0daa007c011001f002c007c007001f2b0c007c019001f0004007c667001f000c007c7af001f1964007c4e7001f2824007cad3001f2b34007cacb001f107c007c465001f0d5c007c4d3001f26e4007c2c1001f01f4007c77f001f0744007c119001f02c4007c493001d006600180199412006656980198f5e006600080198cce00662b585b080271494064401180060046504801183fe2b4a005c00100172334005c00300171ebc005c66700170b04005c01700172824005cad3001713ac005c63b0017002c008c5af00231734008c2f70265002e001800b802e002e039863a800f001c005c00107ad001e55f80078006001e504800795a6001e00080078092001e3d780078cce001e160800795ae001e26a80078b5e001e2b3800785ca001e1c480078e1a001e1e480078176002a000c001000f000c003c00700231ebc008c4f300231f0c56b4009824a2b4a003c001000f000c003c7af000f001c004cad300130024008c56900232b5c008c77709c1002655f8009802200260098009831200260018009800e00265698009941200260008009809200263d780099192002645f80098032002639880098e66002614e8009823a0026004801d8b4e00762d7801d8d8a2b32004c0030013001c004cad300132824004c00100131ebc004c3dd00131424004c9b3001100660088019800600663d78019800e006656980198002006600c801d958600763de801d8b4a007631a801d85e22b5a00cc0130033062400cc0490033001c00cc0ab0033000c00cc7af00332b4c00cca09003316bc00cc7610033004400cc8d500332b2c00cc71f00330e0c00cc001003307c400cc65b0033020400cc10b0033021400ccacd0033006400eca5f15ad00660c4801995a6006650480198f5e00661f18019953600662878019846e00660b8801995ae006655e80198f8600660488019892200662d180198d4600660188019891a0066323801990960eda008c00700232b4c008c00300232824008c01300230ca4008c9f300230aac008c40d00230624008c049002302ac008c00100231ebc008c01100331cc400cc4450033299400cc3e300332a6c00cc5a70033049c566401180060046003801195a600465048011892e0046565801180260046194801182fe00462068011800200460088019958600663558ad680230624008c04900230aac008c71f002302ac008c00300231ebc008ca0900231d84008c9f300230034008c3f900231154008c1f1002312ac008c03d00231fb4008c65b00230854008cabd00230214008c5a300232b34008ca650023034c008c2d500232a6c008c50f002304bc008c01102e1004e000801384762b5a008c14f0f41001e00880078002001e0038013831216ba008c0010023000c008c7af00231594008c56b00232b5c008ca5f00231354008c05907b9002e0b9800b843e032a004cad70013297c004c7c300131cc4004c73300131234004c48f0013082428d40078ad60402000c00300031ebc000c001000f1de4003c9b9000f2b34003c00700130dd41d740078002001e4dc8007959a001e1bf800780ce001e0018007800e00261ac80098012002e569800b8652002e4c0800b9596002e29480ca80130d2c004c351001313fc0654007800e0026565800980060026004800b95a6002e504800b80ca2afa004c00300131ebc004c00100130124004c009001716bc005c26b00170624005c33500170f04005c1470017097c005c9b900172b34005c067001710bc005c7790017072c005c00700172b2c005c37f0017269c005cad700171f2c005cac30017061c005c73d0017002c008c0130023004400ccabf00332b0c00cc1f900331cf400cc8d50033032c00cc6a70033084c00cc5a300330a442f94013866a004e56b80138f96004e561801383f2004e56680138936004e1d6801386fe004e0338013838a004e065801380d6004e05380138426004e10e801389fe004e06c80138dbe1c22008cacd0023019c008c37f002307e4008c5250023134c008c75300231214008c3fb00230a34008c4ff0195002e4dc800b959a002e4d9800b934e002e3bc800b88ca002e50b800b9412002e53a800b95ae002e217800b8e7a002e0fc800b8a4a002e269800b8ea6002e244800b87f6002e29b800b851a002e55e800b8d22002e2d1800b891a002e4b7800b93f6002e2248526801302ac004c001001326cc004c9a70013000c004c7af00130024005c00b00232b4c008ca0900231d84008c0830e4d002e4dc800b959a002e3bc800b8006002e3d7800b8ad6002e56b800b86ea09da004c0070013) (ReplayFast.packedGroup 6 0x27c013cd1b004f0284013c5ff004f0064013cd85004f0e04013ceef004f000c013cabf004f039c013c015004f31dc013c431004f07dc013c43f004f336c013ce67004f33c4013cd11004f021c013cd7d004f16fc013c38d004f174c013c039004f0624013c187004f060c013c159004f058c013c64d004f3404013c4e9004f032c013cacb004f38dc013cd0b004f00bc013c683004f35e4013c5b9004f0df4013c111004f1994013c03d004f36ac013c0b3004f054c013c5d7004f1eec013c72f004f0254013c063004f1b4c013c4dd004f009c023c33f008b1834022cd750dfd00f63d186448073000401ccad50073004c01ccabf00730e0401cc015007310c401cc031007300e401ecac3007b000401ecad5007b10ec01ec003007b0d3c01ecacb007b0164032403983e22b0a019c4f500672afc019c34f0067116c019c671159500c6000803195aa1592002c005062900760e4801d838e08aa00cc0b30bf9004e000801395aa004e0018013803e004e00980198006006655f8019802e006600c801d95a60076000801d95aa007621f801d95ae007600e8031897a00c656580318ad200c638f80318cae00c63e7803188a600c61c08031886200c62718031806200ce1f38033958600ce000803395aa00ce21f80338a0a00ce2a4803383e20112018c00300632afc018c01300630004018cad5006310fc018c01d006315a4018c7590b610076000801d95aa00761c0801d8006007600a801d803e10c200cc00100332b542b24013803a004e0c48013959a004e00180138062004e019801395a6004e4c180138052004e009801995ae006613580198cae006655580198eb212da009c00100272b54009c0390027000c009c3810027004c00cc01f0861004e00180138002004e56a80138702004e0738013957e004e00b8013959a004e00e80138312004e019801395a6004e4c180138052004e56b80138b12004e4e68013802600660658019803200f6107803d959600f6294803d87c200f6094803d825600f6168803d80da14d201cc00300732afc01ccacd0073007401cc189007300cc01ccad30073260c01cc0310073000401ccad50073005401cc02900732b5c01cc26b0073195c01ccaab00731d6425b4033800200ce56a856480630074018c18900632b34018c003006300c4019cad30067260c019c26b006700a4019c5b100670cd4019c03915ad00c6000803195aa159200ec003003b2afc00ecacd003b00cc00ec03d003b1eb400ec001003b2b5400ecad3003b260c00ec71f003b005c00ec031003b2b5c00ec029003b273400ec013003b05ac00ec01d008f00cc023c003008f2afc023cacd008f00f4023c001008f2b54023c71f008f2b4c023c983008f00a4023cad7008f15a4023c0470093195c024caab00931d6425b40478002011e56a80478e3e011e56980478032011e56580479306011e3bc804781ee011e10780478006011e00b80478052011e01e80478f5a011e018804795ae011e4e680478026011e4ec80478702011e07380478cbe011e3f4804789d2011e06580478a52011e1f080478092011e023804b8912012e253804b80de012e30f804b8c7a012e003804b891a012e34c804b844e2af2024cad30093260c024c59b00930c9c024ca0d009318f41f840478002011e56a80478702011e21a80478876011e5618047831a011e06a804480632b4c018c9830063000c018c203006300c4221403d800200f656a803d95a600f64c1803d8e3e00f6001803d8ad200f62d8803d866a00f656b803d805200e6555803980b212da019c00100672b542b2401d8006007600e803383e200ce5618033957e00ce000803395aa00ce0ff803395a600ce4c1803388a600ce56b80338fd200ce2cd8033864e00ce3a1840e8063000c018c58915ad00b63b280ca8057005408a401d83e20076561801d8002007656a801d8e3e00762b48556802701a4009c4b90027004c00ecabd003b205400ec5c3003b03cc36a4019930e10ca009c1af1579004655f8011919a1e02005cad300172b0c005c6ab00172884005c7cb07e9001e03081568003001c000c00107ad00260f18ad6800f001c004c0010013000c004c00b00130044004c0ab00131ebc004c2c100132b4c004cabf001306e4004c8cf00131964004c40d00130024009c53d0c6d004600180118f5e004600080118016004616080118b5e00460ff8011800e004655f8011802e00460088013811e004e04a8013811a004e0d58013957a004e01980138056004e56b8013802600663248019953600662b3801994be006632c8019809e047a009c0010027000c009cabf0027005c009c0490027002c009c7af00270b04009c1ff00270044009c08f00272af4009c03300271544009c5af0027001c009c8f1002723e4009c0130033033c00ccacd00331c7c00cc5b100332b0c00cc5a7003302644014011800600463d78011800200460058011858200462d78011802200660ff8019800e006638680198386006632480198ace00663ec86588027000c009cabf0027005c009c049002707fc009c00b00271ebc009c2c100270004009c8f1002723e4009c70d00272b34009c15100270cbc009c13500272b0c009cacb002710640814011800600463138011836a1c32007c1390265002e000800b8cce2afa003c0070017)) (q (ReplayFast.packedGroup 6 0x1cf4006c0fd0335002e56b800b8976002e55f800b8012002e333800b8006002e007800b919e002e005800d801a004656180118ce600465108011894200461de8011880e00464f78011856200465078a58801b2afc006c003001b0024006c017001b003c006c551001b0034005c00300172afc005c00100172b54005cad700170024005c6670017135c005c4050017002c008c00f0023195c008c02b0023004400acf5f002b378c00ac67d002b114400ac7cf002b005c00ac551002b233c00ac637002b03c400ac4e5002b138c00ac6e5002b13e400ac4f7002b313400acf73002b0f3400ac3d3002b0eec00ac3d7002b03ec00ac013002b36ac00acd85002b1a1400acd1b002b008c00acce9002b2b0c00ac44d002b027c00acd0f002b021c00acd7d002b16fc00ac5d9002b044400ac5ff002b172c00ac5d3002b02cc00ac5fd002b31dc00ac1f7002b336c00accf1002b342c00ac683002b35e400ac5b9002b175c00ac7bb002b38bc00ac5e7002b38dc00ace47002b0c7c00ac03f002b0b4400ac2cf002b2b2c00ac003002b005c00ac1cb002b0fe400ac187002b060c00ac01500332af400cc5c10033006400dc54900370a0c00dcacd0037399c00dc5910037028c00dc4570037006c00ece5f003b018c00ec035003b137400ec33f003b35d400ec585003b175400ec60d003b38ac00ece43003b396c00ec09d003b38fc00ece25003b0a9c00ec0a501bd0066561801989ea00660f88136802b018400ac289002b050400ac16d002b0aa41ec4013910a004e4c080138d1227ea008c0010023159456a400f8002003e56a800f8aca2b4a005c00100172b54005cad7001713e4005c4fb00172afc005c0090017199c005c0030017005c005c01100171c7c005cacb0017195c005c00b001f1544007c8cf001f260c007c5c3001f2af4007c4c9001f27ec007caab001f1594328400b8002002e56a800b8aca2b4a004c00300132afc004c01700130004004cad500130e04004c0130013003c004c00900171e8c005c565001715a4005cad300172b5c005c7cb00172884005c2fd0017187c005cacb0017002c00ac019002b142c00ac43b002b10d400ac759002b1e5400ac59b002b015400ac2ab002b232400ac015003b008400ec657003b1a3c00e402186b2008607380218c6a008200ac01515ad0086000802195aa008621a8021887600861c08021869a008611e8021831a00860f88021882600860818021805a008609b8021817600860c18021814e00860578021806e00860218534803b2afc00ec623003b062400ec51d003b04f400ec077003b003400ec417003b0f6400ec01d0065006656a8019803e10c200ac72b002b1cb400ac48d0f51002e001800b8012002e55f800b801e002e000800b95aa002e2b4800b8aca002e25d800b8056002e3ac81228013003c004c00100132b54004c00b001315a4004400b8006002e000800b95aa002e55f800b801e002e334800b8aca002e569800b95ae002e510800b8f96002e220800b802a002e02c800b896e002e347800a802b000c00acabf002b003c00ac001002b2b5400ac01f002b19a400ac013002b0e0400ac015003310c400cc435003310ec00cc56500332b5c00cc2fd00332b2c00cc44100330624081400f8006003e000800f95aa003e55f800f801e00663d68019803e00665618019870200662b4801988fa006638d8019802a006601e801980760066218801982c200660c6822a801f0004007cad5001f000c007c01f001f0004007cad5001f0e04007c00f003310d400cc4e30861003e000800f95aa003e56b800f8ad2003e561800f8006003e013800f89ae003e00780198312006606280198032008627c802182b200860c6822a8033000400ccad5003315a400ccde30033000c00ccabf00332b5c00cc0270033135c00ccdab0033361400cc013003333a400ccac30033113400cc09f0033346c00cc0a100331a1400ccd0f0033021c00ccd7d003316fc00cc5d90033044400cc5ff0033172c00cc5d300330064010c00f00430b04010cc77004307dc010ccdb004333c4010cd0b00431a0c010cd79004316e4010c5d700431eec010ce2f0043179c010c017004300c4010c18900431c04010ceef00433d7c010cf73004303ec010c021005f00bc01cce370073391c01cc31f007302cc01cc381007310c401cc4e5007307c401cc41300731cbc01cc08d0073124c01cc0950073018c01cc6d300730ab401cc4dd007338a401cc33f0073011404b402f95a600be55f802f91aa00be4c0802f8c7600be328802f904e00be55589fa80432afc010c00300432b2c010c75900c9003e009800f9586003e000800f95aa003e018800f804e003e007802195960086010802f8876040a010c00100432b54010c0030043004c010c031004315a4010cad70043009c010c00f00432b2c010c4d700432b0c010c381004310c4010c4e500430634010c1f10043104c010c493004305ac010c1710043072c010c0c1004302ec010c3490043050c010c20d0043014c010c021005f026c06f400f8006003e569800f9586003e55f800f802e003e46a800f856e003e275800f957a003e030800f83e2003a013c001004f2b54013c031004f3d7c013cf73004f03ec013c569004f378c013cad3004f004c013cce9004f2b0c013c44d004f) (q (ReplayFast.packedGroup 5 0x1656a8005957e001600480058cce00160018005802e00160068005919e001631b8005801e001600580058ef2001621a80058876001621f8005959a001643f8005802200165618005800a001e155800780ea001e32880079402001e5068007842a001e46780078556001e253800790fe001e1e680078776001e1eb800795ae001e5548007891a001e49e8007858a001e07f80078cf2001e15080078c2e001e08280078186001e55e8007868e001a008cabf0023233c008c6670023188c008c3bd002303fc008cad7002324f4008c6ab0023283c15840058006001655f8005802e00160048005800a00460c48011801a00462a880118d9e004601f83f88017000c005c00b00230004008cad500230e04008c01f0861003e000800f95aa1592006c001001b2b54006c56515a50016000800595aa00162b4800580160016000800595aa001655f8005801200160078005919e0016002800d85560036233800d894600361c08430800b0034002c003000b2afc002c009000b199c002c657000b005c002c00f000b233c002c637000b0554002c551000b03c4002c03f000b0eb4002c00b000b0004002cad5000b0044002c779000b10d4002c43b000b10fc002c64d000b2b34002cacb000b21fc002c9fd000b0674002cad7000b2aac002c00500272764009c40100270b14009c75100270a84009c3cd00270f4c009c3d700270b44009c2a90027001c009cabd00271704009c5ab00271814009c5e303c1004656a8011870200460018011803e10c2006c003001b2afc006c009001b005c006c00f001b1544006c03f001b199c006c3ad001b1e8c006c657001b1f3c006c00b001b0004006cad5001b131c006c4c3001b0034008cad7002304dc008c38100231f2c008c04100230094008cac3002310d4008c43b0c25003e000800f95aa003e2b28ad2801b2b54006c381001b260c006c4a30049002e000800b95aa002e2b4800b8002002e56a800b8006002e55f800b8012002e27c800b802e002e202800b80160036006800f95a6003e2a8800f801e00460c480118952004655e80118b8a00465658011883a004620b83da801f0034007c003001f2afc007c00b001f0aac007c009001f2b4c007c8cf001f1944007c405001f0004007cad5001f2b5c007c667001f13e4007c657001f004c007caab001f2b2c007c029001f2b34007c067001f1074007c4170ea50036005800d957e0036001800d80120036202800d8002003656a800d89f20036006800f8312003e20a800f88360f6a006c4c1001b1294006c001001b2b54006cabf001b0024006c667001b138c006c7cf001b00ac006cac3001b) (ReplayFast.packedGroup 2 0x158200060008003800e2b4a000c00100072b54001c56700090006001800195a600060008009958a15aa003c005000f15a40034003800600260008ac4800f2b54003c001000f2b14001cac10007000c003cb09000f0fbc003c0010b05001656280058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002000000000000010000001000000240010002000000001820221001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000000000000010000001000000240010002000000001820221001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002000000000000010000001000000240010002000000001820221001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 36, 41, 45, 53, 59, 60, 97, 112, 126, 129, 156, 184, 241, 256] 0x10002000000000000010000001000000240010002000000001820221001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 18 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 17 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 63 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
