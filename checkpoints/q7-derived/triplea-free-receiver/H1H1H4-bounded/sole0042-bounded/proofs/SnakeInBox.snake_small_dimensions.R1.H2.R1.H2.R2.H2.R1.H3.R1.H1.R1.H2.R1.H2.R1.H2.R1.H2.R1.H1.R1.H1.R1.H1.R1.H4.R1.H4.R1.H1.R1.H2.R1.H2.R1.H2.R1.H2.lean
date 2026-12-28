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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x311411ecc47047b30dc11ecc29047b308411ec62d157d08ee119823b801e08ee03e823b843608ee110823b843a08ee118823b995608ee626823b995a08ee64a823b98ee08ee642823b98da08ee11d823d97ca08f65fb823d847a08fe603823f982e30aa11ec07d047b086c11ec221047b08c411ecc99047b31b411ecc6f047b316c11ecc55047b310c11ec23b047b2f9411ecbf7047b301c11ecc17047b309c11ecc1f047b02dc560423b98b608ee64c823b97ba08ee05c8ac0801f08cc007c00f192d08ce644823383e6322a007c00f046731dc6434223989a315a00dc21d0037006c617421d843a088e1188c18843b0874111c2211811087610d821d843a2fe2007c07d001d086e03e821b84362f9a03ec07d044708d45e9407d80fa088e0088223842e088e5de8223977e088e5da8223976e088e5d382239726088e5c6822395d62e3a007c00f0447086c111c21d0447006c111c23104470884111cc7304473134111cc57044731c4111cc5b04472f9c111cbf904473024111cc19044730bc111cc47044730a4111cc2b0447307c111cc170447301c111cbf704472f94111cbdd044702ec560401b8036088e1188c1a8037006c111c2211815006e10e801b80362fea10ec21b043b08cc5f5421b8436087611a8bd4843701f410dc223178501f6008807d843a2ea2008cba10023078c5d1400f801e00466268c58801f0044007c233001f006c007c231001f0884007c235001f0874007cc49001f312c007cc35001f30dc007c07d001f2f54007cbeb001f2fec007cc0b001f306c007cc2d001f30bc007cc21001f3064007cc09001f2fe4007cbe7001f2f4c007c00f04372ea410dcbbd04372edc10dc62f157d003e5d0800f801e2e8a03ec22300fb087403ecbc100fb2f0c03ecbb700fb2ea403ec07d1745004610d8011846200461108011803600461198011846a00461118011843a004610b8011986200466198011983e004660d8011981600465fd801197d200465f5801197ba00465ea8011978200465e18011976a00465d58011802208ee5c68b92846708d4119c23317ad08d65e5823583ca2f3210dc2310437086c60e4231981e08c60018c108437088410dc21b181908865ff822183de300210dc01b0437086c5fe401b8476006e119801b97da006e5f7801b97ba006e5eb801b9796006e00d8bcc8437086c110c23b17e1086e110821b84362f6a110c231044308845e44231846a08c61188bb2846b08f411ac235173d08f67c9823d9f222e2a11dc21b047708cc5ec421b8442086e10d8bc6844308c4110c221176108c611a823184622e7211acf91046b3e3c5c44233843608ce1118bc48437088410dc21b175d0886118822184422e6a118cf8f04633e345c342238436088e10e8bac8437088410dc21b173108867c682219f162e1210ec21b043b085c5cb421b9f16086e7c48b82842f3e2410bcf87170108461088f4c842b3d2c108cacf1e91002e0058e06841f002c702420d8016380a104c00b1c01081e0058dfe840737f4005cac71bf50026004800b9692002a100c00904032d1c00540078012001e5a2800a800b0014003cb3b000d07f600281fd9672001a0fcc00503f32cdc00341f7801207de586800a80070014001cb03000d0006000800395fa000a0fac00103eb2bec00141f3800207ce57c800283df00040f7caf70005079600081e595e6000a0f1c00103c72bbc00141e195a207865648ae283bb2b3c0eecac715c1076656481d995a22b7a0eacac703ab2b3c56e41d19346002a0e7c9a1001507364cf800a8397267400541c99336002a0e3c999001507164cb800a837b264c00541af92ce002a0d6c965001506964b1800a83432574005419d92b6002a0cdc9570015062e4aa800a8303002c0c0c949001105fe005817f928e00220bec00b02fb2514004417b801605ee4a0800882f323a4003417791ce001a0bac8e5000d05be471800682c72384003416191be001a0adc8dd000d056645c800682af22dc0034151916a001a0a4c8a7000d0516451800682832274003413f800e04fe44b8004826b001c09ac893000904c6003813191220012095c86f000504a64358002824321a4001411f8e26000a08ac711000503e6386800281ef1c2c00140f58d0a002a079c683001503c6340800a81df19fc00540ed8cfa002a075c67b0015037633c800a81b719dc00540d98ce6002a06bc65b0005035632b800281a7195400140c38bf6001a05fc5f9000d02d62fb8006815b17d400340a98be6001a050c5f1000d026e2f68002812f17ac00140918bba000a045c5d9000502262ea8002810f16e400140858b6a000a041c5b3000502062d8800280ff16bc001407d8b5a000a03dc433001101e6215800880eb10a40044073881e0022038c403001101be1fc800880db0fdc004406b87ea0022032c3f30011016e1f8800880b30da4002405786c6001202ac3450009014e1a1800480a30cfc002404f867a0012026c3350009012e002804b8646001a024c00500930c840034047800a011e18f8006806b001401ac31d000d00ce1808000806305e4000402f81ee0022016c0f3001100ae0768008805302240024027810e0012012c0850009008e03d800480430164000401d80a2000200dc04f000100560268000802700cc000400f80620002006c02d0001) (q (ReplayFast.packedGroup 6 0xfc650383f194160fc651e83f187e20fe61f083f986920fe61a783f987c60fe655f83f9819a0fe611283f9811a0fe60cc83f983aa0fe63be83f9800a0fde30a83f58c4607621f8cac307e3026c1f8c37f07e30dcc1f8c37b07e32b341f8c87707e30fc41fac08d07eb02f41facabf07eb07541fac22507eb197c1fac1fd07eb06641fa43f195860fc60dc83f183320fc655f83f1878e0fc63be83f18cbe0fc604383f181f20fc630a83f18c460fc21f9c31307e7026c1f9cad507e72b041f9c0e907e70fbc1f9c37f07e70e0c1f9c37307e70dec1f9cacd07e72a641f9c87707e7281c1f9ca0b07e728f41f9c3f707e706dc1f9c1b907e707c41f9c19907e7065c1f9cabf07e72b0c1f9c3c707e707541f9c65f07e71df41f9c08707e703e41f9c1fd07e50fde04683f7817a0fde55f83f783aa0fde11683f78cbe0fde0fe83f7831a0fde0cc83f795860fd61e383f58efa0fd604383f581f20fce30a83f195b60fc60ec83f1812223b21f7cac107df0f841f7c34907df0d3c1f7c3e307df03341f7c22707df02341f7c4eb03a90fb65108aba87d70fac1f6cac50ac50fae3338abe87d301a41f4c06707b10f9e03183e5811e0dda1f1c34907c70d3c1e043df832a06e21eecacd07bb2d6443243db95262b521ecc86115990f561bb83d5811e2af21e7c641157d0ec612583b087932a5456a43958f960e560c68ac2871b0e341cac39503a90f1e3bf8ac2878302ac1e0c0b103a90ef656983bd919e0ef61828a548777042c1ddc0fd03b90976562825d84ba1ff21dcc18d037d0ede41a83b7907e2b6a1dacacd076b056c1dac17510c9094e31f825385da094e2e88aca8487090c129c253076b2b141d8c7cd1585031e03380c6875f040c1d7c10915b10eb617c83ad965a0bda1d5c7c30ff907a656181e9833e07a2179c2f315990ea603981dc874727fc1d1cb7313f90e7656a839d934e2a5a19ecad3067b260c19ec30514ad0a46144829185220cf6565833d959a0cf64c3833c8737295c5694397819e2b02012c649157d008e0118025804a0e5e00f8abe871f2b4c1c7c8d706f10e2e5288ad286fb220c56641e783ce2b0a015c16b005705cc015c02b06fb01e40ee437995a60de64c08a5086ef031c56043718d220dc63988760859f0b3c565436f93a60dbe4e681e0862b1aa418a436b8e361fe21b4c9d706d327440f0436186c23ad21afc35f1e290d9e1b08eb686cb0d8475c436386be3c5a1b0ceaf06c307f4758435f9e1e0d7e1008f10863b1b7c18e4327864e3b321aec3271d9d0d561938ed086a73b7c1a9c3a11dc10d360c4834d8e3e04f21a3cad3068f29441a2ca09068b282c0db4343860a0cda1a0c00707f50cfe3e187fe867b21f419ec9b906771c7c4fc41eb83d62b0a16bc2d715950cde0fe83368673294419cca530673281419cc1a503c10cde1ca834685ab0b5456542d385a62b2a19ac7a5066b1ef43ff433393060cce4c281368663282c198c46d15a90cbe171832f94a20cbe0d0832f92ee0782196cac5065b1f2c3ff4247848e2b4a195c14d065710dc0b6432991e20ca647b81d8864f3b1c193c0051d910c9633387f88647295456941bd93f606f64fc81bd834a06f60de81e0864324440ec431f940e0c7e47e88a8863b1b640f0431b81260c6e303831b818e0c6e0308abc8633001c18cc9b5063320544ac40e781ce2b0218bc0a103b10c5635881e0861b1b6c186c6e103c10c1e2d38abc860b28ac182cac309210c0e56a830394122a5a180ca9715a90bfe0b882fd828e0bf60a681dc85eb02ec17ac20b02e50bbe0338acc85db2afc176c03d05db0114176cabd05db181c31f42eb958a0bae12e87f885d30394174c0e905cf1fe456242e394aa2b4a16cc2d915950b7e7c28f948003000474442db80023a1a165c0011d090b260008e8283eb07d46a042c783ea34fa161c1f51a790afe0fa8d3a857b07d469c42bb83ea34da007c00f199d08ee11d8cba857308ec65c42b7847632da15ac23b19690a8611d8cb2846708cc64a429f8466324a14ec23319210a6e1198c8e853308cc646401b8036321210ec21d18d50a5e10e8c688437086c6204295843630fa120c24118490a3e1208c22846308c460a428d8462304a110c22118090a1e1108c0280fb01f45fa423d847a2f8a13dc23d17c108d611a8bd084f308d45e7401180222e9a13ac0111749085e10b8b9484e7085c5c942719f0e2dfa137cad114dd09b65688a3484d72b2440f4265957a099600b826595ca006212ec669157d096e3ff8ac4803f170c00fc5cf003f007c55e425983d22b0a12bcad304af282452b42558126095604782558c7e09462e28abc848f2824528424595a609165108a52847f2b2c11fc27f047f0c2c16740019cfa00060008e7e83eb34cc0fac1f51a69088e6a982238332355200dc21d003731bc00dc01b0445087610d821d843a08fa00dc21d0037006c623421b8482086e10d8c26843b086c10ec21d1855090660f82419842024e56080938126090655e82418c162afa11fcc43047f313462a421b843608fe1188c168437086c11fc221180d086e03e821b84362fda03ec23d00fb01f45f2423d97ba08f65ef806980d22b02007c23b001f003c65e423b995e08ee0fb8cb0801f003c11dc01b0477087411dccab0477326c11dcc4d047708ec11ecc57047b) (ReplayFast.packedGroup 6 0x21e1ee80878242021e0e5808787e2021e1c08087839e021e56a80879532021e1bd808786e6021e06a80878abe021e569808793fe021e505808783a2021e0e28087957a021e1ee80878136021e56680878302021e0be808782f6021e0dc8087836e021e0cb8087831a021e0cc808783aa021e56180878efe021e3be808781f2021e043808995b60226044833181160cc642f833190460cc640b833195960cc61a4833193060cc64c28331859e0cc60228331823a0cc655f83318d860cc631683318d8a0cc62d483318afe0cc635386a4852f0dfc14bc383052f0f7414bc121052f0fc414bc381052f2b5414bca99052f2b3414bc37b052f0dcc14bc0e9052f2b1414bc0d5052f031414bc0bd052f023414bcabf052f075414bc663052f0e6414bc2970663282c198c17306630e8c198c9ff06630cc41b6cacb06db26141b6c1e506db02241b6c34906db217c1b6c18306db061c1b6c81706db0b3c1b6c2d906db00dc1b6c2a306db014c1b6cad906db093c06f433193fe0cc651e833186620db60d1836d845a0db61128b2686630ee4198c1bf06632b0c198c19906630f1c198c77d066303e4198c61d15b50a5e569855e84472b14111cac1044703a4111c7f104470244111c3eb04470714111c1cb04470934111c223052f019c14bc3f3052f103c14bc3a315950936560824d80c20f92111cac504471fc4111c1c50447072c111c223049b0e8c5654223959a088e55e82238826088e7338223958a088e1f582238122088e6f182238fe2088e3f482239582088e07482238816088e2ad822395aa088e3d78223844609366b5824d9ee20936769824d829e0936680824d9a36093664c824d98ee093600d824d84660936653824d84760936007824d9baa09366ce824d9a8a093606a824d9b8609366d5824d9f06093616f824d9dde09360e2824d9e5e09360e5824d9e7209360e8824d9ca209360e7824d9ed60936004824d9e4609360bd824d9e0e09360c0824d87fa0936207824d9d1609361f9824d80d2093602e824d80be09361d1824d9c6e0936212824d958609366c1824d884e0936198824d86a609361d0824d87c209361f7824d9e8609364fe824d8abe09361a7824d87c60936201824d86b2093629c824d8a5e0936294824d849e0936126829790ee0a5e4ff829781360a5e7af82979d460a5e62d8297819a0a5e0028297957e0a5e75e82979efa0a5e49082979eae0a5e1b68297854e0a5e4c18297930a0a5e14b841b8126106e7bf841b924e106e674841b9e32106e641841b9eee106e2bf841b997e106e14f841b9ede106e353841b9996106e652841b9eca106e352841b99ce106e15c841b9eba106e67e841b9992106e7aa841b9a2e106e672841b8422106e697841b99f2106e7a3841b83ea106e689841b9e7e106e6a8841b9a56106e79a841b9ace106e163841b9e56106e6bf841b9a9e106e790841b9b32106e6b1841b86c6106e6d4841b9af6106e786841b9b7e106e6ca841b9ba2106e6d3841b9bc2106e6dd841b9bee106e6e7841b8016106e6ef841b9c32106e6f9841b9c62106e107841b9c96106e70b841b9cc6106e716841b9cf2106e723841b8002106e72f841b9d2e106e73a841b85b6106e74a841b9d42106e756841b86ca106e762841b86aa106e76e841b9dd6106e77d841b9e06106e77b841b9dce106e76d841b86ba106e761841b86ce106e755841b9d3e106e749841b8596106e738841b9cb6106e721841b9c52106e70a841b841a106e6f7841b9bba106e6e6841b9b6e106e6d2841b9b22106e6bb841b9abe106e6a6841b8586106e693841b9a1e106e67a841b99be106e668841b99a6106e35f841b8222106e07c841b95b6106e56c841b8116106e019841b8b52106e2d0841b8b8e106a213c3fd084f2b4c213c357084f0f845a14425958a10963f88425812210962ad842595aa10963d78425831a1096560842581d210960e58425838a10961f58425881e10961f98425829e10961248425845a109605d842286633d3c198c3311ea10c7e409831e88470634211c1f10381106e40b82d4883307c40df441595b2105601b813888273824209c8171c150a9e70d82a79c3a0a9e153841385662b62207c3fd081110360c18ad888171ec4205cad50ab510261cc840786920f82202c18d080b07c40e04401958210061e0840088072b04201c34f08070f8c200c1d50803023406643ff87020ffe1c183ff95aa0ffe5b38a9887fb0fc44fe43dd87ba0f621fdc19707f702ac11643f9811a0fe604a838c87e72b041f9c37707e7032c1f9c09507810fc618983f187462b2a048c3eb01230714048c1cb01230744048c1cf0123158c048cac501231fc4048c7e901232b04048c0e90123156c048c55f01232d0c048cad5012327f4048c9ff01232b4c048c7af01230e8c048c09b01232b2c048c14f01230c4c048c3f3012314a4048c24901232b0c048c3f101232a14048c38301230f84048c34901230d3c048c3e301230d64048cabf01230334048c0cb01230894048c3230123197c048c09301230234048c08f0123019c048c199012328a4048c1d501232af4048cacd01230014048c877012323f4048c1d901231854048c64301231e04048c5bd012303e4048cadb012302441fcc08b0bfd0fc656183f186260fc656a83f195820fc607483f19532))) (q (q (ReplayFast.packedGroup 6 0x3de5058ad4817f02fc07bc0f715a507461c081d187060f6a0e2c1950371068e30081d88117022c0d1c08515b5043e3738ada820b1afc56d404b821e012e0828ad880933824024c80b1c1500d60258035809200d601a8400833f1df4561417b800a076207fc72f01ff067c56140f79eae03de23f8f5881d33df47bf4045808a2b0205fcf57017f0c147ac40979e9e025e2368f50808b011404bcad30abd020e3218abe808b0714022c30f008b072c022ca01008b2604022cacb008b0c2c022c311008b0c24022cb31008b38dc022c9fd008b021c022c0e9008b03fc022c189008b053c022c37d008b2d84022c121008b03dc022c097008b3d0c022c3eb008b3bbc022c3c3008b0ecc022cedf008b102c022c7f7008b1fb4022cde3008b0114041c50f02e101160e88045838a01167338045959a011675d8045829e01160e780459ee20116180804587b601161818045947a011652480459496011647980459ebe01161268045957a01160b9804588260116034804590c6011655f80458cbe01160a7804582e601161268045957a01165058045940e011668d80459b8a011602280838b32020e2c980838c86020e1fb80839586020e0f883b8808b350c022c14f008b3404022cce9008b3264022cc77008b006c022c233008b329c022c23b008b003c022ccbf008b332c022cce7008b33f4022cd17008b34bc022c1f5008b3544022c24d008b2e34022c273008b0044022c05d008b01a4022cabd008b072c022c1cf008b3d64022ca0b008b3d3c022ca07008b3a94022cd6b008b3674022cdd5008b3b4c022cf19008b3a34022cf83008b0b7c022c1c5008b3cbc022cf39008b0744022ce51008b3dac022c009008b3c8c022c17b008b3c1c022c083008b07c4022cc4d008b2b0c022cd83008b0f94022c295008b314c022c21d008b320c022c29f008b3294022c2b9008b3324022cce5008b33e4022cd13008b34ac022c2c7008b353c022cd69008b35fc022cd99008b36a4022c157008b02fc022c5bd008b18cc022c0450347161c0d1c77d03471de40d1cbb5034704e40d1cb7d0347041c0d1c11103472eec0d1c27103472b640d1c23503472e440d1c23d034709d40d1c07d03472ee40d1c221034709e40d1c231034709ec0d1c24103472fcc0d1cc3b03470a1c0d1cc5103470a340d1cc6703470a3c0d1cc7f034730e40d1c29d0347313c0d1cca30347318c0d1c2b7034731ec0d1ccc703470a6c0d1cce10347327c0d1ccf503470ad40d1cd0f0347330c0d1cd27034733740d1c2c3034733c40d1cd4d0347342c0d1cd650347348c0d1cd7b03470afc0d1cd950347352c0d1cda7034735840d1cdc1034735dc0d1cdd1034736440d1cde1034736940d1cdf7034736f40d1c00b0347373c0d1ce190347377c0d1cdf30347083c0d1ce17034738cc0d1ce4b0347398c0d1ce79034700040d1ce9703470fd40d1c1a3081f02ec207cd53081f316c207cd5d081f317c207cd73081f31e4207cd8d081f0a64207cda3081f3274207cdb9081f0a84207cdcd081f3304207cddd081f3364207cdef081f33b4207c20d081f341c207ce15081f347c207ce2f081f0af4207ce47081f3524207ce5f081f3564207ce75081f35bc207c2db081f3624207ce95081f3684207cea1081f36d4207cead081f372c207c365081f376c207cec5081f37ac207c355081f0824207cedd081f384c207ceeb081f38ac207cefb081f390c207ce5b081f39c4207c2cb081f3a4c207ce9f081f3aac207c367081f3b0c207c35d081f3b6c207cee7081f3bdc207cf03081f3c34207c363081f3c84207cf2b081f3cd4207cf3f081f3d1c207c211081f3d54207cf5d081f3d94207cf6f081f3ddc207cf7f081f3df4207c52b081f14e4207cabb081f08a4207c6e7081f1cec207cadb081f24640ec43f5814e03320abcac302af024c0abc62d02af06e40abc1990ef902fe55e80bf8b5202fe32180bf817e0fd2041cabd0107281c041c345010704cc041c09301070114041c5a90107190c041c08b0107020c0abc0bf02af2b6c0abc1d902af055c207c15110e9102e562856281ff1c7407fc71b01ff2b1407fc23701ff07ec13b40fb81fe03ee07d8ad8855f0abc56c437d95aa156a080c10106fb044c0ee430f861e0df2043c78b010d0ffe56183ff947e0ffe31a877c87e3260c4ff43ef80c205ca1f2cc3507cb189461b43a199a20e863598cd286db04844ff433186e60cc61bd81d4810f021c2b142238b3e2af20bec09302fb023c0becabf02fb2af40bec61d02fb16f4321409195322b52043c091010f072c043c1c5010f073c043cac5010f1fc4043c7e9010f2b04043c0e9010f102c043c14f010f088c043c3ff010f0dfc043c37b010f2b34043c08702fb01840bec08f02fb033c0bec17302fb029c0bec0af02fb0f040bec9fd02fb0e8c0bec9ff02fb220c0becacb02fb0f8c0be429785a20a5e57482d882fb048406ac0d5159504864c2812188422b4a06ac03d01ab060c06ac18701ab0b4406ac2a301ab0aac56c4089846a08f2043cac1010f0714043c381010f073c043cad5010f0e0c043ca99010f053c043c1cb010f0744043cabd010f0a5c043c0870111026e165809b9c52026e738809b9c86396a044c55f01132b4c044ca3d13fd021e0e88087838a021e560808786fe021e1c18087957a) (ReplayFast.packedGroup 6 0x39dc16d44679cea0b6a165ce730595118e73882ca859339bc16444619cda0b2222ec45d1c45080e1018e1088bb080c706400b9bf2002a22dcdf70015083e6fa820e88b337cc107420d9be20832228cdef041908266f58208840f114410342219bce081a101c221040511461108de8857f370415f444d9b7e0afa15ecdbd0579112e6dd82bc857736e415d44499b6e0aea150cdb50541111e6d982a08473111c11c42999b5e08e2110c2210531111e1108db0888b366c23144419b32118a21fcd9708cd10ee6ca84668873364c23444339b2211a2218cd8f08f9102e6c6847c8803100423f428f9b1211fa110c221051d10066c58221844235b21facd71044308846ab43eb8442356a0facd3103e90a36696828c876734ac14642879a520a1a1becd27050d09ee692827a86cf348c13d427986ce09e213acd1f04f10886110827486cf3484110c2211a090d966848221844233aa1b1ccef0443088466a436199b208861108cc086bf088466242b9994a0ae215bcca3056d0ad61af82b48483327c15a4221844209021afc22119410a7e641829e853b320414e42df98fe0a7214dc2df053508c663d829a8443088411842df98fa08861108c5e8437088463142178436085a14ac295042d08866278221844230e2044c22118790046008808884e33e0c16f421596f609c2108cb7d04e102fe1088430812f025c05f4211842210ca04bc215012d0d761ae843e86ab0d541be435d86ba11021aac35507650d761ae836286ab0d541af435d9e0611121aacf0107d50c9e1938446858f0b1c22442c385860fd2193c36106a90b1e163835c85870b0c193436186c23b12163c2c71d850b0e1618ec086c310041b242c7858e0d9a161c2c306c11006750844a858f3a7c22642c39d3a1002101cde504050afe22d8438857b117422842bb88c21162150c47708e508e623c8238853311c414ccdad08e90a3e6c3847a83eb07d421d428d858e11aa143c2c308dd09ee15f848084f30af42414275881609d668e82ba84833274150423198f20a6203ec07d04810886110828e80fb01f4118422184ea0a3203ec07d044109d6143827597e609d613d8275977209e2138c27504e309c45c8435986b2106e20d8aca8807282c201c46d15a90ce67c083399f060b7a19ac3490805033e3d780ce865f0ce4569425384a62afa18fc32f15a50bbe4dd82ee83f307e418f425d81ca0972192c335158903e61928ac4811703e404543ad875a2b3225fc7fd158912f63fd8ac485a30b44565401980322af225dc779158512de5298ad289671e0456144b18efe2b0a257c77b158512b65478ad48957001447644a990be2b32252c0091349128e00185fe83e720ac56541e383c616ea06fc1f301bd12864318acc893f2194566449d800e2562136ca9115a907be182826c80ef07bc03b427784ee2b1224dc4d315a512665288ad2892f16a455e44958b4a2af2065c0cb1581124e31f8abe819b033456042f785ee2b3217cc2f9159903260648ac08923191455f4017802e2af2246c1ef0bdd103e4148aca8397072c20741938326123639e8ac28913171c55f448795a6121e506848592ee0e6a208c9d90823276c56d440f835e103a100c201082100460088bba8817102c6a3448388163522240c40b1a9511fe6ce8da088fb36746d1447b9b3a367a23ccdc31b9111de6e18dca88eb370c6e3423984723762239c2391bb511c611c8dd68803100475443f587ea3b621f5c3eb1e150ece1d98f1e86fb0df47944097812e3d4a05fc0bf1eb503de07b8f6c88df102c6a6446b8816353a234cd9d1b49119e6ce8da688c736746d444619b86373222ecdc31b9d116e6e18dd088b308e46ee44518472377a226c4011d55112e2008eac88930fd476d444787ea3b72222c3eb1e1911061d98f20887f0df4795443b8816354221cc2391bc110d607b8f6e8037006c6654433812e3d52218c0bf1eb9003e0078ce6860b11fc182c30515a510be569842f919e2952216c44f085b114c0ee42ef937a0bbe4dc82ef85de05aa215c575085715bc56d442980ce10a621f816a884f0f0411440cf9582033e3d880cf87de033e03080cf8372033e10980ce884b26ec212c71b13f1108635184218d22078220dc8d9157d0cee4c1833a87ab2b041eac06907ab17a41ea440f81d60782139c9b9159908f604681d48477168c55e403380662b6211acac1046b02ac11ac08d019108ce0fd8233930608ce0908233830a04ca10bcc4d18a5003e007801b8476006e00d82178436085e12082178462085e110821780fa085e11e8217846a085e00882179776085e5db8217842e08ce55e8233807e2ed210bc01b042f086c10bc241042f08c410bc221042f01f410bc23d042f08d410bc011042f2eec10bcbb7042f2afc10bc5c71769006e00d8217843a085e6268c528037006c10bcca9042f0a7c10bcc77190500460088217842e08ce138823396fa08ce5bd823384e608ce5c6823395ce2e3a00dc233003731dc00d440b9a86102e0c48d448473102c11ccac50473375411cc2391ba5102e6ea840b8762374a200cea3080307e475243f595820fd676a83f587063b4a1f5cf0507d7001c78343b39e360ece0908f1886fb3c8c1bec0091e4903de7b580f789da3da204bcf4f012f025c07bcad301ef11947a840979e9e025e7a88097812e)) (q (ReplayFast.packedGroup 6 0x110e22185bb937a2b52246c665091b222424645b98e7e12ba2dbcad30b6b289c25b45b3828e05ca2d8c69b0b63205424e45af86122b622d6ce1d0b5b2cbc70d45ab9c1216ae1498e0a8327354c0c9c1931aa90e9e0b683a786560e9e0a381dc874b3b7c1d2cee1074b0e9c1d2c3a503a916a672885a9966a393a2bdc2110af715ec10a45a79c12169e4088e0a8b4b0b442d2cb2b05a50b7672882dd9c9e0b7617282dd85ba2b622d1ce1d0b470ab470d45a180d216862bc83768afb08442bec57d0429167e1e0859f872e167e57a80cc8b070dbc4ff40c78af2031e47c80c7818e2b321bac3750b070e140ea458195aa1606256858196da02422bfcd5f1aed15e647f8579958215e61bf8acc89ab08e426ace4509ab398426ac46709ab0d9426ace4109ab397426a457592da15c6513839a8adf05ec0ea456b8d8215aa170ce5105c30b84727404f809e079a1ccccd30733040466843919dbe0e46770839187220e661cc81d48ad71ae40f0456788e6159679c8565885a3cda2aec1950abb051c1154557934e155e4d983148aab12ec2aac0c30961154e15282d08aa314ec239447f959a11fe734847f88fe153e704854f8502382a2a5cd030a97053c68040ad94ca02b64d68300814302b4050c0a1033d15265618549945215260a884ba88ff384c23fc46708ff38ac23fce9508ff390c23fc47f0a93396c2a4c46d0a93118c2a4cef70a933a4c238454790ee2b6a18dc31b15811516561854587ee15160ec85458e7612ca125c3950497092c12c4297852e2b2a16ac2d50a8b0134167423f807a08fa297c9830a5d09a613482e68a873ce42a1cf370a87115c2a1c45515b115065da8541807e2eda29fce510a7f393c29fc53d0a7f20f429fc6110a7f186c0ec453d9ca214f6727853d8a4614f641b8ada8a773ce429dc3691e6d14be090852f930214be157852f85da2b2a086ccd3021b043466842af82660abe5878138854b0a94157440d82961032294c4910133028c04cc09903a9149662e85258166316a291ce510a47210c72742b19c3a0ac61588e1a8a4306dc290cb190371144e28981328a3f1a3c28fc6a106dd147606d851d81b212c2277c4ef13fd146e06e83068a3303ec55e4517861e145e185851793f2145e4c08aca8a2b260412240ed81da12ea206c05d02d90ebe4c183af82420ebe0f883af875e1036199840d8276103601b840c85af0b6416bcaf105ad144e160834084772af411dc23b0a272d6424b45119442067a285c3f70a1728a40cf450983e20ee2282c80909fd14064b9850192fa0782013cac1004f0234013c0cd004f009c0dc44ff812613fe0478222831f063c0df44fb94422b0a0d1c609034506861c581a183420c8a0f5cad303d723541bc405580aa07aa20bc41d082f105c0ee44f99e7213e64ee8f3689ef25b40f044f5807e13d62e282d289e72834279c977063113c601f82ce89df2ddc4fd44e785120b3a207c36f13f903ee56580fb91aa03ee56580fb901203ee4c080fb8b8a103a025c0fb0097012c0ee41bd837a0e6a272c03f0271138e14281d4838707c40e1405780ae075226fc61303b1137672884dd907a393a26bce2f09af38ac26bc47d09ad0f6643b83d889b723cc54d44d992da136650e839a89af391c26bce4309af397c26bce5b09af119c26ac46309ab3a5426ace9309ab11fc26ac47109ab3bdc23644d388422af2268c96d09a327fc268c1a5096d133e1db84a4899b0c3c266c3fd099b0c2c266c1c90941132e0498082891300f455e440f90fa103a22ec18908bb0d3422ecaf1027500fe01f845d89122af2218c8bf03b10d6e1ad843191a22b4a200cabf080317341e743f59c7639621f5ce3b1ca50d967078e208473383c71342218472088214cc29904410d8e6b78430851f35bc147427584ea356210dc21b1a0d0d866768d0686bf086c68642b599da3432120ccc319ad08c66618cdc840f08c4120420388ba080e1018207840e08e611c8279880209e61fa827987d609e613c829b86ca086e1b1807d86c201f61af807d856a01f610d829a8023004403e429580220a5210bc011042d1206008848088bb004422e42038022080a103c011040d08e600882388803004420043f580220fd21f5c01107d509e6008827886cb00441b2436380220d8a1b0c01106c10d7e008835e856b004415a429b80220a6a044c0110111086e008821a89931f9451d44c193ce2082241ca7314e108765398904842f085c10e4481842e319214ac295090102260448c6080fb01f4630448180fa319a10dc07d043510d621a8f76817f3d0405f44739e7e02fa1aec35d1e6911b62368f34864f0c9c239447f864e3baa235c46b1dd50006732800088d33994234447d9cc611a223dce331c9511e67188e4a88b738cc726400b80163862222c45b1c310afe22282be889b111422644418882113223bcd671afd11d66b38d8083eb34640fa400f801e33fa14fc00f19f9087610e829e81130224628407d80fa314210acb8d042908465c6821088df2e3c108435586aa3cca163c2c708dd11ce1638eec88e30b1c77342c385863b92237c2c31dd101f603e8c3a842f01f410b408980fa022221acf65086903de7b180f6817f3d1c05f40979e8a025a1aecefd06b911b677d835c864f3a64193446b9d2e0c9a000ce7b000111a673c800085b7) (ReplayFast.packedGroup 6 0x36e56080db83ee036e38d80db9412036e50380db88ca036e56680db9392036e56580db8cd2036e32f80db8cc6036e3d880db81b603ae03480eb8bd203ae2f280eb87aa03ae55e80eb8af203ae0e880eb811e03ae2e880eb89da03ae0dc80eb8a4203ae1cb80eb833203ae0cb80eb840a03ae56180eb81d603c615680f18d6e03c635a80f195b603c601e80f190ee03c600b80f1851603c624f80f1825627f2075cac101d72af4075c08f01d72b34075c65f01d7198c075c61d01d70fdc075c17901d700f4075c1fb01d7005c075c25b01d70a2c075c7c701d7151c24f40db9582036e0fb80db8302036e0bf80db8e36036e50480db940e036e23280db959a036e4e480db9596036e33480db8f62036e07580db8e12036e34780db8316036e06d80f1957a03c604780f1849a03c62e880f180c203c601e80f1884603c619680f1837203c62bc80f183a203c61bd80f1872e03c600b80f1958603c60cb80f1840a03c627680f1871a03c614580f1851203c625480f182f203c61fb80f1895e03c60eb80f1947a03c62a680f1885a27fa075cac101d707dc075c17f01d71c6c075ca0901d72814075ca0701d71194075cacd01d72724075c66901d7197c075c66301d71ec4075c6f101d72c5c075c30d01d703c4075c0f301d703ac0f1c6d703c7078c16bc08f05af018416bc24d05af0c9c16bc1b905af148416bc39705af074416bc19705af081416bcac305af086416bc2ad05af187416bc3f705af2b6c16bc17907b10ab61bd82ad871a0ab656182ad95960ab626b82ad895e0ab60eb82ad947a0ab62a682ad87860ab64ff82ad889e0ab621682ad807a0ab620b84e683c72b040f1c71b03c728240f1c46503c727240f1cacb03c7199c0f1c66903c7197c0f1c66303c72af40f1c50903c7125c0f1c4b303c712bc0f1c24303c728f40f1c3fb03c727fc0f1c42503c70c3c0f1c12903c717cc0f1cadb03c70cc40f1c5bd03c7078c156c495055b0ab416bc81705ad125e31684978c66125a2fbcad50bef27242fbcac10bef1ec42fbc16f0bef12b42fbc3010bef17cc2fbc1630bef23f42fbc4ed0bef0c4c2fbc3110bef0c242fbc4250bef1c6c2fbc9770bef25b42fbc3fd0bef071c2fbc1e10bef17dc2fcc3d50bf309342fccabd0bf31a3c2fcc7090bf317bc2fcc0f10bf303cc2fcc0eb0bf317e42fdc2270bf7090c2fdc23704b517e605385f9815e17e605985f9875e17e656185f987ee17e625785f9945217e60ec85f98346128a2fbc6d90bef17d42fbc68f0bef093455e45f587aa1c222f9c3e1168517c650f85f1917e0c8a2f7cb170e1117b61fb84ba8bd728242f5c465037d14462888ac287cf0f9c560427f958209fe334827f8cce09fe565827f86fe09fe185827f87c22d0a028cabd00a3018c028c03d00a309fc028c08f002d013e028804e806300c456a423f847e2b2a2edc465053d15fe679857f821a09020c5c18b0aff03640f0435d89620d760ac84b2865b07ec196c1f1065b0cb456143278af209320ebc30503af075c257429b88fa0a6e72f829b88ce0a6e74a829b9cb60a6e231829b9d260a6e193829b9cae0a6e230829b9d220a6e14d835d86ba15fe77c857f86a60b0a1c0cef307030d5479d42b7856e0e02149c2931579064e2258193857a064e6d581938866064e0c9857e8bb33a542ecc3270bb30e0c2ec45ab80de0eea2a7c5ab0a9f153c55e45d99dee11b22a0ccd30a8315ac66844d79586135e25984d796d212ba02bc08d00af025402b44d58d5a135635784d5876e0c5204cc6170131117e1bf837682f711940bdc45f09590266313809982f6026225ccad30973262c25cc8d507151206090848189720e2a016c173005b00b40b5447f8bb211fe2ed84d486bf17641afc5db09ad0b1e2ec82c78bb611fa14dc5db058d080e65f82038a82080a13cccbf04f3150413c41f58a8207d665f829a80fb32fc03ec54100f9003e00781f48023150400842958a820a52044c54101110ae62a082b9997e0d7a118ccbf0461085e10b82b888e3150424043278bb60c9a1aec5d906b9090665f824088db176423643558bb20d52235c5db08d50e0e2ed84708587176c161421b8a82086e65f821a84431504110ccbf04410e0665f8cc684e732fc664401b8036339203cc37f00f309cc0b7402d80f200b601681dc82df0e0c0b7c381095902d605a816f82de07622c1c1990b0706342c1c3950b072b0c2c1ca210b070fdc0cf4465880611962328ad2894f0c14253c4a7096d00c64dd8582802b05ac00ac171002b0054018c03115b1179e56985e7917e179e51482e2870f018c1c3c38706ed177e41d85df90662b6a1f5c76d079d054672881519082393a06bc15101af035c1f5c1d907d7242456d42c988c20b2616483eb8b520faa2eeca6707b50a7e049829f8ebe06da007c01b001f0a7c007cce9001f003c2eeccd10bbb2c4466942178a82085e63b82168b53399c2d4c5a91cd1176e75d85db86b23af22eccf2f0bb3110c796401b997e006a007cce3001d169e66985a78d7233422a7c54f0b4f169c565451b8d1e2af227fc09309ff146c27f413d827604f6578813c8baf288421745d5986a175604c8c368ba738242e9c28b1c15174604781b68b9f019c2e7c5cd0b9f2b2c2e7c5c30b9f2af42e7c08f0b9f173c2e8c5c30b772af42ddc27f002d)))) (q (q (q (ReplayFast.packedGroup 6 0x5a63d88169865a17aa0b3c03102cf2b040b3cad502cf03640b3ca0902cf281c0b3c40302cf23540b3c58302cf06e40b3c09302cf023c0b3cabd02cf17140b3c08302cf0fdc0b3c4191585059638d81659376059620883a282bf023c0afcabd02bf17a428240d98e360362076cac301db2884076c0ed0a21036606c815f8062057e56a815f8f62057e180815f91aa057e4c0815f94b2057e54e83a281b326ec56a40358a122b0a018cad5006326ec018cacb006300c401ac34f006b0d2401acac1006b19a401acad5006b1ec401ac03501b3057c06cc16f01b30cc406cc40301b3282406cc71b01b3023406cc0d902cb2b0c0b2c32502cb07ec0db415f8cd2057e018815f91b6057e565815f86ae057e1a4815f869e057e01a815f9582057e56a815f8f62057e0b3815f8806057e502815f9412057e0bf815f8e36057e030815f80ce057e0b4815f82ca057e55e815f959a057e2b1815f864a057e268815f9586057e18e815f8bea057e0f8815f831e057e0af818b8d2a062e09e818b83c2062e085818b8012062e20b818b8a2607720bfc66902ff00c40bfcacb02ff0d241f941678cd2059e018816791b6059e565816786ae059e59881678692059e1a78167806a059e560816795aa059e3d881678602059e0d081678716059e53281678242059e4bb8167863a059e0f081678e36059e4c1816782be059e2b18167864a059e561816783e2059e0b3817f8d1e05fe1268abc82cf0c740b3cac102cf17d40b3c37702cf032c0b3c08d02cf07540b3c05902cf0be40b3c2f702cf0b040b3c1670265057e034815f8e12057e030851a81e70b6c079c5d901e73a4c06dc46301b70b2c06dc5a91cad00d6560803595aa00d63d88035806a036e0b780db8662036e20180db9412036e046818a806b2b0401ac3c1006b2b5401ac7b1006b00d406dc3f301b7075406dc56301b713ac06dc71b01b7096c06dc24301b7057c11340d9832203660f881ba806319a4018c03101b32af406cc24d01b3036406dc71b01b72b5406dc66701b719a406dcacb01b709fc06dcacd01b717dc06dca0501b7272406dcac101b71ec406dc1d101b7036c079c3fd01e705fc079c1c709ed036e56a80db8f62036e56080db8cce036e13f80db959a036e4e480db83a2036e27680db8cd2036e56580db8bee036e23280db940a036e50480db81b2036e01880db957a036e04780db8e36036e0e580db954a036e1b480db838e036e0f080db835e036e0dc80db8332036e0e780db8ac6036e2af80db84b6036e06d80f3848603ca0e7c1970371072e56081cb95aa072e4e481cb9596072e04781cb8e36072e2fb81cb9412072e50281cb88ca072e0e581cf83c2073e00481cf838a073e0e781d7832e06e20e7cacb039f0cc40e7c36d039f0a5c0e7c03d039f0aa40e7c2d5039f0a240ee41cb8e36072e4b684ee81e70dec079c33101e70e34079c48f0a9900c606c803195aa00c633380318cd200c6565803184fe00c656680318bee00c601880f3959a03ce2f480f38e3603ce50280f3939203ce33380f3958203ce33480f38f6203ce0e780f38e1203ce0e580f381e6075e0f081d792da13ba0e7cacd039f17a40e7c71b039f28140e7c9c9039f2b2c0e7c7b1039f073c0ebc1e303af17cc0ebc1d7040b0784102c96d040b06bc4ff41e38e36078e50281e387fa078e0bf81e3833a078e52481e383c2078e26681e38b32078e2c98082839f28240e7c465039f1c6c0e7c7b1039f158c0e7c25b039f1da40e7c509158500c613f8031959a00c62f4803181b200c638d803195aa00c633380318cd200c656580318bee00c65048031940a00c65038031939200c62328031958200c63d88031839e00c601881e383c2078e0eb81e38be6078e1fe81e3899a078e0bf81e3838e078e2cc81e38b26078e52481e387b6078e47981e38106078e1fb81e39586078e0c6841883af28240ebca0703af11940ebc57903af07440ebc1c703af07340ebca6303af12a40ebc50903af16640ebc59303af2b0c0ebc3f703af27fc0ebca490105062e0cb81b880632b54018c96d006305fc018cad500631ec4018cac10063199c018c669006317cc018c1d1006313b4018c96d00631c6c018ca050063062c018c3f900630234018c0bd00630cc4018c5630063157c018c03103af096c0ebc9ff03af090c0ebc9d703af15340ebc48f03af2b0c0ebc0db03af0c940ebc1990451062e504818b88ca062e0dc818b8a42062e1a2818b8332062a0e7c71b039f199c0e7cac1039f19a40e7c7b1039f17bc0e7c709039f03cc0e7c1e1039f25b40e7c17f039f17cc0e7c1d1039f13b40e7c1d7039f06e40e7c199039d075e2f981d7817a075e2b181d784b6075e12181d78f2a089a0e7c1b7039f14840c5c1ff01b505fe189842481e7073c079c04501e307442f940db9586036e51380db92da036e25780db8c6a12da06cc71b01b32b5406cc66701b319a406ccacb01b309fc06ccacd01b317dc06cca0901b3281c06cc9c901b3119406ccac101b31ec406cc0db01b31b6406cc0d901e303ac078c0f301e32af4078c08f01e306e4078c52101e3066407840f38bd203ce347870881e32b0c078c7bd01e30fdc25940eb95aa03ae47985dc81b31b6406cc0d901d71c24075c5e901d72af4075c08f01d71744075c52101d72b0c075c1fb0649) (ReplayFast.packedGroup 6 0x12c21c2c189070b0614173437585fa05ca1b6ce3706db16b471a4325864a0db6569855e86d703bc251436983120da638d836980ce05aa0c5cac103170fcc0c5c37503170e140c5c08d0315037e1f080df81be16ba1aec5c506bb171c1aecacb06af107c0994355842605ca073c0e7157d0c9e18885ae864b2824192c55b15a90c8643f833a863b26044fc4317957e0c5e45f83178c46124205fc355017d006e00d8cfa84e7006c67c4217842e09ca189c57906270e2456a40e78cd2039e0738ac484971f2c125430d89a22b4a16bc71f08b90ab62f88ad2853f0dac562427f870e2b02128c08f09fd089e2018480843b1a8c27942058afa2af207fc0ff045500c671f80319c8200c60188e3683df243419040498a9e01260248acc83c700ac0f1c06b02d5075e23281d78a06075e2768300839f2b140e7c7bd097d072e333849283772b140ddc7cb097d06a62eb8ad2831f354c0c7c1991aa9062e2cf8ac082df0d740b7c317096500d6181803582c612b200ecad5003b26ec00ec01d006b1c6c01a4169880605a650481be806b2b5401ac7b1006b096c2b140319c6a00c62d68364803b05a400ec035003b00c400ec667003b19a400ec65f003b198c00ec7ed0039059e1cf80de82bf2b0c0afc3f7095d00e62ae81dc803b2b5400ec15f003b007401cca070073235401ccac100731ec401cc1bb00730e8c01cc98100732b3401cc37f0073019c01cc03902cf024c0b3c08f02cf2af40b3c55f02cf17140b3c68f02cf12dc0b3c4d102cf0cbc0b3c08302cf071c0b3c3f702cf05640b3c3db02cf07bc0b3c90302cf087451b4039958200e656a8039837600e6566803986fe0dda00ecad5003b1ec400ec1670601006655e801984ca006600b80198032007601c801d803a2b620b3c7b102cf2b040b3c16f02cf23540b3c24d02cf2af40b3c68f02cf1a840b3c167031714040c5c1e1031729640c5c1a50745059e0e383a282bf057c0b3c55f03d5057e56a815f9412057e502815f8806057e0c5815f9582057e0dc815f812a057e047815f957a057e2e2815f82be059e566816786fe059e033816782ce063e065818f831e0f020c5cac103172b540c5c18b035306ec0d4cacd03530dfc0d4c06703530fcc0c7c1fd031d06461268abc83172b040c5cad503171ec40c5c1910317062c0d4c97d035328140d4c49d035305bc0d4c80f0353093455e419195aa06462328191835206462568191860206463ca81918b421c220c5cad50317059c0c5c1bb1599059e3de81679586059e0f881678f7e059e56a81679582059e1bf816791aa059e4c08167884a059e18781678be6059e2628167871e059e0c58167896e059e0ac8167849a059e14f8166831723540c5c7b103170e8c0c5c4d1031726040c5c1eb03170c740c5c4250317281c0c5c709031709340c5c29f031704a40c5c1d903172af40c5c5c5031717840c5c0830317184c56d4169806a05a601881698cd205a632f816995aa05a63d88169826a05a60c881698fda05a60c5816982d2072e56681cb9376072e18081cb8606072e20181cb831e072e3de81cb9586072e0c681cb8f7a072e20c8ac2831704d40c5cad50317299c0c5c9bb0317063c0c5c18b159906ee4c081bb90fa10920c7cac1031f090c0c7c8d5031f0dfc0c7c165031f157c0c7cabd031f17140c7c067031f0ddc0c7c3a3031f26040c7c11f031f063c0ddc4b703771f6c0ddc7e3037713240ddc4d103dd064656a81918e3606463d8819184b6158a0c7c093031f020c0c7c76d031f12dc2af418b95aa062e4c0818b90fa10920bfce930bb105a60b48ad482cb2b040b2c37f07cd03663b684b6806b00c401ac669006b2b5401ac0d9006b100c01aca07006b282401ac165006b05fc01ac18b006b063c01ac7cb0069063e46a818f8a12063e561818f9442063e28e818f8a02063e122855e83172b040c5cad5031728240c5c40303171ec40c5c9af0317296c0c5c1d103170f6c0c5c8f30317056c0c5cacd03170f9c0c5cabd031714240c5cac303171f2c0c5c51f07d905fe560817f91aa05fe2c1817f8a1205fe561817f837205fe3e5817f944205fe1fb817f82ae05fe047816784a2020a0b2cac102cb2b540b2c0d902cb28240b2ca0702cb100c0b2c03102cb23540b2c7b102cb05940b3c9af02cf296c0b3c3db02cf059c0bfc58302ff06e40bfc09302ff023c0bfcabd02ff17140bfc08302ff0fdc0bfc5091585059e3d881679412059e201816782ce05fe3f6817f872a05fe19681be82cf056c0b3ca0902cf296c0b3c40302cf14240b3cac302cf27341f6416595aa05963d8816582ce059652e816582ca05fe5668169939205a647983da82cb2b540b2c16702cb00c40b2c0d902cb19a40b2c65f02cb198c0b2c16902cb2b540b2cac102cb23540b2c40302cb28140b2ca0902cb29740b2c37f02cb0f9c0b2cabd02cb17840b2c06902cb0ddc0b2c17f02cb05940c5c419158505960be816482ff0e540bfc19902ff06340bfcac302ff28840bfc17d02ff0f1c0bfc17f031707840c5c6b503172b6c0c5c9150317104455d417f8d7605fe0d7817f95b605fe48a83ec82d319a40b4cac102d30dfc0b4c3e702d323540b4c16902ff0e540bfc19902ff06340bfc51102ff2b0c0bfc49702ff28840bfc3c702ff03bc0bfc50102ff09142af41698e36)) (q (ReplayFast.packedGroup 6 0x13fc23945af856a16be1b385af8b2616be6b985af881616be15d85af88a216be2a785af891e16be2be85af841216be15085af851e16be2a585a586c209d22cfc12113f109b656a826d94ce09b6479826c8b3308e42ccce450b3300c42ccce5b0b33036c2ccce570b3314a42ccc4610b330e0c2ccc5790b333bdc2ccc2c30b333bcc24b44e3862a1b5224bcf43017d11fe0c4817280932b4c024c983080500c60248030856f138c15b4477892e176214dc49705350d7e024835f892e11fa163c49706bd080e24b82c6831f063c101c4e3040701241014279831e09e6271827883eb138c0fa407d89c601f215cc4e30571081e271820680170124005436580920d9211cc049047111ae24b846a8437138c10d4221831e08862718220888b01242224275831e09d2007c00f08ef063c23b4475831e11d600784748b27063c6ae457d8092384a2bcc4971d21006e00d8d12842f085c6704571803634522aac18f1abd154e0c78d628a9f012470a45498092385a294c4971d25147e24b8e94859b085c66f42c5859a0b16162801683f739840fd4425803a0a7a18dc55b0637158c18dc51f06372b5418dc9b90637183418dc603063714a418dc313063723cc18dc1d90637109418dc0e7063510963d7842585ce10960c484258abe109656984259412109645f84258bce1096212838a8a532b54294c7af0a531d7c256451f958a158a28ece2f0a3b116c247451b957a146e1448016891f125c247ce2f091f38ac247ce49091f397c247c467091f0004247c5d9091f0d7c247ce93091f0db424745139596144e71b8513856205fa282cacb0a0b0f44282c0e30a0b0384282c3cb0aa5015602a825887eb23241fb4277986a09de5828c3683f738fc079c49701e50616562818583f606160c2827685930fd41644503842e140e2718503831e140e0248503892e140e66f850399ea140e687850386fa140e6af85039aee140e2198503852a140e16f8503856e140e66d850399e2140e685850386ce140e6ae85039ae6140e20585038576140e22885039c2a140e6d585038a4a140e22385038022140e1048503840e140e70985038482140e715850386c2140e721850384ea140e7308503851e140e00085038532140e11c85039c7e03ce72e80f28a03065c280c0ab045106de2d181b7847a06da0bfc21702ff003c0bfc01b02ff063c0bfc04902ff125c0bfcd1302ff0ecc0bfcd6302ff35ec0bfc47502ff11340bfc44502ff33a40bfcce102ff33d40bfcd0f02ff0df40bfcd5f02ff35dc0bfc43f02ff112c0bfc45902ff385c0bfc47b02ff08c40bfccf102ff342c0bfc36702ff35740bfcd7302ff10e40bfc44902ff11440bfce1502ff38bc0bfce4702ff13dc0bfc44702ff08240bfce1302ff38ac0bfce4302ff39840bfc00102ff13fc0bfce2502ff16a40bfce3f02fd13de0c784f689ff085c27fc01b09ff003c27fc49709ff012427fc18f09ff11dc27fcd1309ff0ecc27fcd6309ff35ec27fc44d09ff111427fc47909ff33a427fcce109ff33d427fcd0f09ff0df427fcd5f09ff35dc27fc43f09ff112c27fc45909ff385c27fce2d09ff391c27fc46909ff08c427fccf109ff342c27fc36709ff357427fcd7309ff10e427fc44909ff114427fce1509ff38a427fce4309ff398427fc46709ff176427fce9309ff118c27fce5d09ff38fc27fce2509ff384c27fc20909ff111c27bc40b09ef0d8c27bcd8309ef09d427bc10d082709041b042738b4a2b2a007c01b001f152c007401b842e006e00d827399be09ce1398413821a2b0a139c21704e7006c139ccdf04e709cc209c3a119d1012602484139596104e2a7841388262b32007cd13001d12165698485940a12121d5cac507571e9c1d544f38d9e13ce01f82ae89cf1c7c1744401957e1006569840191aa100625b84018eda100210bc21709c7326c271c0e719310a7614a829d85be0a7614e84e398ea138e292801080470104011c02309c7138c00b44d7957e135e0ec84d787ee135e45d83ce8827104c26bc5d3157902962d180a5854e029605281d489a3052c268c14309a30a9417e41ef9dbe07be0f78ee0899b0dfc1bb4287850e13362a58d0a87030e0c1c0c2c307033bdc1c044c9838e0782262c667098b233412a423d812a08f2258cac10963019c0c5449d90fa12764dc89f88527204414942cb831a10620bfce5b02ff395c0bfc2db02ff0b2c0bf44979d1a125e1878e8a879304841e4c41f093104d620f83c882632b0c098ca29026304d4098c1310bd912562a484958aaa07621e4c885159502b656a80ad879202b65bc830080e302b456a405b80e2016e0b5805b80b600aa247ce25091f118c247ce451cb512061898481926a120618785f288bb12242dd44258a5e2b0a208cabf08232b4c208c8bf08231244208c15905c5100e5698403919e0e2a1fdcad307f725d42b8426981ce09a60c4826887f30eec09e435786460d5e182835687cf06241f3c18509790e4e184839387260f821ecc0b904490e26569838994420c8a1abcac306af14a40f3425f807a0d5a080c3890201090e12f82438312090e121825a84c3039c130c261097d072e55f81cb919e072a1eaca29096d059e053816781c2059a1e3c5c7078f181c012439f8c020142189c31315810e3655f838d87ee12421c4c0090ad50e1e1dd83878202) (ReplayFast.packedGroup 6 0xe71b80039596000e09080039586000e55f80038bce000e0a980038ac6000e6f180038ab6000e7b880039ebe000e56a800384e2000e0748003886a000e1a980038bda000e3d880038f4e000e29280039a36000e6d5800398ee000e7a180039dde000e1f280039b06000e6b5800399d2000e04980038bde000e25e80038ed6000e6698003885e000e1898003828a000e479800383b2000e0d1800380060a8e05482a3957a0a8e23782a3807a0a8e03082a3849a0a8e06482a3802e0a8e07182a381c20a8e1e882a387960a8e05882a3850a0a8e16882a3989a0a8e0ea82a3854602fa217cdab085f360c217cd6b085f152c217cce9085f31dc217c525085f11c4217c2df085f0adc217ccd3085f336c217ccf1085f342c217c367085f164c217cd73085f102c217c447085f0824217c57d085f2b54217cacd085f26e4217c01b085f0ecc217c553085f35ec217c43b085f112c217c217085f33d4217cd0f085f0df4217c555085f35dc217c433085f1124217c20f085f1524217c451085f153c217ce2f085f391c217cac3085f179c217c00f085f1104217c00b085f116c217cf71085f3d7c217c271085f03a4217c435085f0d4c217cf43085f0f94217c093085f0244217c4ed085f1574217c3eb085f2af4217c061085f00f4217c51b085f31342b343eb9cce0fae56683eb9e860fae0d183eb89ba0fae0bc83eb891e0fae21783dc82ef024c0bbc06702ef01440bbc59f02ef2d4c0bbc3eb0979054e0bb81538292054e232815395a6054e55f8153919e054e33381539586054e2ad815395aa054e2f681538126054e24681538312054e38d815385de054e0dc815389ae054e1eb8153878a054e063815387b6054e2fa815380ce054e0308153959a054e55e815390fe054e5a981538c02054e0a9893c8beb05cc2fac21301a1135e56184d7957e135e24684d782ee135e23284d78312135e2ad84d795aa135e17784d78e2e135e39084d78292135e56984d7919e135e33384d78126135e54284d787ae135e1e284d7819e135e1bb84d7957a135e03384d796a6135e30084d7959a135e1e784d789ae17d643f85f58c3217d2246c177091b024c246cad3091b156c246cad5091b2b0c246c149091b2afc246c8cf091b199c246c5db091b099c246c27b091b12f4246ca81091b2a14246c7c9091b1f1c246c3d7091b0f14246c24d091b0ddc246cabd091b01a4246c067091b2d4c246c601091b2b34246c3cf091b135c246c48d0bef21fc2fac61d0beb177c1f4442f88e610be4f68f3882ef2b4c0bbcac302ef2afc0bbc42f02ef28a40bbc09302ef156c0bbcad502ef0f5c0bbc0c702ef2b4c0bbc8cf02ef199c0bbc5f502ef2b340bbc9b902ef21fc0bbc09102ef24f40bbc3c502ef05dc2fbc24d0bef068c55e45f587ae17d604985f580ce17d61e283768be309f4167407580ea393a2f7c3b10bdf098c25e42278312089e11381328bdb018c55f45678a06159a2f5ccf10bd7102c2f5cd0b0bd317746b9447f80c211fa1ddc43d077710dc1dd4483852a120e16f8483856e120e66d848399e2120e6858483856a120e68184838482120e3ce8483840e120e62e801086370c6c2cc426f8fb609be137848389061f822d2cac50b4b1f2c25f445d8a0611ca18dc2990637090418dc5a5051d0a7e63b82de84ff118c294406384fe018e3aa80638abe018e3038063957a018e18d8063959a018e031829f81260a7e0f5845c84ff09fc14fc607053f2af414fc31b053f2b3414fc063053f024c2f4427f8c0e09fe55e827f863609fe566827f80c609fe049827f8b3e09fe2f5827f853e09fa2f5c0930bd70c6c2f5cacd0bd7181c2f5cabd0bd7018c2f5c55f0bd72b4c2f5cad50bd728242f5c1eb08bb1174565429f958a0a7e134829f853e10a22cfc0e70b3d17a6072845e8b3f0dfc1bb442594ca0e721b6c42515890d7e1af8ac4867f27c479c42b999e207ea09ac1350b3d0ace61a82b3813230da13dc36d1589055619f8ac482a705dc26b40219c5e008672380219c56008672180219cc200862348021891e008607980219c9e008671f80218042054e0528e24817f0b3405fccf5017f15c405fc295017f0b7c05fc2b7017f336c05fccf1017f344405fc28d017f154c05fcd7b017f10ec05fc287017f155405fcd77017f10cc05fc2bd017f116405fc549017f0ae405fc1f5017f09ec05fc593017f35cc05fc40b017f0aec05fc451017f153c05fce2f017f391c05fc447017f082405fc57d017f38ac05fce43017f398405fc467017f147c05fc00f017f0afc05fc445017f11ec05fc469017f09d405fc28f017f0a6405fc155017f08e405fc031017f397405fc463017f14a405fc383017f3bdc05fc0bf02a73bcc0a9c2c302a715e40a9c2c902a70d940a9c18f02a738740a9ce1b02a70acc0a945e58472179672285e58062179673085e48a172b0c285c50b03b1179600080f28bc302e4114451d88a2153a1b6c66705cd0d7e38c835f958a0d7e00e82e683f733a40fdcd0b03f70d9c0fdc59303f735cc0fdc43903f713dc0fdc44903f7111c0fdc45103f708240fdc54f03f715f428e415586be055611c815586da055672281fa82a7340c0a9cd0102a705540a945dd86ce164a2eccad50bb3297c05645d7986a175e3138c3682a7054c56c45d3872e174e58380c88b77))) (q (q (ReplayFast.packedGroup 6 0x174c083c377020f02bc083c0a7020f038c083c115020f11cc083c503020f05fc083ccd3020f3344083c107054d045656581159e72045679b81158a860456293811588a6045601b81158aba04560ee8115882e17c2064c5ed01932afc064cad301932b0c064c0c9022b288408ac7cb022b0e2408ac465022b176c08ac157022b099c25e40c98ab6032656a80c98f4e03266d580c99b0603262f680c99ad603263d880c99a3603262a580c9803603261d980c98aa603266bd80c98876032622580c999d2032663b80c98a4a032623880c985be032615b80c9842e032667a80c99a1e03261be80c98aaa03266bb80c98866032622480c9841e03262a480c99e8603260a980c99dde032656180c9957e03261f280c995a6032613880c99ee203267af80c98126032607480c98ac603261a980c9886a03266f180c988a203262a780c99c5e032615180c988ca03260a480c9940a032654080c9837203261ef80c9861a03260cc80c9989a032600880c9840e032611880c999e2032668580c986ce03262c980c99ae6032620580c9888e032610480c98afa032671580c99c9203260648115959a04567338115824a045671b81158636045672181158c5a045633181158cbe04563f4811582ae045673081158966045651e811588ce045627781158a3e045608a83c386e60f0e0a883c38a7a0dd635b81e086e738ac1b9c00f06e711041b9c01b06e70ecc1b9c55306e735ec1b9c43b06e7112c1b9c00b06e738bc1b9c45b06e73d0c1b9c48f06e716641b9c47306e70a641b9c53b06e70a3c1b9c5a706e7104c13a431b95960c6e2b1831b81aa12f2092c981093903566d580d58bda03566b580d59a3603562a580d5803603561d980d58aa603566bd80d58876035622580d599d2035663b80d58a4a035623880d585be035615b80d5842e035667a80d59a1e03561be80d58aaa03566bb80d58866035622480d5841e03562a480d58ac603566f180d588a203562a780d59c5e03561f280d5989a035600880d5840e035611880d599e2035668580d586ce03562c980d59ae6035620580d5888e035610480d58afa035671580d59c9203560cb80d586a6035604980d59c6e035672180d59cc2035623380d58a3e035609280d5896e035609080d5855203561e780d596a6035601f80d5957a035605580d580c2035607080d587a203561e580d58ba6035600b80d5815e035605880d58426035614280d582e6035606a81d4855338ac154c00f05531104154c01b05530ecc154c553055335ec154c43b0553112c154c00b055338bc154c45b05530fdc154c76905531374154ccd30553123c18d41259b5604962a58125803604961d981258aa604966bd81258876049622581258a4a0496238812585be049615b8125842e049667a81259a1e04961be81258aaa04966bb8125886604962248125841e04962a4812588a204962a781259c5e04961f28125989a04960088125840e0496118812599e20496685812586ce04962c981259ae604962058125888e049610481258afa049671581259c920496007812588820496005812588b6049604981258eda04963b58125879e0496669812596a6049601f81258a06049655e812588e6048e03081238a361592064c55b01932b54064c7a7019336ac064cd83019317b4064cd6b01931ec4064cd1b0193152c064c01b01930ecc064c553019335ec064c43b0193112c064cce9019331dc064c525019311c4064c2df01930adc064c217019333d4064cd0f01930df4064c555019335dc064c43301931124064c20f01931524064c1530193158c064cde301931144064c54f019338bc064cac301932afc064c3e501930a8c064c46501933134064c0110193081c064c231019333c4064cd0b01930d9c064c593019335cc064c40b0193111c064c209019315f4064ce2b01933924064c09301930f7c064c1b90193176c064c00f01931104064c00b0193116c064cf7101933d7c064cad3019309c4064c0e9019310d4064c35301933d0c064ceef0193019c064c37f01930cac064c0c902470ddc091c0af0247084c091c16d024705cc091c43d0247060c091c1250247048c154c56505530774154c399055311cc154c5050553140c154c981055338d4154c177096d0a8e2f682a39ad60a8e00782a39b060a8e2ad82a395aa0a8e3d382a39b560a8e22082a38f620a8e68d82a38a960a8e00d82a387660a8e2a982a39af60a8e21d82a388960a8e00582a399d20a8e63b82a38a4a0a8e23882a385be0a8e15b82a3842e0a8e67a82a39a1e0a8e1be82a38aaa0a8e6bb82a388660a8e22482a3841e0a8e2a482a382a60a8e2b182a39bc60a8e22882a38a9e0a8e71782a388b60a8e7b882a39ebe0a8e13882a381d20a8e21a82a386a60a8e77782a395860a8e55f82a387ca0a8e04982a387160a8e19182a386f20a8e2f382a382420a8e56582a382ee0a8e56682a393720a8e00182a381ce0a8e62682a380220a8e10382a384620a8e67882a39a160a8e1b382a38b260a8e6b982a388160a8e22382a384120a8e2be82a381560a8e0d182a391e60a8e1f5809081572b2c055cabd015700f4055c06101570934055c5d30157146c055c3c301570efc055c37301570dec055c0af015702ac151c0a705470b44151c1d505470aa4151c0d506e9000e7338003959a) (ReplayFast.packedGroup 6 0x2fe6bd80bf887602fe22580bf801602fe67480bf8a4a02fe23880bf85be02fe15b80bf842e02fe67a80bf9a1e02fe1be80bf8aaa02fe6bb80bf886602fe22480bf841e02fe2a480bf88a202fe2a780bf9c5e02fe22d80bf9e8602fe56980bf871602fe1bc80bf93de02fe4bb80bf9c6e02fe79c80bf9c8e02fe23980bf989a02fe00880bf8a0602fe10380bf8a8202fe11880bf82a20ae2054cf43015335ac054c06701530dfc054c5d3015305cc054c3770153084c054c20b01530f2c054c1b901533134054c46501530de40834003957e000e56180038192000e31c8003800602a63e580a9897a158a001cad300072afc001c0c900072354001ce370007156c001cad500071e9c001cdab0007360c001c5ed000735ac001c7b10007346c001c54b0007006c001c3b30007154c001cd7b000710ec001c44b000733a4001cc7700071494001c47100070b7c001c2b70007085c001ccf50007343c001c37d00071554001cd77000710cc001c4490007083c001c54900072b0c001c3e500073134001c0110007081c001c231000733c4001cd0b00070d9c001c593000735cc001c40b0007111c001c20d0007153c001ce2f0007391c001c639000717bc001c15300070d64001c63100073d0c001ceef000709c4001cf7100073d7c001c093000703a4001c56300070d4c001c4350007378c001c4bd00070824001c7c900071f1c001c57d000738ac001ce4300073984001c10700072b34001ce67000726e4001c4670007147c001c00301531194054ca0501532924054ca3f015306e4054c373015313bc054c9f901530664054c52301530544054c881015321dc054c4af01532b6c054c1af06e9000e5698003957e000e064800391aa000e71b80038ab6000e56a80038f4e000e6d580039b06000e2f680039ad6000e3d880039a36000e2a580038036000e1d980038aa6000e6bd80038876000e225800399d2000e63b80038a4a000e238800385be000e15b8003842e000e67a80039a1e000e1be80038aaa000e6bb80038866000e2248003841e000e2a480039586000e1f28003989a000e0088003840e000e118800399e2000e685800386ce000e2c980039ae6000e2058003888e000e10680038a9e000e71780039c8e000e0a980038ac6000e6f180038412000e2be80039c56000e72180039cc2000e04980039dde000e7a1800386b2000e31c80038bde000e7b880039ebe000e138800381d2000e21a8003820e000e733800388ce000e28f8003959a000e25e800386a6000e00780038882000e005800388f6000e5658003917e000e0a080038636000e3b58003800602a615180a999a602a627780a987be02a628180a988e602a679b80a98aca02a622a80a9800e02a620e80a986e602a626e80a983b202a60d180a9815202fe05580bf88de02fe07180bf81c202fa18dcad30637235418dce37063736ac18dc54b0637006c18dc3b30637154c18dcd7b063710ec18dc44b0637149418dc47106370b7c18dc2b70637085c18dccf50637343c18dc37d0637155418dcd77063710cc18dc4490637083c18dc54906370f9418dcc4d0637004418dc207063708c418dccf10637342c18dc3670637164c18dcd730637102c18dc4470637083418dc54f063738bc18dce470637082418dc57d063738ac18dce430637398418dc4670637147c18dc00f0637110418dc00b063711ec18dcacb063722fc18dcf430637024c18dc39b0637121418dc96d06370dcc18dc1510637137418dc5410637078418dc1a30637140c18dc1f706372af418dc4730637159418dc03d0637018428d42a395a60a8e55f82a381920a8e46a82a39c6e0a8e2ad82a395aa0a8e3d382a39b560a8e6c182a38bda0a8e6b582a38f620a8e68d82a38a960a8e00d82a387660a8e2a982a39af60a8e21d82a388960a8e67482a398ee0a8e29282a388e20a8e16f82a3856e0a8e10b82a399ea0a8e68782a386fa0a8e2aa82a39aee0a8e21982a388920a8e10782a38a920a8e56182a387ca0a8e62682a380220a8e10382a384620a8e67882a39a160a8e1b382a38b260a8e6b982a388160a8e22382a3841a0a8e2a782a39c5e0a8e72382a382a60a8e2b182a39bc60a8e10482a38afa0a8e71582a39c860a8e73082a381260a8e77782a39e860a8e1ac82a38c720a8e2f782a39ee20a8e7af82a384e20a8e07482a3886a0a8e08382a39cce0a8e23382a38a3e0a8e56682a393720a8e25e82a386a60a8e00782a388820a8e00582a388f60a8e56582a3917e0a8e3b582a380060a8e66982a389de0a8e4fc82a384820a8e28182a3861e0a8e1b082a388e60a8e13a82a39e6e0a8e14782a38a4e0a8e22982a3889e0a8e14c82a38aba0a8e0ee82a38b320a8e20b82a380de0a8e26e82a3859e0a8e0d18488820f158c083cde3020f0d4c083ce37020f36ac083cd1b020f152c083c01b020f0ecc083c553020f35ec083c43b020f112c083cce9020f31dc083c525020f11c4083c2df020f0adc083c217020f33d4083cd0f020f0df4083c555020f35dc083c433020f1124083c20f020f1524083c011020f081c083c231020f33c4083cd0b020f0d9c083c593020f35cc083c40b020f111c083c20d020f153c083ce2f020f391c083c00f020f1104083c00b020f11ec083cacb020f019c083c37f020f0c2c083c32b020f)) (q (ReplayFast.packedGroup 6 0x28605081418c72050617385628143000c050cac3014302840a0c32d0283176c1c440a195a602862ad80a195aa02860a980a18006028656180a185d202867a180a19dde028655f80a187ca02866c180a184e202867b880a19ebe02862f680a19ad6028600780a199d2028604980a181d202862b180a186a6028621a80a19bc6028617380a186da028612d80a18cc6028632f80a19a3602863de80a18f8e028663b80a1989a02866d580a1853a028629280a18a96028622080a1856e028600880a18036028622280a1842e028610380a18766028667a80a1846202862a980a19a1e028667880a19af602861be80a19a16028621d80a18aaa02861b380a1889602866bb80a18b26028622c80a1886602866b980a18a92028622480a18816028622880a1888e02862a780a18412028671780a18afa028622d80a19c56028672480a1814205062328141829205065028141837205061ef8141833205060648141959a05067338141937205060928141861a050656581419c6e050672181419cc2050623381418a3e05061b9814182a2050626e81418a7a05062a0814183c2050628181418d6e0506239814182be05062b281419452050620e8141834602aa064c0670b3d028656180a195a602862ad80a195aa028600180a182a602862b180a184b602863de80a18762028655f80a186da028668d80a19bc6028617480a19dde02862f680a1812602861c580a1864602861bc80a18bce028609080a18ed6028656580a19c6e028605580a182ee02860d180a1959a0286479842e80072afc001cad300072b0c001c55b00072b54001c5ed0007024c001c00301430624050c7e701430bbc050c0c901432884050c0a1028312140a0c175028318c40a0c141054722fc151c0ed05471444151c1d905470dbc151c19905472974151c3ed054706e4151c15b054711940484175831205d617781758fce05d63d8817595a605d60498175871205d6122817588ca05d60a48175950a05d653b817593ee05d64f78175837205d61f681758b0605d60ba82a387d2066e1aa85d28193156c064cad501931e9c064cdab0193360c064c5ed019335ac064c7b10193346c064c54b0193006c064c3b30193154c064cd7b019310ec064c44b019333a4064cc7701931494064c47101930b7c064c2b70193085c064ccf50193343c064c37d01931554064cd77019310cc064c4490193083c064c5490193000c064c7f30193378c064c4510193153c064ce2f01930624064c2ef01933d0c064c15301933bbc064cac301932afc064c3e501932b4c064c27101933dc4064cf5f0193024c064c0e901930d4c064c435019303240cdc8d5033722fc0cdc359033731340cdce37033700440cdce470337081c0cdc231033733c40cdcd0b03370d9c0cdc593033735cc0cdc40b0337111c0cdc209033715f40cdce2b0337390c0cdce610337048c0cdcacd0337399c0cdc4670337147c0cdc1af0337068c0cdc4dd03370dcc0cdc977033728140cd41af959606be0c481af8a9606be68d81af9e8606be55e81af807a06be03081af88fe06be28d81af8b6606be17e81af8aca06be28984728337399c0cdcacd03372b540cdc1a3033713740cdc8f303370dcc0cdc09103370c640cdc19b035f05e40d7c5950951048e0338123820e048e2e98123841605ca064c55b01933dc4064cf5f01932b4c064cad5019309c4064c0e9019310d4064c15301930d4c064c7a7019336ac064cd83019317b4064cd6b01931ec4064cd1b0193152c064cce9019331dc064c525019311c4064c2df01930adc064c217019333d4064cd0f01930df4064c555019335dc064c43301931124064c00301931fcc064cde301931144064c54f01930624064c2ef01931f9c064c7f10193006c064c3b30193154c064cd7b019310ec064c44b0193083c064c54901933bbc064cac301932afc064c3e50193024c064c0a901932b34064ce67019302fc064c46501930524064ca05019306e4064c3df01930664064cc4d01930044064c207019308c4064ccf10193342c064c3670193164c064cd730193102c064c44701930824064c57d01930324091c981024721f4091c3d502472804091c123035f03ec0d7cabd02df01840b7c47f02df084c2e9412395a6048e4c081239c5e048e71581239c92048e6c181239586048e67481238126048e2d681239c4a048e72281239cc2048e23381238a3e048e1b9812382a2048e26e8123865e048e0b7812387ee048e0d181238d72048e1e78123957a048e01f812380c2048e1628138819336ac064cd830193152c064c01b01930ecc064c553019335ec064c43b0193112c064c525019311c4064c2df01930adc064c217019333d4064cd0f01930df4064c555019335dc064c43301931124064c20f01931524064c4510193153c064ce2f01932b0c064c3e501933134064c0110193081c064c231019333c4064cd0b01930d9c064c593019335cc064c40b0193111c064c209019315f4064ce2b01933924064c00f01931104064c00b0193116c064cf430193024c064cacb019338dc064ce4301933984064c4670193147c064c37301930544064c4dd01931504064c3f70193142c064c50301930f3c064c601019311cc064c03f0193048c55e40bf801e02fe6d580bf888202fe2a580bf803602fe1d980bf8aa6) (ReplayFast.packedGroup 6 0xc0cbcad3032f024c0cbc1fb032f2b340cbc9b9032f0cec0cbc30f032f1c7c0cbc125032f38dc0cbcacb032f260c0cbc4ef032f399c0cbcabf032f018c0cbcf43032f0d4c0cbcb43032f3bbc0cbc38b032f0d1c0cbc3d5032f11940cbca05032f06e40cbc197073f084c1cfcabd073f2d4c1cfc1a3073f00141cfc4dd073f397c1cfc467073f0db41cfc473073f11dc1cfc529073f118c1cfce5b073f390c1cfce29073f168c1cfc33106eb0cd41f0436d9e6e0db629d836d93a20db634584e284270184109c3970427084c1b6c12702e50d7e020826686ab024c211433f95aa0cfe562833f8f620d7a197c55b065f2b5407ccabf01f32b4c07cc8cf01f32b1407cc66701f3000c07cc06301f3024c07cc98301f31c7c07cc38b01f312dc07cc0f9065f12f4197c465065f2a04197c521065f2b0c197c76d065f0cbc19fc32115990cbe2e783ce86372b4c18dc00306372afc18dcac50637018c18dc0930637156c18dcad506371e9c18dc98306371c7c18dc25b06370b9c18dc7bd063718e418dcac306370e2c186c4650a410b1600d82c587660b162a982c59af60b1600782c588760b1615f82c5888a0b1616682c588e20b1616f82c5856e0b1666d82c599ee0b1668782c586fa0b162aa82c59aee0b1621982c588920b1622882c58a9e0b1671782c588b60b1667882c59a160b161b382c58b260b166b982c588160b1622382c584120b162be82c59c560b1624782c59c920b162f282c585320b1614782c584ea0b161b082c584820b1610382c580220b1661a82c5986e0b1631482c58c5614f2043c08709490ae652d82b9934e0242151c7a70bb10a7e276829f89fa0c02116c0af045b052c1164267957a099e148801683f7019c266417785fa05de0bb81dc82f325fc0bcc9c50b6105de274822a8137026c294417588ce05d616d81758b52396a05acac5016b039c05ac2eb016b2dac25e40a985be02a605480b588e202d661b80b58bae02d605a8c5c82df01445654003800605be56285628007157c001415780ce055e139815786560ea20a9ccd302a70404668414989d6109a0a0c2df056d035656980d592e616d2064c56306d9000e04980038bda000e211800281530a5414f40a1958602863e580a195a6028651080a18c7202860ab80a188ca0e22001cabf00072b0c001c003014302a4050c63901430284064c1bb0ac502866c180a18bda02866b580a18142032638d80c99a36032656980c98ab6032655f80c98152032631c80c99586032600180c982a603262b180c9839e03262a580c9803603261d980c98aa603266bd80c98876032625f80c9876203266f180c99ee203267af80c984e2032607480c9886a03261a980c9989a03261ac80c9917e032646a80c99e86032677780c987ca032604980c998ee032608380d4815317b4054c00301532afc054cad301532b0c054c0a901932884064c7cb01930e24064c4650193176c064c1570193099c25f40a98152032656680c98bda032604980c99ad603262ad80c9958603266c180c9957e03260a980c99dde032600180c98142032656a80c98312032617780c98ac603261a980c99ee203267af80c995a6032613880c981d2032621a80c98282032623280c98372032606481499302052643e814987aa05260a4816f828a2af20a4cacd02932b540a4c1a3029320240a4c8f30293127c0a4c17907b5051638d816e8193360c064c5ed019335ac064c0a101931c6c064cd1b019333a4064cac301932afc064c3e50193156c064c15301933bbc064c00301932b54064c18901930bbc064c56301930d4c064cf7101933d7c064cad3019309c4064c0e9019310d4064c14101931194064cc4d01930a54064cc7701930b7c064c2b70193085c064ccf5019315c4064c3b30193154c064cd7b019310ec064c0a901932b34064c093019306e4064c1990193378c064c0c9028b18b40a2c7ed028b067c0a2ca29028b03540a2c0eb028b068c0a2cabd028b01840a2c47f028b087c2e940d58e36035668d80d599d2035614a80d585be035615b80d5842e035667a80d58ae203561d980d58aa603566bd80d5801e035615f80d5888a035673380d5959a035656a80d58312035617780d59e86035604980d59b56035629280d58a96035622580d58022035668780d588b2035610380d586fa03562a480d5846203560d780d58aaa035667880d5834603566bb80d591e6035626e80d587b603560fd80d582f2035623980d5867e0f72064cacb019302a4064ce6701932b34064c5ed01930284064c71b019335ac064c55b01932b0c064cd8301932afc064c15301933bbc064c00301932b54064c18901930bbc064c56301930d4c064cf7101933d7c064c271019303a4064c43501930504064c4650193024c064c1b901930524064cf430193073c064c4bf0193065406a40a98bda02a605080a98e3602a62ad80a9958602a66c180a9957e02a60a980a99dde02a600180a9831202a67b880a99ebe02a613880a981d202a621a80a9812602a62b180a987ca02a605480c98192073a0a0cde302831c6c0a0cd1b02830f940a0cad502830de40a0c5e7028301e40a0c301028312b40a0cacb028305140a0c163028331dc0a0c1d90283068c0a0c39f02832af40a0cacd0283399c0a0c24d028302fc0a0c0e7039d028600180a1957e))))) (q (q (q (ReplayFast.packedGroup 6 0x11c4050c2df01430adc050c2170143336c050ccf70143343c050c37d01431554050cd77014310fc050c44b01431164050c549014311ec050ce69014333c4050cd0b01430d9c050c593014335cc050c43901431124050c4510143153c050ce2f0143391c050c46901432b34050c40b0143140c050c44701431754050c20901430b84050ce5f0405024e30f84de8033159400cc1f70a75000e2b180038abe000e0018019958a006638f8019957e006603180198032024e5628093812602860508155897a05563e5815588462b0a050cabf0143018c050c00301432b4c050cac501430064050c983014103e656280f98f4e0552050c6390143024c050c49901430c340504021843e36aa00cc55f00330d1c00ccf5f00332b4c00cc0190043039c010cc77004309c4010c0e90043000c010cabf00432b14010cde30043018c010cd6b0043003c010c09300431c7c010c983004302d4010c2eb004317bc010c4bd004336ac010c7b100431494010c0f90043346c010c47100433bbc010c54b00430b7c010c55b00430d4c010c3d100430f2c010c01b00430adc010cc4d00433dc4010cf4300430ecc010c217004310d4010c553004335ec010c44d00431114010c021038b2af40e2cb53038b07140eecac303bb360c0eec3a103bb0f940eec40103bb10ec0eeccdb03bb00440eecacb03bb38dc0eec44b03bb33dc0eec20703bb11640eecd0f03bb09040eec54903bb0df40eeccf303bb11ec0eec55503bb342c0eecd7703bb0d9c0eec43303bb164c0eec44903bb35cc0eec45103bb102c0eec54f03bb111c0eece2f03bb08240eece4703bb15f40eece2b03bb390c0eece6103bb00040eec03903bb11cc0eec5e503bb03cc0eec29903bb38fc0eec28f03bb38940eec27503bb0ac40eec21b03bb08440eec58903bb163c0eec58d03bb1b540eec76b03bb155c0eec48503bb0e6c0eec3f103bb0c540eec46503bb2a140eec34503bb00240eec1c903bb0f7c0eec12f03bb04b40eec1dd04cb17c425440399e7200e679b803986da00e62938039889e00e62298039800e00e210cc5030aa10716049842280430064010c3470043000c010cabf00432b14010c71f00430bac010c3cb0043018c010cad30043260c010c0e7004312f4010c093004300840e2cb53038b166c0e2c597038b16740e2c6d5038b108c0e2cac3038b10040e2c76b038b155c0e2c485038b0e6c0e2c3f1038b0c540e2ca85038b0d140e2c1c9038b04bc0e2c23f095100860018021957e008656280218032008638f8021816a0086049802185d600861a3802181f200863d8802180c200862e980218162008605780219bc600866d5802180c600866b58021801e008668d80218a96008600d8021876600862a980219af600862268021888a00867af802184e2008607480218ab600867b88021886a008663b80218a4a0086238802185be008615b8021842e00867a18021989a0086070802181c600861a9802196860086569802193060086777802181ce008625e80218bde0086132802188e600860e280218c62008646a8021986e008656580219c6e00860088021840e0086118802199ee0086687802186fa00862aa80219aee008621f80218896008622c80218a92008623d80218846008656180219b0600861d0802188660086120802180a20086224802199e60086733802188a2008668580218a9e00861b380218b2600866b98021881600862238021807a00861048021802e00862be8021850a00860108219830608660a183ee838b17bc0e2cad3038b129c0e2c38b038b12dc0e2c465038b2a040e2c521038b06e40e2c1c504330fc410ccac304330864148c76d05231004148c54d05230f3c148cacb05230d7c21642659e6e09962a182658a4e099613282918aba0a461488564868f156c56a432f8eda2b0a00cc55f003100ee79b803b8a4e00ee2ae803b8aca00ee144803b84ce00ee132803b8076150a18dcf370637159418dc5270ab9065e25a8197898e174200ccc77003309c400cc0e90033000c00ccabf00332b1400ccde30033018c00ccd6b0033003c00cc09300332b4c00ccf5f00330c6c00ccdab0033149400cc47100330b7c00cc2b70033085c00cc55b00332b5400ccf71003310d400cc32f00333bbc00cc35300333d0c00cc98300331c7c00cc33f0033346c00cc54b003307ec00cc01b00332b3400cce6700330ecc00cc125003326e400cc4ef0033154c00ccacb003338dc00cc33b003335ec00cc30f0033113400cc44500330d5400ccac30033360c00cc3a100330f9400cc43b0033336c00cc44b003333dc00cc4590033343c00cc54900330df400cc47b0033155400ccd77003310cc00cc4490033114400cc54f003338bc00cce47003311a400cc197003318ec00cc63900330d6400cc8bf0033313400cc5ef003317cc00cc01100330dec00cc2070033090400cccf30033342c00cc3670033164c00ccd730033102c00cc4470033082400cc57d003338ac00cce430033398400cc019068f2af41a3c1a3068f13741a3c48f068f11cc1a3c36d068f28140bc401980060066049801980c200661cb8019814e00661e080198b46006671280199c7e0066079801988e6006679b80198a4e0066227801988ae006622a801988a600662ae801983ba00660038019851200661b68018832f) (q (ReplayFast.packedGroup 6 0x9e0808027959a009e7338027957e009e0ee80279c6e009e56580279ebe009e09d802785de009e5108027940a009e29580278a72009e3e580278522009e68d802799d2009e12280278242009e4b68027841e009e08e802781ce009e32f80278cc6009e02280278692009e1df8027869e009e013810f83aa043e002810f87ee043e041810f81da043e288810f8976043e01f810f80fe043e1b7810f83c2043e0cc810f8272043e1f6810f884e043e35e810f8e76043e1db810f83b2043e252810f9232043a022cd83008b35ac022cc4d008b2afc022c3e5008b0a54022cac5008b31dc022c2df008b0adc022c217008b33d4022c571008b0ecc022c553008b35ec022c43b008b198c022c65f008b039c022c7cb008b25b4022c20f008b000c022c1d3008b156c022c537008b14ac022c539008b378c022c045037f36ac0dfc525037f152c0dfc44b037f00440dfcd0f037f11640dfc207037f0df40dfc549037f08c40dfc555037f33c40dfcd77037f342c0dfc433037f0d9c0dfc449037f164c0dfc451037f35cc0dfc54f037f102c0dfce2f037f111c0dfce47037f08240dfc57d037f38ac0dfce43037f39840dfc175037f147c0dfc157037f1c5c0dfc7f1037f27bc0dfc3db037f07440dfc8f3037f09340dfc3f7037f160c0dfcabd037f020c0dfc0ed037f08ac0dfc5bd037f07840dfc14f099d055e6f181579b56055e6c181579ad6055e2a58157989a055e55f815787ca055e14a8157958a055e63b815785be055e15b81578a4a055e0088157840e055e118815799e2055e685815786ce055e2c981579ae6055e2058157888e055e10481578afa055e10b815799ea055e687815786fa055e2aa81579aee055e21981578892055e22881578a9e055e2b881578766055e2a981579af6055e21d81578896055e22c81578a92055e07381578ab6055e7b881579dde055e29b81579dbe055e29581578a72055e3e5815784b6055e043815787ee055e2c1815781da055e0dc81578452055e1b78157817a055e1fe83e0810f38ac043cf43010f13e4043c4dd010f0dcc043c435010f0ce4043cf75010f03dc043c097010f0714043c299010f0a3c043c275010f0d84043c241010f169c043c541010f0dbc043c839010d011655f8045958a011633180458cbe011607380458f9601164b68045841e0116001804583a60116510804581f201163d380458e2e01164f7804583a20116075804587da01161f0804587ee011624a804581060116076804580fe01160f08045876e011602284a4823b2b3408ec563023b2b1408ec2e1023b1f2c08ec31d023b119408ecabf023b000c08ec1bb023b12f408ec38d023b124408eca85023b1c8408ec717023b27dc08ec619023b187408ec5df023b0f741a2410188ca040655f810185c204060ee81019596040651081018a6a040629581018a62040629c81018ac6040656281018f96040618e810185220406033810182e604060b58101887a040621b8101837e0406080811d919e04761ac811d86fe0476185811d8be60476073811d81c60476070811d875604762ae811d85fa04760a5811d8286047620b811d854a0476282811d823a0802080c2910203019c080c16b020310f4080c46502032afc080c2e102030774080cacb020304ec080ca2102030c74080ca0702032814080c56302032b14080c7cb0203000c080c24502030484080c10102af0fdc0abc00502af055c19ac0e7066b199c19ac59f066b023419ac095066b0dfc19ac30b066b075419ac3490be5055e1708157957e055e18e8157940e055e00181578ac6055e56281578f96055e5108157940a055e148815780ce055e0b58157887a055e080815787ee055e002815782e6055e56581578a56055e29c81578756055e24981578aba055e01f815785fa055e0a581578286055e09c815782ae0cd61bf83358a0a0cd21a3c4590a91083e52e820f94b6083a1a2cabd068b023c1a2c1450371074e55f81d38cce074e46781d391f2074e43f81d3871a074e485893c827707c409dc4190277074c09dc2eb027704ec1a2cacb068b130c0ee431d95aa156a18ac30f07c10c36566830d8c320c3630e830d87ee0c362ef830d82b60f720dfc1bf061b04f4186c199070d040625d81018106040608084e485d707c4175c41905d7074c09e42e188ca0b862848ac28127024c29f42918abe0a4655f82918ac60a46562829195a60a462ad829195aa0a463d880c884cb15ec55e4255910a0c72082ccd3020b3344082c6bd0209083e1fb820f81da0782106c08f0809028604180a1807e0cca005cdab0017006c005c3b30017154c005c2cd001733d4005cd0f00170df4005c555001735f4005c525001711c4005c2df00170adc005ccdb001733c4005cd0b00170d9c005c593001735e4005c43f0017112c005cd73001710e4005c4490017083c005c5490017102c005c44700170834005c54f001738bc005ce47001711d4005c44d0017002c050c47b0143140c050c0a104ab07e4159421f8b86138a044cc4d0111000623480018002087e2d48e5e8437235412a41dd95a6077646a8514838b08e40e2c031038b39140e2ce5d038b395c0e2c0db038b11840e2c529038b15e41c04155878a3bba050cdab0143003c050c01b01430ecc050c553014335ec050c44d01431114050c5250143) (ReplayFast.packedGroup 6 0x406225810188b204062a4810199d2040610b810199ea0406687810186fa04062aa81019aee040621981018892040622881018a9e040671781019c6e040672381018462040667881019a1604061b381018b2604066b98101881604062238101841204062be81019c56040672181019cc204060ba81018a3e04061b981018a7a04062de8101957a040604781ae81ef006c07bc3b301ef154c07bcd7b01ef10ec07bc44b01ef116407bc54901ef085c07bccf501ef343c07bc37d01ef155407bcd7701ef10cc07bc44901ef114407bc54f01ef187407bc76901ef14f407bccd301ef397c07bccdb01ef119c07bccf101ef147c07bcd0b01ef0d9c07bc59301ef35cc07bc40b01ef111c07bc20901ef15f407bc2a901ef31dc10340979bc6025e56280978f7a025e6d580978036025e1d980978aa6025e6bd80978876025e225809788b2025e2a48097989a025e55f809787ca025e14e8097856e025e10b809799ea025e687809786fa025e2aa80979aee025e21980978892025e22880978a9e025e7178097871a025e248809789ba025e3b680978ed2025e25b809799a6025e4c0809799b6025e71b809799e2025e72380979a16025e72f809786ce025e23380978b26025e28f80979ae6025e2058097888e025e10480978afa025e154809798ee081a045c7bd011736ac045cd6b0117003c045c44101171114045cd1b0117152c045c01b01170ecc045c553011735ec045c43b0117112c045c45901171524045cc4d01172afc045c3e501170a74045c2b70117085c045ccf50117343c045c37d01171554045cd77011710cc045c44901171144045c54f011738bc045c45b01171494045c01101170ec4045c067011705ac045c43d01170c6c045c153011711cc045ccdb011733c4045cd0b01170d9c045c593011735cc045c40b0117111c045c209011715f4045ce2b01173924045c5e501170a64045c28f011709d4045c36101170904045cc77040d021e55f808785de021e00180878396021e4678087807e021e1c680878922021e47880878eda021e25b80878242021e4c080878272021e5658087879a021e1e9808785a2021e167808780e6021e0158087959a021e43f8087927a021e1da8087902e021e1458abc8057019c015c27d0055009e01380878abe2b4a013c537004f3b7c013c52b004f14e4013c563004f2b14013c2e1004f1f2c013c31d004f1194013cc4d004f2afc013c3e5004f0a54013cde3004f0a44013cd1b004f33a4013cd6b004f2814013ca07004f009c043c189010f0f9c043c25b010f03e4043c0e7010f199c043ca89010f29dc043ca81010f31dc043cdab010f3bbc043cf71010f0b7c043c525010f152c043c2cb010f157c043c2b7010f0044043c01b010f360c043cf5f010f0774043c217010f081c043c3b3010f2b2c043ce37010f33d4043c231010f154c043cd0f010f33c4043cd7b010f0df4043cd0b010f10ec043c555010f064c043c367010f35dc043c459010f164c043c433010f1524043cd73010f1124043c40b010f1144043c447010f153c043c209010f38bc043c57d010f391c043ce2b010f390c043ce61010f05d4043c51f010f0114043cacd010f399c043c157010f021c045c34901170d3c045c583084d011628b8045896201161bf8406804f157c013c465004f2afc013c2e1004f04ec013c31d004f0bbc013ca07004f2814013c52b004f14e4013c563004f2b14013c7cb004f000c013c101004f2b34013c1d3004f156c013c027008b0d64022ca49008b0114045c0e701170ffc045c63501170664045c0ed011706e4045c36f01172804045c4ef01170c3c045c48101171fc4045c5f301170f6c045c0bd0117297c1144045804e011652480458006011623280458ac60116562804585c2011618e8045940e01160808045959a01160e980458ab601167b880459dde01167338045957e01160ee80459c6e011656580459ebe011609d80459b0601161778045940a011629580458a7201163e5804587ca01166f180458522011668d8045989a011667480459ad601160dd8045897a01161d5804594ee01166d580458a02011663b80458a4a01162a58045853a011600880458036011615b8045840e01161d98045842e011611880458aa6011667a804599e201166bd80459a1e01166858045887601161be804586ce011622580458aaa01162c9804588b201166bb80459ae601162a4804588660116205804588920116223804588a2011610480458a9e01162be80459c5e011671580459c8e011672180459cc201160ba80458a3e0116022808b81da022e288808b86de022e0cc808b87da022e500808b8372022e114808b861e022e04a808b817a022e05b808b8162022e20481d4808b38ac022cd6b008b346c022c01b008b0ecc022c553008b35ec022c43b008b112c022c459008b1524022c3e5008b0044022c207008b1c5c022c721008b3d0c022c537008b3b7c022c4f9008b1f2c022c619008b1874022c3f7008b14fc022c5df008b0dcc022c435008b0ce4022cf75008b03dc022c097008b0714022c299008b0a3c022c275008b0d84022c241008b01f4022ccd3008b169c022c541008b0dbc022c4a5008b0fb4022c14f008b2454022c47f008b022c10840278006009e23280278ac6009e562802785c2009e18e8027940e))) (q (q (ReplayFast.packedGroup 6 0x360c087c2b7021f081c087c3b3021f085c087c231021f154c087ccf5021f33c4087cd7b021f343c087cd0b021f10ec087c37d021f0d9c087c44b021f1554087c593021f1164087cd77021f35cc087c549021f10cc087c40b021f1124087c447021f1144087c209021f153c087c57d021f01dc087cacd021f399c087c0f7021f3bbc087c353021f3d0c087c11d021f0544087c4dd021f1504087c3f7021f0e34087c1d9021f0b14087ca3f021f11cc087c10f033d047600d811d876604762a9811d9af6047621d811d8896047622c811d8a920476717811d9c560476724811d9cbe04761b9811d88ce147a07bcacd01ef2afc07bc8cf01ef21fc07bc49101ef24f407bc3c501ef0f5c07bc30d032101de6b580779a3601de2a58077803601de1d980778aa601de6bd8077887601de225807788b201de2a48077989a01de55f807787ca01de14e8077856e01de10b807799ea01de687807786fa01de2aa80779aee01de2198077889201de22880778a9e01de717807798ee01de2928077802201de1038077846201de67880779a1601de1b380778b2601de6b98077881601de2238077841201de2be80779c5601de7248077801e01de2208077888a01de22d807780ce01de1b4807782e601de2d980779e8601de21e8077829601de0a180778aca01de0a9807785fa01de2398077848201de1b0807784ea01de1478077853201de03b80f79dde03de1a985e480ef019c03bcabf00ef000c03bc1cb00ef233c03bc03f00ef0e3403bc49100ef04fc03bc62500ef07bc03bc5e500ef055403bc3cd00ef0f4c03bc3d700ef07ec03bc3f300ef01dc07bc0cb01ef086c07bc48b01ef029c07bcacb01ef0a9419b40879ebe021e18e808785de021e502808784e2021e013808781d2021e2328087957e021e170808787ca021e2b180879bc6021e56280878522021e68d8087989a021e67480879ad6021e00780878762021e3de80878f92021e6d580878a4a021e2a580878596021e14e80878022021e00d80879b06021e15b80878766021e2208087842e021e2a98087888a021e67a80879af6021e68780878876021e1be80878896021e2aa808788b2021e6bb80878a92021e21980878892021e22880878a9e021e717808788b6021e04380f781ce03de33180f78cce03de3f680f79dde03de63b80f78ab603de1a980f7840e03de7b880f79e8603de11880f7886a03de67880f79a1603de1b380f78b2603de6b980f7881603de22380f7841203de2be80f79c5603de72480f781ee0476566811d9cce0476092811d9596047671b811d9c860476730811d82ea047628f811d86e60476728811d9c9e0476291811d906e047608280318a0600c6120803188e600c61b080319e6e00c629d803184ea00c62938031851e00c62808031853200c611c80318062047672e811d81b60476294811d8706047677b811d892e0476779811d858604762bc811d859204761b2811d831e04762d1811d840a0476198811d80c20fca07bcdab01ef35ac07bcd1b01ef152c07bc01b01ef0ecc07bc55301ef35ec07bc43b01ef112c07bc45901ef152407bc29d01ef0adc07bc21701ef33d407bcd0f01ef0df407bc55501ef35dc07bc43301ef112407bc45101ef153c07bce2f01ef149407bc01101ef31dc07bc20701ef08c407bccf101ef342c07bc36701ef164c07bcd7301ef102c07bc44701ef082407bc57d01ef38ac07bce4901ef3d0c07bcb4301ef0d4c07bceef01ef003c07bc44101ef111407bc45b01ef019c07bc37f01ef062c07bc51701ef05ac07bc3e101ef10f407bc34901ef0c6c07bc15301ef38d422e40878ac6021e6f18087958a021e17080878f7a021e6d580879ad6021e007808788ca021e16580879b06021e2208087888a021e14880879a36021e2a580878036021e1d980878aa6021e6bd80878876021e225808788b2021e2a4808799d2021e6268087957e021e1f28087853a021e15b8087842e021e67a80879a1e021e1be80878aaa021e6bb80878866021e224808788a2021e2a780879c5e021e22d80878a4a021e00880878f8e021e3e480879ebe021e18e808785de021e5038087940a021e1388087804e021e07480878006021e18b8087810e03de77780f78ab603de1a980f79ee203de7a180f7886a03de04580f7959a03de73380f7812e03de46a80f7949203de51f80f79c6e03de72380f781ee04763f3811d98ee04764fc811d840e047643b811d91020476118811d99e20476685811d86ce04762c9811d9ae60476205811d888e0476104811d8afa0476715811d9c860476730811d82ea047628f811d86e60476154811d8a46047626e811d8a7a0476012811d820a04760ec811d80fe0476281811d895e0476239810f8e7e14ea07bcde301ef2b1407bc7bd01ef36ac07bc2cb01ef360c07bcd6b01ef346c07bc54b01ef006c07bc3b301ef154c07bcd7b01ef10ec07bc44b01ef116407bc54901ef33a407bcc4d01ef2afc07bc3e501ef0a7407bc2b701ef085c07bccf501ef343c07bc37d01ef155407bcd7701ef10cc07bc44901ef114407bc54f01ef38bc07bce3701ef391c07bce6701ef2b3407bc52501ef004407bc7c701ef1f2407bc00301ef0b9c07bc72101ef03dc087c025021f0404087cc77040d040668d8101803604061d981018aa604066bd81018876) (ReplayFast.packedGroup 6 0x8c406bccf101af342c06bc36701af164c06bcd7301af102c06bc44701af082406bc57d01af38ac06bce4901af003c06bc44101af111406bc45b01af000c06bc49301af124406bc03f01af1db406bc76901af12dc06bccd301af048406bc50301af0b3c06bc47301af09f400c40a59596029628b80a58f8e02963e480a5957e02960e580a5919e02961e680a590fe029601f80a58b8202962de80a5871a029624880a593f2029649e80a58bbe029609f80a58242029606b80a5859e02962f180a58502219a043c7bd010f36ac043cd6b010f152c043c01b010f0ecc043c553010f35ec043c43b010f112c043c459010f1524043cce9010f3134043cabf010f0f94043c29d010f0adc043c217010f33d4043cd0f010f0df4043c555010f35dc043c433010f1124043c451010f153c043ce2f010f1494043c011010f31dc043c207010f08c4043ccf1010f342c043c367010f164c043cd73010f102c043c447010f0824043c57d010f38ac043ce49010f145c043c00f010f1104043c445010f116c043c7c7010f1f24043c3b1010f0dfc043c353010f3d0c043c003010f021c052ceef014b0474052ce51014b393c052c2e5014b0294075c35901d72354075c5f301d72b2c075ce3701d70384075c2a701d704542dd40a59c9e029672880a5957e029624980a5871a029624880a5908e029642280a58c3a029656d80a58b8202962e5816e810f145c043c7bd010f0ec4043c37f010f157c043c067010f3d0c043cabf010f000c043c1cb010f233c043c3cd010f0f5c043c255010f00fc043c38d010f1244043c1fb010f032c043c4b1010f2b2c043ce37010f0014043c76d010f0254043c0af010f029c043c0a5010f390c043c4b7010f0454043ce25010f0484043c473010f38fc043c273010f0a6c043c2ab05b900862af8021863a00861778021940e0086502802184e20086013802181d200862328021989a008655f802185c200861f28021852a00862b18021958a00866f180218522008668d802199d200866b58021801e00867af8021810e008608780218cbe008633180218cce0086777802198ee00862ad802186a6008616f80219ee200867a18021856e008621a8021842e008667a80218ae200861d980218aa600866bd8021804203ae56680eb9cce03ae09d80eb9b0603ae21d80eb857e03ae22280eb81d6055e6d581578a4a055e2a581578896055e00881579a1e055e22c8157840e055e1be81578a92055e11881578aaa055e67881579aee055e68581578866055e1b381578892055e2c9815788a2055e6b981578a9e055e20581579c5e055e223815788b6055e10481578afa055e7158157823a055e724815782a2055e26e81578a82055e1fb81578482055e1b0815784ea055e14781578532055e2f2813188e604c679c81319e6e04c629d813193c204c629e81318d6e04c609881558966055639f81d881d7158c075cde301d735ac075c29101d7346c075cce901d73134075cabf01d70b84075c3e501d70a54075cac501d731dc075c2df01d70adc075c21701d733d4075c57101d70ecc075c55301d735ec075c00f01d7360c075c43b01d70afc075c44501d7399c075cacd01d709c4075c02701d703a4075cf5f01d7199c075c55b01d73dc4075c43501d73d0c075c35301d73bbc075c66301d7197c075c0e701d70c74075ca0701d72814075c00301d71e9c075c0eb02ab096c0aac3f702ab1c5c0aac14b02ab14940aac01102ab081c0aac23102ab33c40aacd1102ab0df40aac55502ab35dc0aac43302ab05540abc19302af020c0abc45902af01fc0abc54902af14f40abc54b02af342c0abc36702af164c0abcd7302af102c0abc2bb02af11440abc54f02af38bc0abc45b02af055c0c8c473032316bc0c8c241032301f40c8c541032329940c8c3b7032307440c8c24d03232af40c8c211032308540c8c587032316140c8c5770323151c25041578296055e1fb81579e72055e79b81578a76055e4ef81578e72055e077815795b6055e28581578c9e128a0aac8bf02ab0ffc0aac73b03b1052e098854482772afc09dc1f102770bac09dc5d10a3100866b580219a3600866748021989a008655f802187ca008614a8021958a008663b802185be008615b8021842e008667a80218ae200861d980218aa600866bd80218cce00867a1802186a60086777802181ce00866f18021801e0086033802186fe00860b9802182d600860658021887a0086010813b8a9604ee0a9813b889a04ee687813b99b604ee222813b86fa04ee678813b8aaa04ee685813b9aee04ee1b3813b887e04ee2c9813b889604ee6b9813b88b204ee21c813b8a9204ee224813b88a204ee2a7813b9c5e04ee22d813b8a1204ee6c1813b881604ee223813b841204ee2be813b9c5604ee724813b803204ee239813b8bca04ee14c813b851e04ee13a813b86c204ee120813b840e04ee2928010821f021c087cf5f021f0c74087c2ef021f281c087ca05021f09c4087c027021f03a4087c563021f2b14087c465021f2afc087c2e1021f0f94087cde3021f0a44087cd1b021f3134087cce9021f35ac087c003021f0c5c087c4bd021f12fc087c721021f1c5c087ca89021f1e9c087ca85021f3dc4087cdab021f31dc087c435021f1494087c54b021f0b2c087c29d021f0044087c01b021f)) (q (ReplayFast.packedGroup 6 0x44028c01b00a3360c028c21700a3081c028c3b300a31104028ccf500a308c4028c55300a31114028cd0f00a333c4028cd7b00a30df4028cd0b00a310ec028c55500a30d9c028c44b00a335dc028c59300a31164028c43300a335cc028c54900a31124028c40b00a311ec028c45100a3111c028c54f00a30824028ce2f00a315f4028ce4700a30474028ce5100a3393c028c52300a31374028c83700a30414028c3f700a3140c098403184e200c6013803181d200c62328031957e00c62b18031958a00c618e8031809a00c656680318ab600c67b880318abe00c67af8031886a00c61a98031804200c60c48031824a00c671b8031959600c673380319e8600c65038031940a00c6170803187ca00c66f18031852200c668d8031989a00c667480319ad600c60078031800600c61d880318f7a00c63e480318f8e00c66d580318a4a00c62a58031859600c614e8031802200c600d80319b0600c615b8031876600c62208031842e00c62a98031888a00c667a80319af600c66878031887600c61be8031889600c62aa803188b200c66bb80318a9200c6219803188f600c6224803188a200c62a780319c5e00c6723803180a200c67778031810e00c607380318cc600c663b8031840e00c6118803199e200c6685803186ce00c62c980319ae600c62058031888e00c610480318afa00c67158031823a00c672180319ca200c672780318a4600c6730803182ea00c641b8031820a00c628f8030810f0624043c125010f38dc043cde3010f2b14043c7bd010f36ac043cd83010f152c043c01b010f0ecc043c553010f35ec043c43b010f112c043c459010f1524043cc4d010f2afc043c3e5010f0a74043c2b7010f085c043ccf5010f343c043c37d010f1554043cd77010f10cc043c449010f1144043c54f010f38bc043ce47010f003c043c441010f1114043c47b010f1494043c011010f1f1c043c7c9010f0d4c043c55f010f26e4043cf43010f281c043ca05010f000c043c317010f025c043ca49010f28fc043cc77010f27e4043c207010f21dc043c881010f08c4043ccf1010f342c043c367010f164c043cd73010f102c043c447010f0824043c57d010f0474043c523010f1374043c53d010f0414043c3f7010f0764043c503010f0094043c473010f01fc043c5b90a75014655f8051958a01465668051937201463338051839601461e2805187ae014647c8051849a014607b80518b822af2026c021009b3d0c026c189009b0c74026ca07009b2814026c271009b009c026c0e9009b3134026cabf009b0b84026c3e5009b0a54026c563009b2b14026cde3009b0a44026cd1b009b35ac026c003009b019c026c55b009b157c026c353009b2d0c026c37f009b3dc4026cf5f009b10d4026c051009b0f9c026c25b009b039c026c65f009b198c026c667009b167c026c7a7009b2a14026ca77009b2a04026cc77009b0594026c0cb009b12c4026ceef009b0114026cdab009b145c026c2df009b2af4026c0b3009b07f4026cacb009b38d4026c0fb009b1494026c54b009b0f84026c2b7009b2354026c5c5009b0354026c981009b0e8c026ce69009b0044026c04d010f05f4043c083010f27e4043c207010f386c043c3f7010f04a4043c4ff010f11cc043cf37010f0064043c9e1010f10f4043c3ad010f2b6c043c2f3010f211c043c293010f12ac043c1f3010f247c043c26b010f1304494405186fe01465a180518abe014603380518ac601465628051957e0146170805180060146028808781ce021e333808782ca021e0658087957a021e0588087814a021e565808791aa021a052c30b06e9021e55f80878b8a021e4c0808781b2020a028c46500a33134028cabf00a30b84028c3e500a3158c028cac500a31ef4028c29d00a30adc028c2cb00a3360c028c52500a30044028c06700a30a44028c32b00a3152c028cdab00a31f1c028c7c900a30ec4028c27100a3009c028c0e900a3156c028cf7100a3157c028cf5f00a310d4028cb4300a30d4c028c02100a33d0c028c18700a3060c028c18900a30c74028ca0700a32814028cde300a3346c028cce900a335ac028c00300a30e14028ca8500a32a04028cc7700a3145c028c20700a3021c028ce6900a30494028cacb00a338dc028c051014b029406bceef01af011406bc0e101af0f2c06bc10701af035c075ca4901d727e4075c87701d72204075c85b01d7215c075c0eb021f0094087c5bd021f2b6c087c1e5021f0454087c2a7021f05fc23940eb9b5603ae6b580eb803603ae1d980eb8aa603ae6bd80eb887603ae22580eb88b203ae2a480eb87ca03ae14e80eb856e03ae10b80eb99ea03ae68780eb86fa03ae2aa80eb9aee03ae21980eb889203ae22880eb8a9e03ae71780eb8a4a03ae00880eb840e03ae11880eb99e203ae68580eb86ce03ae2c980eb9ae603ae20580eb888e03ae10480eb8afa03ae71580eb9c9203ae00780eb888203ae22280eb88b603ae31b80eb8ed203ae12880eb99a6086206bce3701af2b2c06bcdab01af152c06bc01b01af0ecc06bc55301af35ec06bc43b01af112c06bc45901af152406bcc4d01af2afc06bc3e501af0a7406bc2b701af085c06bccf501af343c06bc37d01af155406bcd7701af10cc06bc44901af114406bc54f01af38bc06bc52501af004406bc20701af) (ReplayFast.packedGroup 6 0x5c55f401f80ce117a00bc563002f008400bc031002f119400bcc4d002f035400bcac3002f360c00bc04d002f170c00bcabd002f174400bc08f002f06e400bc0cf002f1c7c00bc5c3002f2af400bc5cd002f2b2c00bc061002f023c00bc041002f005c00fc289003f152c00fc01f005300bc014c565005300a4016c285005b0e94016c197005b3d7c016ce37005b173c016ce67005b2b34016c5c9005b16fc016c3e5005b378c016cd6b005b09c4016cf43005b26e4016c321005b156c016ceef005b3dc4016c33f005b00b406bc4bd01af039c109402d803600b668d802d876600b62a9802d9af600b6007802d887600b615f802d888a00b61d0802d859a00b63de802d8f9600b63e4802d8f8e00b66d5802d81d200b629e802d853a00b6225802d886a00b615b802d88b200b6239802d99b600b62a4802d99ee00b623d802d9a1e00b623e802d86fa00b62aa802d9aee00b6219802d889200b6228802d8a9e00b6717802d9c8e00b672f802d88ce00b623b802d8a5200b6231802d9cb600b6721802d9c5200b6158802d824e00b2067c55b15a901362b1804d80420136232804d8ab6013619f804d809a033e55e80cf8ba2033e04780cf8372033e04780cf80c2033e093819a809b033c026c8d5009b2b2c026ca3f009b0d64026c021009b00c4026c003009b072c026c71f009b158c026c55b009b2b54026ca05009b0354026cac3009b1194026c04d01af12f406bc25b01af039c06bc65f01af198c06bc3ff01af18d406bca8501af2a0406bc09701af066406bc4bb01af0fc406bc33b01af2b3406bc16901af06e406bc6af01af1ab406bc4d501af04a406bc30f01af023406bcadb01af17cc06bc33101af178c06bc4a901af205c06bc12d01af04bc16a404d819e013646a804d9596013651f804d86b20136010804d80620136001804d839601364c1804d8e3e01362ad804d95aa0136502804d9ee201367a1804d8abe01367af804d81aa0136561804d88ca0136138804d876201363de804d8f96013601c804d81d2013621a804d88e6013606b804d8d16013606c804d81ce013631a804d8fd2013604b804d959a01364dc804d8d92013619d804d895e0136187804d890201360cc804d8be601361ed804d8372013605e804c81b3158c06ccde301b3035406ccd8301b335ac06cc00f01b300c406ccac301b31ef406ccdab01b3110406cc44501b3033c06cc8d501b338dc06cc02101b3000c06cc1cb01b3156c06cc33f01b3346c06cc54b01b30e8406cc2cd01b3313406cc3e501b30a7406cc2b701b3336c06cccf701b3343c06cc37d01b3006c06cc3b301b3154c06ccd7b01b310ec06cc19301b3116406cc54901b311ec06cc55501b335dc06cc43301b3112406cc45101b3153c06cce2f01b3391c06cc00101b3149406cc01101b32b2c06cc35901b31c7c06ccad501b3281c06cca0501b30d4c06cceef01b3119406cc02501b30b9c06cc3f701b32a0406cc00501b331dc06cc3f101b30cec06cc20701b30c3c06cc24101b333cc06ccd0b01b30d9c06cc59301b335cc06cc40b01b3111c06cc20901b315f406cce2b01b3390c06cce6101b303cc06cce3f01b3389406cce1d01b30ac406cc1ad01b3078406cc1c901b306dc06cce5101b304b406cc12f01b3123c06cc20301b30b3c06cce6701b30bc406cc06701b309f41d340d78006035e0e580d78e3e035e4c180d78ab6035e56a80d78daa035e10f80d78aae035e3b480d787e2035e19d80d7804a035e0e380d7861e035e07380d78fd203c2067c021019f158c067c031019f000c067c1cb019f156c067c33f019f346c067cad5019f2814067c71f019f260c067cf71019f157c067cf5f019f2d0c067c353019f0354067cac3019f0e84067c2cd019f3134067c3e5019f0a54067cd83019f378c067c465019f35ac067c00f019f09c4067c493019f020c067c5b7019f0914067c4b7019f039c067c0e9019f1dcc067c76d019f31dc067c525019f10d4067c6d5019f096c067c2df019f0044067c7a7019f2a04067c2b7019f081c067cdab019f336c067c241019f152c067c441019f33dc067ccf3019f006c067c445019f343c067cd0b019f0ecc067c37d019f0d9c067c553019f1554067c593019f35ec067cd77019f35cc067c43b019f10cc067c40b019f064c067c449019f111c067c459019f1144067c209019f1524067c54f019f15f4067ce2f019f116c067c045019f2af4067c5d1019f023c067c127019d011638f804587e201164c180459e86011677780458d1601161b6804583c201162398045839201167288045891e011673480459cce011602280fa81ab1194284409786fe025e18585f2810f0a64043c1d9010f099413c4051888605aa026c4ed045100c65628562804f140c013c1510a81008601080278abe2b4a010c2710043009c010c0e900430c74010c46500433134010cabf00430b84010c3e500430a54010c56300432b14010cde300430a44010cd1b004333a4010cd6b0043003c010ca050043281c010c02100630624018cf4300630134018cacd0063399c018c125006338dc018c55b0063157c018c35300633dc4018cf5f006310d4018c03100a30f9c028c25b00a3197c028c66300a3199c028c7a700a331dc028ceef00a336ac028c2df00a31494028c54b00a30b2c028c2b700a3)))) (q (q (q (ReplayFast.packedGroup 6 0x16224800588a200162a780059c5e00167238005801e00162268005888a001623d8005957a0016565800595a600160058005800a02862f38d84813f23240fc4087959a021e1bf808680f7013403dc05900f7092403dc18d00f708b403dc42300f7025403dc01700f707ac03dcacb00f73d0c03dc55b00f73dc403dcf5f00f709c403dc0e900f710d403dc13d00f7061c03dc07b013f11cc04fcf37013f149c04fc52d013f08a404fc427013f07b404fc0a7013f027c2a1407b805201ee569807b802e01ee032807b8cce01ee0f5807b9c6e01ee2b1807b9bc601ee02c807b9b5601ee6b5807b99d201ee086807b859a01ee67a807b8ae201ee2ad807b803a01ee68d807b876601ee2a9807b9af601ee2a5807b9a1e01ee1be807b8aaa01ee6bb807b887e01ee225807b88b201ee2a4807b98ee01ee292807b88e201ee16f807b856e01ee66d807b99e201ee685807b86ce01ee2c9807b9ae601ee21c807b889201ee228807b8a9e01ee717807b9c8e01ee007807b889a01ee222807b88f601ee211807b811e01ee55e807b989a01ee04a807b811a01ee565807b86a601ee777807b95aa01ee001807b801601ee6c2807b84ee01ee2f3807b800a01ee464807b871601ee191807b8eee028202cc42300b3025402cc08d00b300a402ccad300b3005c02cc06500b3199c02cc1eb00b32b2c02cc55b00b3007402cc0e700b32b5402cc56300b31e9c02cc07900b3096c02cc50900b31e6402cc30100b302b402cc44300b3016403dc07b014716ac043cacd010f019c043c30b05e501ee566807b810e01ee033807b877601ee03d816c8113128c2184087959a021e03380878616021e1dd82f680b32b4c02cc01700b307ac02ccacb00b32b3402cc06700b30c2c02cc09700b3032c02cc35900b30d2402cc38b00b3075402cc33300b30164043c2c105f101962ad80659ee201967af806584e20196026806581d2019621a8065821a019656a80658052019656980658ac601966f18065802e01966b580658006019625e80658bde0196173806596d6019621180658f6201966d58065811a01960478065812a019610d806598ee019668d80658a4a01962a58065831a01961168065989a019655e8065874a019656580659c6e0196238806585be019615b8065810e019677780659e860196208806580a6019613b80658ee201963b78065864601961cd8065804a01964648065824201962e38065800a01960998065826e01962398065830e0196084806583be01960b3854280a73d0c029ce3700a7158c029cde300a736ac029cd6b00a733a4029c10d00a70b34029ccf500a715c4029c3b300a7154c029cd7b00a7152c029cd0f00a70df4029c55500a735dc029c43f00a7112c029c45900a71524029c52500a711c4029c2df00a70adc029ccdb00a733c4029cd0b00a70d9c029c59300a735cc029c43900a71124029c45100a7153c029ce2f00a7391c029c00f00a71134029c44500a711ec029cacb00a73134029c50900a70634029c55b00a73dc4029cf5f00a709c4029c0e900a710d4029cad500a72b4c029c00300a73614029c00b00a711cc029cf3700a70c6c029c52700a714b4029c06500a701bc029c22900a7109c029c1e700a70f8c029c0530113028c044c4f50049021e0c6808795a6021e00b80878006021e1de8087919e021e19180878922021e3b8808783ce021e1ab808781460522026c55b009b2b54026c563009b00a4026cad3009b03e4026c04d010f108c043c667010f0074043c0e7010f005c043c1eb010f2b2c043c18d010f021c044c38901132884044c35901130e6c044c539011314ac044c22d011308a4044c0bd0113029c044c5f301130c24044c311075d021e2118087812a021e5658087831a021e28480878a72021e29880878a56021e12c808783ce021e2ae80878456021e1148087884e021e0858087829a021e05d808787c6021e029808785fa021e20b808783c6021e0378087822e0b4a026c029009b005c026c1eb009b156c026cad5009b158c026c0f9009b12f4026c5ef009b000c026c423009b0254026c20d009b2af4026c18d009b00a4026c7cb009b005c026cacb009b1424026c04d010f0484043c531010f14ac043c24b010f079c043c22b010f08a4043c427010f042c043c3e3010f028c043c053010f0bf4043c025010f01bc27a400b9c6e002e565800b821a002e674800b8016021e281808791920aca026c39b155d00c65698031802200c60448031856600c6102803191920c7a002cce9000b0b34002ccf5000b15c4002c3b3000b154c002cd7b000b336c002ccf1000b3444002c37d000b1554002cd77000b10fc002cd0b000b0d9c002c593000b35cc002c439000b0af4002c459000b1524002c011000b081c002c4f7000b0aec002c451000b153c002ce2f000b391c002c00f000b0afc002c445000b11ec002c447000b05fc002c209000b168c002c57d000b0754002ce2b000b1794002c005010d00be000802f888e00be104802f8afa00be715802f8bca00be721802f853200be730802f81e600be147802f9c7e00be13a802f9c4a00be0fa802f8b4600be132856e805b2b4c016c667005b233c016c38b005b08cc016c03f092500a656285628043005c010c58100430244010c4ed004306341144017802e0086569855e802f) (ReplayFast.packedGroup 6 0xe601480398e3e00e67a18039800a00e6561803980c200e604780398ba600e60538039815e00e61e080398b4600e671280399c7e00e6079803988e600e679b80398a6600e601c803a8047158c011cde300470014011cd83004735ac011c00f004700a4011cac30047005c011c1eb00472b2c011c04900472b4c011c98300470e2c011c35900470084011cdab00471104011c445004738dc011c54b0047006c011c33f0047346c011c3b30047154c011cd7b004710ec011c44b00471164011c549004711ec011c39b00471c7c011ceef004709c4011c0e900473dc4011cf5f004710d4011c3a100470b34011c525004711c4011c003004712f4011c5ef00471db4011c7c900471f1c011cc7700470b7c011c2b70047336c011ccf70047343c011c37d00471554011cd77004710cc011c44900471144011c54f004738bc011ce4700470004011c02500470d4c011cf43004700a4011c5cf0047170c011c5bf00471724011cacd0047399c011cabd004714f4011c0610047023c011c0410047397c011c5d30047099c011c467004702c4011c31b0047008c029c47300a7168c029c09b08ed00160f88005800a157a026c7a704b500c626e8092805f00bc2394005800a00c6014803195a600c638f8031930600c62ad803195aa00c600b8031897200c65658031809200c61c5803186b200c60c68031838200c60478031957a00c62e18031812a00c61dc8031919200c619e80318ac600c619f8031800600c65a18031849200c6018804d83ce013612c804d8132013608d804d82160136012804d85de01360f1804d81ce013619d804d818a0c52018cad30063260c018c38b00630d64018c39b00632b54018c3fb00631dc4018c775006312f4018c6d50063039c018c68b00631a6c018c09700630784018c1bd00632b34018c9a700631204018c4ef0063071c04840218052008638f80218ac6008600b8021816a00863d3802180f2008604b80218be600865668021861e00864dc833a800b005c002c005004307ac5654005800a00860c48021827a008607e8021821600860188021831a00861068021957a00862118021812a008604680218a1200862ad802195aa0086014802195a6008600b8021800600860f580218e360086177802180a2008668d802183c60086566802180ba008602f8021818a008605d80218182008604f802198ee00861c88021809a00867778021849200860bb80219686008611480218042014e20e8053853e014e295805391e6014e27980538fe2014e02c8052809b233c026c1cb009b00fc1134031800a00c60c480318ab600c60328031959600c609e80319ad600c66748031821a00c6166803199ea00c62b880318a9600c66878031851a00c62a980319af600c65698031831200c60058031884600c60468031812a00c61d28031831a00c66268031841a00c655e8031849200c628480318a4a00c607e8031821200c6085803180ca00c671b8031959600c67b880319ebe00c6138803181d200c621a803195aa00c601480318f4e00c62b180319bc600c600b8031801e00c600180318e3600c638b80318e4200c61778031809a00c602880319a3600c60f180318b0200c614f8031860200c67778031959a00c6733803186fa00c602e803180be00c60628031817600c6060803182c600c653280318f3e00c63cd80318f3200c65a1803191fa00c62aa803198ee00c61178031806201ae25f806b9e8601ae159806b815201ae6bb806b829a01ae17e806b840e01ae32f806b890601ae15b806b887e01ae20b806b800e01ae118806b8afe01ae120806b86ce01ae15f806b89e601ae1b0806b8b2601ae222806b80b201ae13a806b9ae601ae6c2806b86c601ae147806b887201ae0c9806b857601ae150806b88b201ae228806b841201ae2a4806b8a9e01ae2be806b88f601ae717806b9c5601ae723806b80d601be239806f9e7201be79b806f8a7601be2a1806f93de01be4ef806f885601be0b3806f813a01be044838a80d733a4035c5af00d71794035c09300d70884035c4cb00d709942184065802e07aa02cc10300b3042402cc1df00b30fdc02cc4cb00b30d6402cc1db01bd01461dd8368809b0624026c029009b2b4c026c017009b000c026c667009b233c026c403009b124c026c12109e5002e56a800b8052002e3d3800b8ac6002e00b800b8546002e1d5800b94be002e566800b803a002e180800b80ce0142002c55b000b3dc4002cad5000b00a4002cad3000b3d7c002c563000b378c002c017000b35ac002c271000b000c002c04d000b03a4002c435000b0194002c667000b0074002ceef000b31dc002cd1b000b0d4c002cf43000b07ac002cacb000b108c002c08d000b023c002c095000b3134002cabd000b0164002c54b000b0634002c509000b0924002c22d000b01ec002c10b000b0424002c0fd000b05dc002c06f000b01ac002c087000b027c002c005001711cc005cf370017149c005c229001702ec005c0a7001705ac005c1870a85001615980059c6e00166d5800599d200160868005859a001667a80058ae200161d980058aa600166bd80059a1e00161be80058aaa00166bb8005887e0016225800588b200162a480058a4a0016238800585be001615b800599b6001667880059a1600161b380058b2600166b980058872)) (q (ReplayFast.packedGroup 6 0x378c015c0050057360c015cd6b0057152c015c01b00571494015c471005731dc015c2df00570adc015c217005733d4015cd0f00570a34015c553005735ec015c43b005736ac015c44b00571164015c54900570df4015c555005735dc015c43300571124015c4510057153c015ce2f0057391c015cac300570f94015cc4d00570044015c207005708c4015ccf10057342c015c3670057164c015cd730057102c015c44700570824015c57d005738ac015ce4300573984015c1750057147c015c02900571f24015c00f00570afc015c445005711ec015c3530057000c015cacd0057399c015c2a900570474015c02500570544015c4dd00570784015c1d900571cfc015c15f005701fc015c0ef00570104015c4a300571704015c0b300572af4015c0610057023c2e940238042008e5a1802386a6008e138802381d2008e7b880239ebe008e21a8023804600ae2b1802b9bc600ae6b5802b8a9600ae00d802b805200ae38d802b9a3600ae1d9802b8aa600ae6bd802b801e00ae002802b9b0600ae21d802b857e00ae222802b958600ae00b802b83d600ae71b802b99d200ae1f2802b871600ae090802b959600ae0c4802b989a00ae14e802b856e00ae10b802b99ea00ae687802b86fa00ae0c9802b88b200ae2a4802b88f600ae2aa802b9aee00ae219802b8a4a00ae008802b9e8600ae4f7802b9e7200ae239802b93e600ae390802b8e2e00ae4fb802b864600ae2f3802b95a600ae001802b98ee00ae103802b846200ae678802b9a1600ae1b3802b8b2600ae6b9802b881600ae15d802b88a200ae2a7802b9c5e00ae723802b805600e67778039807200ee073803b8fda00ee3f8803b808e00ee256803b860200ee566803b9cce00ee47e803b91e600ee05f803b87ee00ee0ec803b80e200ee0a5803b8f3e00ee3cd803b86d60c7a01ccc4d0073001401ccac300730f9401cc0290073360c01cc5630073378c01ccd6b0073000c01cc49100731db401cc773007312fc01cccd300731e9c281402b959600ae014802b800a00ae561802b800600ae333802b87a600ae1eb802b878a00ae1e6802b839600ae248802b849a00ae01f802b8c2a00ae55e802b827200ae168802b859e00ae194802b80e600ae49e802b805600e61868039813e2b32011c0290047158c011c00500472b0c011c045004736ac011c02100472b4c011c017004707ac011c32300470e2c011c1210047008c01cceef007325dc01ccb4300730d4c01cce3700732b2c01cc271007303a401ccf7100733d7c01cc435007333a401cc54b0073006c01cc525007311c401ccd830073378c01ccd6b0073003c01cc003007331dc01cc2df00730adc01cc217007333d401ccd0f00730a3401cc553007335ec01cc43b00730afc01cc445007300e401dc0e70077197c01dc6630077007401dcd1b00770df401dc5550077064c01dcd770077116401dc4330077152401dc47b0077112401dc4510077153c01dce2f0077391c01dc047007700ec024c47100930b7c024c2b70093085c024ccf50093343c024c37d00931554024cd77009310cc024cdab00931124024c4510093153c024c3e500933134024c08300930044024c61d00931dcc024c2070093334c024c23100930104024c241009333c4024c40b00930ad42f4403b9c6e00ee2b1803b9bc600ee6b5803b800a00ee6c1803b8a9600ee00d803b99d200ee292803b88e200ee63b803b85be00ee15b803b842e00ee67a803b9a1e00ee146803b8aa600ee6bd803b887600ee68d803b86fa00ee0c9803b88b200ee2a4803b8aaa00ee6bb803b886600ee6d5803b889200ee228803b8a9e00ee717803b9c8e00ee007803b857e00ee222803b88f600ee014803b8cc600ee32f803b81ce00ee1a9803b958600ee1f2803b807601266268049802201261038049846201262f58040808f019c023c37f008f062c023c047014901163de804c8083399c020cacd00833d0c020cdab0083111c020c209008315f4020c11d00833944020ce4f0083148c020c53d008320dc020c1050083140c020c47300833ce4020c9e11e6d00ee2de803b82fa02aa01cc5630073001401ccac30073000c01cc4bd00731db424840238052008e00280239586008e2b180238006008e3338023897a008e3b684908043157c010c00500432b0c010c3a100430b34010c02900431c7c010cf710043152c010c01b00431494010c471004309c4010c0e900430f94010cd830043158c010cde30043005c010cd6b0043003c010cad300433d7c010c1eb00430124010c3fb00430cfc010c983004310d4010cacb004338dc010ceef0043346c010c38b00430d4c010cb4300430ecc010c3590043154c010c021004735ec011cdab004710ec011c4410047112c011c44500471164011c549004711ec011c0230073039c01cc63d0073025c01ccc770073313401ccacd00730b7c01cc011007313bc01cc9b900730adc01cc20700730cec01cccdb0073090401cc30f0073120401cccf7007333cc01cc3e10073024401ccd0f0073342c01cc28700730dec01cc1c700730d9c01cc5550073164c01ccd77007335cc01cc4330073102c01cc4490073111c01cc4510073082401cc54f007315f401cce2f007338ac01cce470073390c01cc0010073398401cc03900772af401dc17900770114271403986a6) (ReplayFast.packedGroup 6 0xae22c802b8a9200ae2aa802b9aee00ae219802b889200ae228802b8a9e00ae717802b9c8e00ae007802b857e00ae222802b88f600ae7a1802b806600ae239802b8a2600ae281802b858e00ae17f802b80ea0e62013ce67004f2b34013c563004f378c013cdab004f111c013c209004f15f4013ce2f004f391c013cf43004f0014013cac3004f0f94013cd83004f35ac013c61d004f1864013c031004f0104013c48f004f001c013c03308e500762b1801d9bc600766d5801d800a00766c1801d9ad60076014801d8e36007668d801d8a960076674801d8a4a0076238801d98ee007616f801d856e0076561801d87ca0076626801d80220076103801d84620076678801d9a1600761b3801d8b2600766b9801d88160076223801d841200762be801d8036007610b801d99ea0076687801d851a00762a9801d9af6007621d801d86fa00760c9801d88b200762a4801d8aaa00766bb801d88660076224801d88a200762a7801d9c5e0076723801d801e007615f801d888a007623d801d831200767a1801d92ee00764f7801d80ee007679c801d959a0076733801d88e60076013811c8033158c00ccde3003335ac00cc54b0033006c00cc021003333a400cc525003311c400ccc7700330b7c00cc2b70033085c00cccf50033343c00cc28d0033154c00ccd7b0033003c00cc0050033360c00cc43b00330afc00cc44500332b4c00cc0230033233c00cceef0033232400cc35900332d0c00cc353003300a400ccac30033005c00cc1eb003338dc00ccacb003309c400cc0e900333dc400ccf5f003310d400cc5e700333d0c00cc3e50033011400ccdab0033112c00cc4590033152400cc47b0033006400ec0e7003b197c00ec663003b0074015c6350057011c015cd1b00573134015cacd0057399c015c37d00570044015c9b900571554015c207005735dc015c231005710cc015ccf100571124015cd0b00571144015c3670057153c015c593005738bc015cd730057391c015c40b0057111c015c209005715f4015c02b00730e6c01cc4ef007327e401cca27007304a401cc481007312b401cc09100731fa401cc1c7007300e401dc473007700cc01dc0070077047401dc0410077078401dc4dd00771adc0aa40399c5e00e672380398a0600e616380398a460412019cf37006714cc18d402b9b5600ae223802b841200ae2be802b9cce00ae566802b9b0600ae561802b92da00ae4bb802b948600ae08e802b808200ae0a8802b89ba00ae0f0802b83b200ae35b85b8803300a400cc5630033001400ccac30033011400cc0230033008400cc271003303a400ccf7100333d7c00cc435003312f400cc5ef00330b9c00cc7b10033001400ccac30033005c00cc1eb003338dc00cc5630033378c00ccd83003335ac00cc54b0033006c00ccce90033149400cc471003331dc00cc2df00330adc00cc217003333d400ccd0f00330a3400cc553003335ec00cc43b003336ac00cc44b0033116400cc5490033346c00cc37d0033155400ccd77003310cc00cc4490033114400cc54f003338bc00cce470033003c00cc2bf0033111400cc47b00332b4c00cc8cf00333bbc00cc35300332b2c00ccf4300330f9400ccc4d00330064015c12100571074015c39b00570c6c015c76b005711cc015ccd30a0500660148019800a00665618019802e00660f580199c6e00662b180199bc600666c180199ad600662a580198036006667480198a4a0066238801998ee006616f8019856e006610b801999ea00666878019851a00662a980199af6006621d80199b560066225801988b200662a480199a3600661be80198aaa00666bb801988660066224801988a200662a780199c5e0066723801987ca006662680198022006610380198462006667880199a1600661b380198b2600666b98019881600662238019841200662be80199c56006672180199cc200660ba80198a3e00663e48019801e006615f8019888a006623d801995a6006646780199dde00661ac801986a6006656580199e8600660018019803200ae1cd802b944e00ae3b6802b8ed600ae012802b99a600ae01f802b8a0600ae120802b88e600ae1b0802b9e7200ae79b802b863600ae13a802b93a200ae003802b851e00ae0f0802b853200ae11c802b9c7e00ae72e802b81b600ae294802b870600ae77b802b892e00ae779802b858600ae2bc802b859200ae1b2802b831e00ae70e802b840a00ae040802b80c200ae047802b847e00ae020802b8b82146a00ccc4d003300a400cc00500332b0c00cc017003307ac00cce370033158c00ccde30033360c00ccd6b0033152c00cc01b003333a400cc525003311c400ccc7700330b7c00cc2b70033085c00cccf50033343c00cc28d0033154c00ccd7b003310ec00ccdab0033112c00cc4590033152400ccd1b00330df400cc555003335dc00cc4330033112400cc4510033153c00cce2f0033391c00cc00f00330afc00cc445003311ec00ccad30033233c00cceef0033232400cc35900330d4c00ccacb0033179c00ccf4300330f9400cc96d003325dc00cca43003300ac00cc06700330dfc00cc30b0033025c00cc08b0033038c00cc0e10033060c00cc019006709f4019c43d00670b3c019c2d900671034019c2fb006700dc019401999d2006600c803982a61172015c5630057))) (q (q (ReplayFast.packedGroup 6 0xc0203ac0790be501be479806f91fa01be02d806f958601be00c806f810601be0ac806e80e7071c4fe406f81860762036c52f048d01ae1cd806b940201ae0e3806b834a01ae210806b83c201ae39b876080cb2b4c032ca6500cb299c032c431063d016e51480598e5a0762029c11900b501360ca804d828e01361ec85b2809707c41fc404981d209c2023c16b008f05cc023c06d09a1009655f8025803a00961fb802583460092022c04b08290106027842680770d6c20d4005800a2afa017c46b08d9006e00d802e8073085c67a4033840e08c2018c2db0a3d00be1d9855280570df42aa40298ab6032200fc01f1581009e0fd8ac080470f1c55f40218b860d7200ec609013d00660c484f2802f0ec4130400f92ee003e4da89f8800b0014007cad50ab500162ad8005800a157a005c71f00171c6c005c189001700fc005c35d001704cc005c34d00172af4005c06100b5001600c80058312001601480058e3e001617780058e360016002800b9586002e007800b8f96002e00b800b8006002e569800b8352002e0f5800b8712002e510800b9192002e005801d959600761ac801d87360076242801d824200764b6801d93de0076107801d87da0076180801d81220076295801d8a7200763f8801d862600760ad801d87ee00762c1801d892a0076012801d84520076115801d845a007601f801d814e00760a1801d82720076089801d8222007600e8021864e17ca00ec0b7003b02e400ec1e3037100660148019800a00665618019801e00663e580198ac6006600b8019897a00662af801981ce006656180198f960066569801987120066510801986b2006631a801987360066242801981da00664b6801983c200664d3801985720066240840e801f156c007c55f001f2b4c007c023001f233c007ceef001f2324007c359001f0084007cb43001f0d4c007c029001f0014007cac3001f005c007c1eb001f2b2c007c271001f03a4007cf71001f3d7c007c435001f179c007c003001f31dc007c019001f0624007c71b001f1c5c007c721001f0bbc007cc4d001f0074007c0e7001f197c007c63d001f18d4007c7ed001f1fc4007c047001f01e4007c4ad001f0c04007cacd001f0934007c481001f23cc007cabd001f0764007c00f004f01c4013c14b004f1e7c013c79b004f067c013c4a3004f290c013ca27004f03bc013c085004f15cc013ca01004f0784013cadb004f0c64013c815004f04ac013c58b0941003e71b800f8ac6003e6f1800f9ad6003e002800f9b06003e2a5800f8036003e674800f8a4a003e238800f85be003e15b800f842e003e67a800f9a1e003e146800f8aa6003e6bd800f8876003e68d800f86fa003e0c9800f88b2003e2a4800f8aaa003e6bb800f8866003e561800f87ca003e008800f840e003e118800f99e2003e685800f86ce003e2c9800f9ae6003e205800f8576003e228800f8a9e003e717800f9c8e003e132800f80fa003e1b0800f84ea003e147800f8542003e104800f8afa003e715800f9c86003e730800f82ea003e28f800f957a003e733800f959a003e0078027857e009e222802788f6009e00180279b56009e01580278532009e00380278bca009e2cc80278082009e72880278ada009e426802790a20c1a00ec029003b001400ecac3003b158c00ec01d004f1e9c0e7401d80520076002801d9586007600b801d83d6007671b801d8ac600766f1801d9ad600766c1801d8a96007600d801d99d20076292801d88e2007663b801d85be007615b801d842e007667a801d9a1e0076146801d8aa600766bd801d8876007638d801d9a3600761be801d8326007622c801d8a9200762aa801d9aee0076219801d9b560076224801d88a200762a7801d9c5e0076723801d801e007615f801d888a007623d801d831200761a9801d959600762f3801d95a600767a1801d87ca0076626801d80220076103801d84620076678801d9a1600761b3801d8b2600766b9801d8816007600e80278736009e5138027804e00be033802f86fe00be195802f86d200be091802f846a00be21e802f811e00be04a802f806600be1cc802e804f158c013cde3004f36ac013c005004f360c013cd6b004f00a4013c71b004f346c013c54b004f33a4013c525004f11c4013c2df004f0adc013cac3004f0f94013cc4d004f0044013c207004f08c4013ccf1004f342c013c367004f164c013cd73004f102c013c447004f0824013c57d004f085c013ccf5004f343c013c37d004f1554013cd77004f10cc013c449004f1144013c54f004f006c013c28d004f154c013cd7b004f003c013c43b004f0afc013c445004f38dc013c193004f1164013c549004f11ec013c721004f1c5c013c189004f2b2c013c003004f2b34013ce67004f009c018c025006300fc018c02b0063001c018c11d00630404018c15100631374018c7c900630784018c1d900631cfc018c41d006312cc018c56b027100ae2b1802b9bc600ae6d5802b800a00ae6c1802b9ad600ae68d802b8a9600ae674802b8a4a00ae238802b85be00ae15b802b958600ae1f2802b802200ae103802b846200ae678802b9a1600ae1b3802b8b2600ae6b9802b881600ae223802b841200ae2be802b9c6e00ae00d802b842e00ae67a802b9a1e00ae146802b8aa600ae6bd802b887600ae1be802b8326) (ReplayFast.packedGroup 6 0x4e1fb801383b2004e06680138166004e1f180138946004e24080138b221282006c079001b0174006c55d001b0014006c229001b08ac006c0a7001b0f8c006c14d001b050c006c075001b025c006c417001b0c44006c309001b2b34006cad9001b0114006c8fd001b00dc006c377001b04cc006c2af001b04e4006c15d001b06cc006c111001b0034009c013007f0d0401fc15f007f0d0c01fc283084d009e00280278f5e009e2af80278ab6009e1808027895a009e55f802783d6009e5658027800e009e03c8027849a009e55e80278d22009e03d80278356009e0c68027819a009e561802787c6009e03f80278902009e0398420803f1c7c00fc189003f001400fc1ab003f06c400fc22d003f08a400fc22b003f0b5c00fc0b1003f029c00fc3e3003f02ec00fc143003f014c02140158abe005655f801583d600565658015800a00563d78015853e005600380158eb600563a4801595a6005603c80158762005604280158e3e00561268015957a00562ad80158492005625680158602005601a80159586005603f8015884200560048015839a005600a801f819a007e013801f8b42007e059801f87c6007e566801f8902007e47e801f8942007e285801f87ee007e2c884a2802b092400acac3002b093c00ac005002b1ebc00ac243002b01e400ac029002b06ac00ac1b1002b0bd400ac057002b089400ac067002b017c00ac15d002b051c00acacd002b105c00ac8fd002b04cc00ac3f7002b00fc00ac037002b020c00ac015003f0d6404340078abe001e56980078052001e00280078f5e001e003801f81ce007e174801f84d2007e00b801f84ba007e273801f957e007e031801f83d6007e3b0801f8822007e565801f809e007e0cc801f8032007e561801f8e56007e03f801f8e5a007e3b2801f84ae007e171801f890e007e040801f93de007e464801f83c2007e07f801f83b2007e531801f829e007e54d801f82c2129200cc1f10033070c00cc13d0033075c00cc10b003317840f14007800a001e3d780078abe001e00180078ec2001e0cc8007853e001e5698007800e00662ad8019895a006601a80198032007e0c4801f8e3e007e55f801f83d6007e565801f803e01062ae804180fa01061148041845a01060a6804182860106053804187c6010620b8041812e010603a8041959a010618880418612010647e804195b2010601b8041855e010656180418bce016200fc005003f1ebc00fcad3003f00a400fc55b003f00d400fc4ad003f01e400fc249003f2b0c00fc5e7003f1cb400fc1d9003f23f400fcacd003f019c00fc057003d006600280198f5e00662af801995a600662ad8019806a006618080198ac600660cc8019853e0066042801984b600661738019845200660698019957e00660f580199596006603d801987c600660c080198e56006603a801984de006608f83fc800f0014003c7af000f157c003c003000f1d84003c079000f0104003c189000f1c7c003cabf000f07ac003cacb000f001c00cc1f700331cac00cc0f500332b0c00cc1f1003304f400cc05100332b3400cc055003301f400cc14d0033105c00cc1330033006402dc03d047501561d8805584c6015625f8055849a015611d80558c7a01561e48018800f157c003c041000f2afc003c1eb000f2b2c003c71f000f0624003c08b000f0014003c7af000f2b4c003c055000f01f4003c14d000f016c003ca5b000f0784003c00700d31214034c04b09f5016e180855a80870014021c1b1008708f4021c133008700dc02140558052015600280558f5e015600180558ec201560cc8055853e015603c8055849a015655e805580aa016e013805b8112016e566805b94b6016e10e81e080ab00a402ac00500ab093402acabd00ab1ebc02ac1b100ab0bd402ac05700ab089402ac06900ab019c02ac14d00ab051c02ac14f00ab2b3402ac41700ab087402ac13300ab0dbc02ac1e100ab00fc02aca5b00ab088c02aca9b00ab21342524041800a01063d780418abe010600180418ec201060cc8041853e0106569804180f201060428041865a010603e8041845201061168041828601060588041814e010655f804183d601061568041959601061f1804180b6010639580418e6e010602080558ab601562568055806a01560ec805591fa01560138acc80832b0c020c23d0083010402ac055011b0f84046c109064d016e002805b8f5e016e2af805b810a016e196805b8ab6016e045805b95a6016e180805b806a016e52d805b863e016e0f0805b9192016e003805b890a016e02d808d85fa0236182808d9586023608581e880f7001403dc7af00f7156c03dc30100f712b403dc29f00f7157c03dcad300f7021403dc22900f70f8c03dc09700f701d403dc48100f72b3403dc3fd00f727e403dc00f00f5022e26c8ad281130c04044c50f011305c4044c20b0199021e1848074810b0ec4042c26304b5013e002804f8356013a02ec05d010b02bc068408189da020627083008087010c040c39315b1015e17a80ca809f02dc027c0c1009f08a4027c16b009f13b4027c5070601010604a80418082013e027805680ff15d4569407d800a01f6001807d853e01f607f876080ef001403bc00300ef156c03bc0770ec100a600280298f5e00a62af802995a600a655f802880f7067426440778f22)) (q (ReplayFast.packedGroup 6 0x3e063800f895a1562006c005001b05ec006c1b5018d002e000800b8cce2afa003cabf000f0014003ca09000f2b4c003c00d000f002c003cacb000f107c003c7af000f0004003c667000f0e14003c003000f1194003c007001f2d34007c71f001f126c007c25f001f00ec007cabd001f0084249400d800a0036504800d83fe2b4a005c00100172334005c00500171ebc005c66700170e14005c06300172824005cad30017094c005c4930017002c006c2ef001b1734006c1350265002e002800b80c6002e0058492800f0004003c005000f1ebc003c27b0ac100060008007800a001e003800d8f5e003612e800d84d200362af800d95a60036177800d8ab600363cc8302801301b456940078ac6001e55f8007801a001e003800983120026004800f800a003e2af800f95a6003e504800f8002003e014800f8f5e003e46a800f9192003e45f800f9596003e00780118e620046399801183b2004603280118022004e214801385de004e26d8acc80230014008c55f00232b4c008ca0900231ebc008c0ad00232b3404b400f800e003e0c4800f8abe003e001800f800a003e3d7800f95a6003e504800f85de003e3b0800f801a003e45f800f9192003e004800f80f2003e000800f801e0046532801194ce00460ec801180ea00461878011849a004655e801188420046351801192da01aa007cad3001f1ebc007c3030ab500362af800d95a60036002800d94120036003800d848e00364f9800d82420036191800d83120036014800d80060036000800d8f5e0036006800f8e62003e18f800f94ca003e181800f9536003e214800f80de2b32006c005001b1ebc006c55f001b2b4c006ca09001b001c006c247001b27cc006c1a1001b01e4006c003001b0004006c7610021001e0048007800a001e3d780078abe001e56980079412001e03c80078006001e00080078ab6001e12d800785ce001e03a8007800e003655f800d861e00362af800d95a60036002800d8f5e0036000800d8ab60036001800d9412003631a800d91aa0036464800d917e0036565800d86160036566800d93720036056800d84da0036038800d801e00364fc800d80ee00363c8800d8f2e00360ec800d92da0036251800d81ba0782003c005000f096c003c379000f0684003c007001b2b2c006c761001b0c2c006cacd001b01c4006c24d09a5002600280098f5e00262af800995a60026504800980f200260018009800200261ac8009848e00260d08009824200264c18009801a00264f980098012004e56180138e52004e3b08011849a00462ad8011957a0046180801194ca1082004c18900130014004cad300132824004c38f00132b2c004c3590013000c004c2af00130b04004c03d00132af4004c37100130c7c004c00900232994008c30300231434008c50f00230d04025400d95a60036504800d86b200360d0800d8f5e00362ad800d84b60036003800d8ec20036126800d957a00362128420800f1cc4003c791000f0e7418f4001800a00063d780018002001e22180079372001e5668007800e00361b482e8800f0004003c9b9000f2b34003c37f000f019c003c005000f001c006c359001b0034008cad30023091c008c98100232b2c008c3e3019500361a5800d86a200361e080ca800f001c006cacb001b0014006c55f001b2b4c006ca09001b07ac55f40078002001e4dc8007959a025a000c001000f00141924001801a00060148001800a00063d7800184d200060038001802e000612e800189ce00060728001809e00062af8001957e00060f5800195960006009800181020006026800186a6000602480019bc60006071800181c20006174800181ce00067af800195a600067778001879600061e880018ab600067b880018602000601a80019e86000621a8001800200460c68011834e00465618011802200560a28abc802301fc008cabf002307ac008cacb00232b4c008c42100230024008c417002304cc008c02300230fd41764001809a000655f800183d6000671b8001959600066748001989a00060278001800a00063ad800181ce0006208800195a6000668d80018a96000600d800188ea0006292800188e200066d58001845a000600c8001845200061158001958600066c18001817200060a68001828600061f2800180fe0006220800182d6000663b8001882e000615380018022000622280018282000623c80018066000601c800199e2000668780019a16000601580018bba00066be80019af2000621d8001886600062258001889200061a380018a3a000671680019c52000672380019c86000600080159cc2005600e8015957a00563488014803b2b2c00ec03d003b0a5c00ec047059d005635180158842005629d8015839a005623980159ca2005672d80158062005601780159dee00561c1801584fe005673480159cce0056012801585e213c2009c0e7002700a4009c00500271ebc009c5a500270e54009c01915850036002800d8f5e00362af800d8052003614f800d800e00363ad800d8e920036569800d80f2003655f800d83d60036565800d802a00362ad800d895a0036180800d806a0036013800d8312003638f800d803e00362d0800d801a004e0c680138bea004e561801380c2004e03380138bce004e03f8013957a004e56680138842004e00e8013839a) (ReplayFast.packedGroup 3 0xac10003000c000c56900032b54000c001000b2b14002cac1000b2c24002c237000b00040c24003958a000e000800395aa156a000c003000300041eb4003800e000e0008003800a000e0058003801a000e00180098f5e00261c2800995a6002655f8009805a00264678009897e002619180098012003e1978490801b0014006c7af001b0004006c00b001b0e14006c2ef001b0034007c1ff001f2afc007c063001f003c008c4c50023023c008cacb00232af4008c41f00230084008c1cb0023124c008c03b0023126c5a6400f800a003e3d7800f8002003e005800f870a003e177800f800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002000000000000010000001000000280010002000000001820221001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000000000000010000001000000280010002000000001820221001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002000000000000010000001000000280010002000000001820221001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 36, 41, 45, 53, 59, 60, 97, 112, 127, 129, 156, 184, 241, 256] 0x10002000000000000010000001000000280010002000000001820221001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 63 ≠ false
    have hv : Q7.OrbitH7.ext p d 63 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
