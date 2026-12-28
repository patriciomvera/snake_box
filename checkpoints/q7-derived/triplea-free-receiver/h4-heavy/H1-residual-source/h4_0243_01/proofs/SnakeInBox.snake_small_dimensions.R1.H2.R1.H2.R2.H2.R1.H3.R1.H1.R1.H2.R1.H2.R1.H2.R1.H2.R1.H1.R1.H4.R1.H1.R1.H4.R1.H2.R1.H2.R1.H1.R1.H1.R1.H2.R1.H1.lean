import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2c821) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc58871)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea35469895)) (.fork (leaf 0x106a0b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x5a09406805)) (.fork (leaf 0x1161a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605408))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1622b454891) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x20230458841)) (.fork (leaf 0xde19c31847) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xe210418829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e21c436851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x117183) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xba56d2d8)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd212423845) (leaf 0xc216410819)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1c43782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1021fc30841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xb4561234)) (.fork (leaf 0x16e2d459833) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21c434849) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17626c4981b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1021fc3886f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x70060)) (.fork (leaf 0x16e2a453887) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1922a444887) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbed7623a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x120890))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x19e23c4580f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21d434839) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x109145) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d2394648a9)) (.fork (leaf 0x1021fc3e871) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb155b2b4)) (.fork (leaf 0x1e230458891) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21c434865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023e4748d9)) (.fork (leaf 0x13a26c4988b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x54028)) (.fork (leaf 0x10f1a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18e23c44887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xbc571238)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 19 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1822fc588a1)) (.fork (leaf 0xea19431845) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a25449885) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10317b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xe21a418829)) (.fork (leaf 0x1762b45588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc34851) (leaf 0x128820))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e438861) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11b886)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3785f) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1e43b837) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18220420839) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x115189) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xc1d7c23c)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc21742c821) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a458871)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc34839) (leaf 0xf35df258))) (.fork (.fork (leaf 0xca15422805) (leaf 0x11e22c0780b)) (.fork (leaf 0x15229c52829) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1b234464849)) (.fork (leaf 0xfa1c43684d) (leaf 0x12689c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x119802)) (.fork (leaf 0x1822c456831) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434867) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfa1ec2e83d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe21a428849)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e220438831) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b452885) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3105208c11021441004) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xbb56f238)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 62 [61, 46, 30] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xea1a432863) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1422741081d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1b632c4584b)) (.fork (leaf 0x10716f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021f438861) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb5d642c6)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x107169) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ea394718a5)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15229444885)) (.fork (leaf 0x17e2c45788f) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234464851)) (.fork (leaf 0x10a175) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15229c43827) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d45a875)) (.fork (leaf 0x1a22c44888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f22043c859) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452829) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1c43786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1be27c4d88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1021fc3c861) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb355f2bc)) (.fork (leaf 0x1161b1) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x19a32462845)) (.fork (leaf 0xd219424829) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d639c71863)) (.fork (leaf 0x1fa1f43685d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1021fc3085f)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12a824))) (.fork (.fork (leaf 0x10413f) (leaf 0x43)) (.fork (leaf 0x15229c51827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14e25c47887) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822fc50841)) (.fork (leaf 0xee1a433863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2d44a885) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x10c17b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e21c437851) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16a29451885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c42883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb85692d0)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10b139) (leaf 0x110a1f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1dc3785f) (leaf 0x105603404))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10a20c02803)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23bc768b1)) (.fork (leaf 0x19626c4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xc3d8023c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 2 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842f821) (leaf 0xc6585308))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b458871)) (.fork (leaf 0x19a27446885) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422805) (leaf 0x11e21c07807)) (.fork (leaf 0x15229c52889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b232462849)) (.fork (leaf 0xe21b43284d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc788ef)) (.fork (leaf 0x1822c456891) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47b879)) (.fork (leaf 0x16e25c43817) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19231c24847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e21c434851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ca2a452885) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3105209411822042804) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11c888)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c61ac31823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1de1c43784f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021f43c861) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb4d622c2)) (.fork (leaf 0x1762d459893) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x19a31442845)) (.fork (leaf 0x104169) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1da394718a5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x103175) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1821041f839) (leaf 0xf3)) (.fork (leaf 0x16e2a453827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15222442809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbfd7823a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1f21e43a859) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1021fc3e841) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639471863)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1b634c2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x5d03a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14e23c43883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1822fc58841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13a25442815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10617b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10614b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1e21c437869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1021c430841) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xb7d68236)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x105139) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023c4608b1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1b634c49853)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1201c02803)) (.fork (leaf 0x16e29c43827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1101ef)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x10915f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc216428821) (leaf 0xc8589310))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x11e22c4380f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1f21e43b859) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x12223c0880f)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1da1f43886d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7d87f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x108609264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb0559232)) (.fork (leaf 0x1e2304588a9) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a433829) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x2023e47a879)) (.fork (leaf 0x17627c4e89b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1622b4558a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4c018)) (.fork (leaf 0x1ca2d452885) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e23c44887) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbbd70238)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1171bf)) (.fork (leaf 0xd219431825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x720dc14827)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc36851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2022043e871) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb6d662ca)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61bc35863) (leaf 0x12581a))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19a31446885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b635469853)) (.fork (leaf 0xfe1e43b867) (leaf 0x12b826))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x16e29c51887) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f236464859)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x16e25c1b817)) (.fork (leaf 0x1d22a452829) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1c437867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23a454869)) (.fork (leaf 0x1021fc38861) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc216424819) (leaf 0x11a884)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21c434829) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d638c51863)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2c45682d) (leaf 0x16fed85ae))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1e43a855) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x64048)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1181ed)) (.fork (leaf 0x15222443885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x202304588a1)) (.fork (leaf 0xd219c31827) (leaf 0xd259d244))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e25c49817) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fa2043e87b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1762ac5188b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b434851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2a452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3043085109211421841802) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb956b2d4)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1e2304588af) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b235469895)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11221404805)) (.fork (leaf 0x1101a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13a23445885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xc458123c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c28821) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15a27446885) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108177) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x9a11406805)) (.fork (leaf 0x1622a4538a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0xfa1c436865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023f47687d)) (.fork (leaf 0x1ba2744681d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023e4788e9)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x20230450841)) (.fork (leaf 0xde19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xa213424845)) (.fork (leaf 0x1762ac4582b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a428831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023f47c8c1)) (.fork (leaf 0x16a2a452825) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18a29442805) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11c808)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c31823) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a626c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1921a424845) (leaf 0xf21641c819)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43c871) (leaf 0x133836))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb45612c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ca33462845)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1da394718c5)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1021f43c875)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464891)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x73)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1922a444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x380400610bc17028020) (leaf 0xc958b240))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x14224447889) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f21e43a869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x19e23c2780f)) (.fork (leaf 0x1d22a453829) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xda1942682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1021fc3e861) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e230458831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x103133) (leaf 0x2023e46c879)) (.fork (leaf 0x1762744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d42e83d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1da2b45582d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x5b036)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x12e23c43883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x2023045f8b1)) (.fork (leaf 0xea19431825) (leaf 0xd0599244))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a885) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x104a07) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x10314b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346588d)) (.fork (leaf 0xe21bc34831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e430841) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb7567236)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce32463887)) (.fork (leaf 0xf61ac3182b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18210418821) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ce2dc53887) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x15623c4688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xc257d23c)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217428821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e234458871)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x1b235c69897)) (.fork (leaf 0x1f21e43b869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfa1c43682d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x132834))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x119882)) (.fork (leaf 0x1822c454891) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x114197) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19a32c2684b)) (.fork (leaf 0x10f1ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1be3446788f)) (.fork (leaf 0x1e21c428831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x42004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3105209411822042882) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xbb56f2dc)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xd219431845) (leaf 0xced96242))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1c628c31823)) (.fork (leaf 0x1762bc568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da344668cb)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f438841) (leaf 0x10c611420))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb65652c8)) (.fork (leaf 0x1762dc59833) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x19e32463847)) (.fork (leaf 0x10a169) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422744d81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x19231444885)) (.fork (leaf 0x1de2c45788f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0x10c175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ce2a453827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xc157b2f4)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1c619c32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340580a012223044010) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f21e434839) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x720dc0c817)) (.fork (leaf 0x15229444829) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1c437867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23a464869)) (.fork (leaf 0x1021fc3c841) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11a804)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19231442845)) (.fork (leaf 0xf21c434849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce38c51863)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1e43a865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x10f1ed)) (.fork (leaf 0x18e29c47887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023045f841)) (.fork (leaf 0xd219c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e25c49887) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d875) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x820fc1c837)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346288d)) (.fork (leaf 0x1e21c437831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14621441803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb8d6a2d2)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x9211404805)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1962ac4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xc3d802fe)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742c851) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4688b1)) (.fork (leaf 0x13a2344280d) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21dc3a839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x720a40c809)) (.fork (leaf 0x1d22a4538a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43282d) (leaf 0x12681c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d239c648a9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1e2304588ad) (leaf 0x181efc5f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1702c050040)) (.fork (leaf 0xce18c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc216428849)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e21c434831) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e4788c1)) (.fork (leaf 0x15229442825) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3105209411821441004) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xbad6e238)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xda1a432863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a626c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1021f43c841) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb55632c4)) (.fork (leaf 0x1762d459833) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x105169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0x108175) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x7f07e)) (.fork (leaf 0x1ce2a453887) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1922a448889) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xc057923a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622844888f) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43a839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1c43786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1021fc3c871) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1101b1) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x19a32462885)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1021f43085d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x60040)) (.fork (leaf 0x15229c51887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3345686d)) (.fork (leaf 0x18e23c43883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xbd5732e4)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 6 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1a433863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1181f7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10817b) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62b45582b) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1da374668c5)) (.fork (leaf 0xe21bc28831) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14621c42883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x19231c43847)) (.fork (leaf 0xfa1c43686b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x108139) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x2a04c02803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x380400610b816028020) (leaf 0x120810))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15e23c4580f) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1be35c69897)) (.fork (leaf 0x1f21e43b839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x107145) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622a453829) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21b42682d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021fc3e879) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822c454831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1151df)) (.fork (leaf 0xfa1d43685d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1021c430851)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e23c44887) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de)) (leaf 0x1ee2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x118a2f)) (.fork (leaf 0xea1b432863) (leaf 0x122814))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16a2744a893) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x15229c14827)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc36831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1021f430841) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11b806)) (.fork (leaf 0x1141b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ae32463887)) (.fork (leaf 0xde1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x16a2944a885)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1e43b857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e29c51827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x113189) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109147) (leaf 0x820e410819)) (.fork (leaf 0x1d22c454829) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1c43784f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021fc38841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xb3d60234)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a424829) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b62744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1d638c35863)) (.fork (leaf 0x15a2944682d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1f43c875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x6604c)) (.fork (leaf 0x15e2a453827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19222443885) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbe57523a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822c450841)) (.fork (leaf 0xee1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1762ac5182b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b428831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc788c1)) (.fork (leaf 0x16a2a452885) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x110a1f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb9d6c2d6)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1822c4568a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea354698c5)) (.fork (leaf 0x105177) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3a05406805)) (.fork (leaf 0x1131a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x19a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4d4122c667159d00a61168029805232ba116cca1045b07ac6514029805208b609b822d806608b664e822d993e08b6643822d991208b611682459872091662b82458466091663f824198da09065938c6e8467317c634422d991208b6643822d985e08b658c8c30806704dc019c033187d04de09b822d848630a209bc137045b08fc60c4137823604de1168c08805303fc014411b81fe046e08d8bf681ff03fc09bc24717c503fe07f8137805604de1158137979a04de5e78137978604de5e28137976a04de5d08137973604de57e8b9c805300a409bc11b026f08b409bc033026f090c09bc23f026f321409bcc5f026f31a409bcc83026f31bc09bcc6d026f2fdc09bcc09026f306409bcc29026f30fc09bcc57026f30e409bcc3b026f30bc09bcc31026f309c09bcc17026f301c09bcbf5026f2fb409bcbef026f04dc119c66d159d00ce0198233848630aa019c033046708fc60d4033845a00ce0198c0a845b046c116c24517f5046e08d822d848e2f9208dc0ff023709045e940ff805603fe1198bb680572ebc015c1df176100a6014802b98be31aa014c02b00530914014c0330053090c014c23f0053091c014c23300533164014cc5b00533114014cc470053046c014cbe500532fec014cc0b0053306c014cc2b005330f4014cc3f005330bc014cc2900533064014cc0900532fdc014cbe3005300a407fcbb701ff2f3407fcbc301ff03fc5664029975e00a60148bb08237090408dc23302372f4408dcbd302372f1408dcbb70237046c5d8402b845a00ae121802b847e00ae019802b848a00ae123802b848200ae119802b845600ae620802b988600ae617802b985600ae60d802b981600ae5fc802b97f600ae5f6802b97ca00ae5e8802b97a600ae5e1802b977200ae015824997362e82122c247048b09145f3424797b6091e0f08bdc845b090c116c22d1859090e60f824380063082116c23f045b08b460e423f981e08fe0f48c10845b00cc116c22d181900ce1248033848a00ce5fe803397fe00ce5f6803397ce00ce5ed803380662f72116c22d047f0924600422d847e08b61168bea847f090c11fc23f17b1090e123824384862f02123c24d048f091c5d6424d9f6e09367da8b98849308b4124c24517d108b611f822d845a2f5a11fc243047f08fc5df4243848e090e1218baa848f3ed4123cfb3172d0916116824584822f52116c23f045b08b45de423f848608fe11f8ba884873ecc121cfb117290906116824184662eea116c23f045b08b45d3423f9f6208fe7d78b92846708b4119c22b174908b67d7822d9f5a2e42115cfad04573eac5c74227844e3dba114cf6d044f2b8c7b5400b801638a2112c00b1c4d088e0058e24842b002c7114211801638820ffce1f00172b6470e40098012002e5af800a83fb00240fecb5d0015001e004800796b6002a002c005000f2d5400341fb800a07ee5a9800683f300140fccb51000d07d600481f59656002a001c00500072c5400340018002000e589800283e700040f9cb11000507ae00081eb961e000a0f4c00103d32c3400141e180020786584800283bf00040efcb050005077657281dd95b62bca0ebcae303af2b6457841d195b607465728aee839b2b640e6cae315d907264d8800a838b26bc00541c19356002a0dfc9a5001506f64bc800a836f25dc00541ab92ea002a0d3c9710015068e4b1800a8343002c0d0c95d0011067e005819f92b600220cec00b033b2564004419b8016066e4ab80088333002c0ccc9530011065e4948006832b24840034193923e001a0c6c911000d060e485800682fb2424003417b91ee001a0bcc00702f323d40024177800e05de479800482eb001c0bac8f1000905ce003817391de00120b8c00702e323b4002416f800e05be475800482db2354001415f919e000a0acc7710005054e3b6800282a31d94001414f8d5a002a0a6c6ab0015052e354800a828f1a9c00541438d46002a0a0c62b000d04ee31480068273189c003412f8c4a001a095c623000d04a63108006824f187c00341258bee000a091c5db000504862ea8002823f1744001411d8b9e000a08dc5cd000504662398008822f11c4004411588de0022089c46d0011041621f8008820710f400440ef88760022075c439001103a621b800881bf10cc00440dd8862002206dc42d001103262158008818f10a400440c5884e0022061c0090187109400540c180120306210800a817f002405fc41d001502f61d7800481770eb400240b9874e001205ac389000902ce1c3800481630e1400240af87060012056c381000902ae1bd800481530de400240a786ea0012052c3730009028e00280a386e2001a050c00501430dbc003409f800a027e1b58006813b001404ec369000d026e002809b86ce001a048c34b0001022e1a38000810f0d0c000408584560002041c17d001102060b6800880ff054c000407d829e000203dc0c9000901e6063800480df0314002406d81820012035c0bf0009018605c800480bb02cc000405580020156056800280a70004029c0ab0005014600080518152000a027c001009f029c001404d80020136052800280970004025c0a3000501260008049813e000a023c087000101160418000806b0204000403380fa0002016c055000100a60298000804f013400040258092000200ac0470001) (q (ReplayFast.packedGroup 6 0xada212c24701310c66715831990ca38b2189ce4306273914189c31306330c64574442395be108e04a8423811e108e462842390ae2b2a1cac39508470ed4211c3bf08471024211c1cd071f0e3c09a439588260e562078395872a1022210c3c70843122c2b042218432088659b8220847708ec210c23715ad107e3a28ad4883b230c56f441b955e2b9a208ce351c9510362f18720867f2b7c19fc33d067f2c0c19f440b9602086a204c3d708130f7c0e643858d7e0e12202c08f080b061410b436d8b260db2200c26515990fe640a8ad487eb204c42543f39372077219dc33b15bd0fc60dd81d687df1a3c56743e1811e0f861e3813e87bb033c1eec0d703990f664ca83d9859629721eac41515c10f461cf8ae0879f0b2c1e7c4f114b90186565806180c20f3e037803a879b2b2c1e6c061079b01bc1e6c043079b01a456643c9923a0eb21e0ca2114b90ee635d8ad087632b7c1d8c353075f0bdc19d43ad93262952069c13f159d033606980cd819a0732192c32515b90eae56783ab8d160eae5b9868e875312542b043a793d20e9e4f681dc874b19341d2c65715d50e8e56783a386660e8e0e883a38ca61a2a16fc6d505bd0e6e06a87c087232b2c1c8c6050723215c2e2438d93ca0e364f081dc87170ed41c5c51f0717164c1c5c34d07132ce42b1435586aa13320c5c18b07131b0c5684387830e0e1e0c5838795960e1631987b887070d1426a4381863a2b821bfc63306ff1afc3e0437b923a0dee1d28adc86f32b2c1bccb03007b00f4565426b95be09ae56e826b90b209aa1b8c3711da90dbe1b78f3486ef0dc476b437586e23b621b9c36f1e6d0dc6767837183f63b421b7cf2f06df07f4798430b8e660c2a1b6c3d706db0ed420a430f861e3bb21b5c30f1ddd0da61878ef086cf3bfc1b3c3eb1e010d867ab836189463d621afc4cd06bf13441afc0c706890d6e1df837c86b32b0c1acc3b506b32b241accabd06b32b9c1acc48b069f147c2b0434d876a0d362c9834d8a3e159a1a5cacf06970ccc1a5c1d10697194c343434983f607321a3c007086905a60b4810e868b126c1a2c49703ad0d0e409884c8673164c5734337900a2b52199c62f066718dc0e84331927e0cc61e88ade865f07e4197c4dd06f90cb60fd832d89ee0cb61ef838c86572b84195c357065716742094329901a213218fc39d15b90c761cc831d8726073218bcad7062f2af418bc81b10990c565618a54861f3b9c187c0051dd10af639f82bc861b24cc186c93903a108de11b830d8f1e2b42185c72d03b90bee3cd87be85e304fc178c08f15950bbe52c82ef970e2952175c79b0f7d0b9648d82e592320742171c06905c7179456542e1826a0b8620782e181660b8605c81cc85bf1b8c0ee42d9930a0b664c781dc85ab122c16ac23509990b361b28ae08597289c165c4f915cd05a60b48ae085930f1c164c3c305932b3c164c60b15bd0b1e36582c78d6e0772162c191042d0b0e29182c394ea2b9a160c58915cd0af63a282bd83b60af60ee82bd83fa075a15dc58715cd0ae64228ad6856f0cb456e42b59f523ee2158cfa71f7100060008ea88557000475342a980023a92153c0011d4504de09b8d5e854b04dc6ae42a3826e356a150c1371ab10a7e09b8d56853b04dc6aa4029805233aa07ec0fd19a90a6e07e8cd2853303f4668429781fa333a14ac0fd199908b61168cac852708b46554291845a32a2147c22d194d0a361168ca4806700cc64d428b80663262099c13318f90a260998c7a8237046c62842878236313a06cc0d918690a1606c8c328487090c61242838486308a11fc23f18290a0611f8c1281ff03fc602409981322fca13fc09917e1091e1238be084fb091c5ef402b80562ed213dc02b176508ae1158ba284f308ac5d042779f562e3213acae5146909ce571852e84e32b8c27e426f95c6138a136cad9066109ae56c830c84ab2b2c12ac03904ab2bd401d4253909a2b5a021c0431595094635d87b8849f263c52e424d8da6093636e81dc84931b64124c6eb03b908ce24c8233893a075a000ce9d0003000474f41379aa204de0f98d52826b10445704033826600ce6408033806608ca099c11b026704d40994033826a00ce0198c568237036408dc11b186d04d608d8135826e30ea06ccc2f01b330c406ac0d501b32b3c06cc63501b32b3406cc0d91595035606a8acc8267314c099cc5f18cd046e08d81338486309a08dc11b026708fc60b411b81fe046e08d8c0681ff026407fc0ff17e902665f6809997de025604c8095959e02563038095812a2b2a014c0fd005300a466b40fd999203f60fa8cca805300a407ec03301fb04dc07eccc501fb32c407ecc5f01fb04cc07ecc6901fb315407ecc5701fb311407ecc3901fb30bc07ec0fd159904ce1168133805204ce07f8133823604ce11f8133826e04ce1218133998a04ce62f8133998e04ce6568133848a04ce64c813398fe04ce09a813397ea04ce60381338266092660b8249984e30ea122ccb3048b32c4122cc87048b2ca4644413381fe04ce08d8133847e04ce1218133996604ce658813398fe04ce640813398da04ce637813398ce04ce6298133826a04ce5fa8133980e04ce60b8133984e04ce61b8133985e04ce6188133826609163328ace826b31bc09acc6d026b32cc09accb1026b2fb409acbef026b) (ReplayFast.packedGroup 6 0xa366e784e2850b369c2774137826e11ca141c2a509910a0615184d884ff0a8427c427d853e13ea13dc45704f734ec14e4243996a0a5207fcc8b0519036607f80d8847f08fc14240ff81fe090a11fc27b050503fe07f823e84f70a0413dcc0304f709fc13dcbc704f909de13d827784ee2e7a15acfa1056b0ad41cbcf9d072f3e6c1cbcf99072f0ac41cbcfa5072f2d9c7d142e185c22b82197c397065d0fd61fa8ad686b707e41ad44638852118a090c1530241166e4268ad686f30de4021436d86da2b82065c0030195015e0ef805688eb002423a417f83ea05fa2c1c58315cd16664048ad48b2f212c56b4595909e2b5a2c7c7ff15a916364008ad48b17200c56a45898d162b3a01fc03f159500ee01d8aca8b0f201c56a45858d0e2b3a2c0c8c715bd15d6002892e8ae7230456f456f83ea1aca2b5c0030c5907ae4478adc82ab07ac0aa45638b0a2b9a2afc58115cd15662c58ae684e30b2c138454f918a2b7a2a3c89515b909d6003896c83d30b2c13a40b783d202da29ec72715a1106620c8ae08a631c8c568452f8e522b42296c72115a114ae3928ad08a531a2456745278d0a2b3a292c5c91595043e0878acc828b0514567433d867a2b7a207c40f15c10df60fc837c882f105c570404180822b2a01cc0391595148e0f4861a8a43223456e451b91222b7228cc88b15b90a2e0e0828a857b079c15e45118b5214461ab84cc80e301c456642c3917e2b7a079c2c315a9038e07180f381e6073205dc1f9120502e605c80bb81760cfa145c1ab0515143e568850f85be1c9a117c1f3045d1436570850d878614261ab840e8a0b1ccc282c9bf0ec500ae0158bca89fb00ac5e4445788ae359227dc4571acd13e622b8d6889eb36f46e044f19b7a370a277cdbd1b7d13b66f28de889d737946f544e39bca379a227c44f1bf1137e2278dfa89bb113c6fb4447888e3b221e5c3cb1df111162228f2a8887110c79f444188823d2226dcf731ee9108e2118f7c887b10f47c644d988ae35aa264c4571ad9131e6de8dc4898336f46e344bf9b7a372225acde51bd912ce6f28dee895f37946f844ad889e37f2252c44f1bfd128e2238eca8933111c766449187963bea242c3cb1df9120e2228f2c88fb110c7a0447988823d2a239c4571add11c62278e0088df10f47c740338066339a236cf731eed11ae2118f7e805300a468144618d7e118635d84619596118604782c488bb1afc56543a187422b820a1cad102871c8c0a1c1430e410e861d08acc88b32b4422cc995082b1e3439041298f7e04a609487b8876324ec1d84413932a104e4ce84cc8763271c545428b8296077210dc6bf04371aec10dc6c304372b2c10dc08f043104be10d812f842e04be0c782bc825704ac097c12f066d09e63cd87c0848f194c123c65b03a1091604a82458c060916305824587622b2a116c41315c108ae28f858682032b2c080c03902032bdc01f40fd95c203f620b80fd969e105204ccc5f18c900a6014803381fa00ce5668033845600ce08d803381b200ce1218033847e00ce07f8033813200ce1238033805600ce5e48033978600ce0198101998204066588101850e04060808c44845708ac116c133045b317c632422b806608ae661822b852608ae660822b848a3252015c02b045708ac116c277045b2e2c116cb89045b09e4116cb9b045b2be45ce4033845a00ce019828b85120a2e637828b98da0a2e1458459990e11665938c8888af358422bc23b1ac5113e56a844f889e115e57384579bea115e4138df2889f37d4227c2d31be5111e761844783f23b121e5cae10797111c1e5cacf07973bd41e5c3cb1de5111e77a844786623bca222cf25088b001c79344439e76110e2148f3888833d0c220c0091e8910f656a843d9f1610f61618f88887729b456a44239ef2108e1658f7a883f0d141604121824a04860908aea883b38ac20ec8591c59064672181919c8a064643b819190d62baa09fc35d027f2b7409fc42d027f2b4409fc999027f072409fc1bf027f0d9409fc357027f0d7409fcadd027f04fc0c8cadf032311040c8c43d03231ef40c8ca55032324640c8cad50323064420ec7a5083b025420ec30d0839039e073841f81da2ba20b0c6bb0e4104fe567813f82c204fe21d813f959e04fe159813f878e04fe1ae813f95ba04fe1b2813f837e04fe0e4813f884604fe20f813e88771ccc56a443595ba10d60e8843585ca10d652b8435831a223211bc0cf046f035c2044191837e06463998191891606463a2819186ba064656e819186ae06461b281918392064621d81919596064621a819195ae064622081918f7a06463dc81918fca06460c88237909a08de11b821c888319cc220c675083902ce05984418162098a20fc0d5083f0acc20fc41f08830884220c18b0f7110fe2f18aca85eb0bd456b443d959a09a2197c3bf065f035c197442f95aa10be406842e8867107c219443b95be10ee302843b90ae231221cc1850873063c1a244378d761f0221ac2af086b107c21ac2390867122c20544319f363e7a217c79b066d05ae0b5842f8d422b5a216c26715990bc63de82f18f7e0bc606a82f196de0bc2074c4d101d303a4266442b99da10ae3728cee8817102c10f4423812e108a214c4610853266c56e442795be109e461842796fa2302193c5c515950ade19382b795f6))) (q (q (ReplayFast.packedGroup 6 0x114622881d688e326dc0ee44419dfe110614b8f00864f3d64193c3a71ead025e04a8097812e0c9e0478327864e110642b8ade87db0d7456e429792920fb2015c375005700ac14bc397052f0a6414bcce3052f0a5c220c2430883343c220c29508831114220c4f108830a6c220cce5088333ec220cd15088300cc220c29308833404220cd170883115c220cd310883113c220c4fb08831104238cd2d08e3111c238cd8508e33604238c4710b7f366c2dfcd970b7f364c2dfc4b30b7f12442dfc4830b7f11e42dfc4a30b7f12bc2dfc4ad0b7f12942dfc5a30b7f12d42dfc2230b7f08542dfce3b0b7f38dc2dfce350b7f394c2dfce4f0b7f392c2dfce690b7f39942dfce610b7f136c2dfce810b7f39f42df434795c20d1e1ea8347968e08b203cc2ff068d01ae03c806b80d6098a2e6ca210b9b260c52b45cb930617265158a588b8f15c4268454f95aa153e079854f8b7a153a1f6c94503a1044e08984d487cf0f9c1f6c3ed15d1171673985c5914239c22e0ce550b8339442e0c5a70b81170e5108a5c8b8339a42e0ce650b8339fc2e0ce7b0b7f13642d9c4c90b673ad42d9ceb30b6716cc2dfc4ed0b7f3c5c26f45bd901a2b522ddc1cf03ad16e657385b990262b522c3c75f042d153e3cd858683270b0c0c9c54f032705ec0c9c19303a114e672f8e788a67397c73a44c19c62391a146ce311c9907fe14681fe88f3363c23c42859b1e0a1213ec27d1aed09ee13d8d7688e309f46be442388463492236cd0b1a4911ae2118d2a852b342c695428f99be33ca121ccdf19f108fe1478242842308fc12140ff898203fe07f821184220a5614a844388e2110e236844188d609f613e84258886108e1ba844085e30bc45674375884a0dd62118297852e0a3e08d828e805700ac2dd40d986ea0362143c375050d02661ba80988a030dd42dd44c186ea130207fc37501fd08461ba8210852b0dd414a447186ea11c2236c37508d911ae1ba846a84fb0dd413e444386ea110a220c375088110961ba842488470dd4211429786ea0a5a147c375051d0dde1ba837682370dd408d44ff86ea16e2255c82f146d0fde53c874a85bb0b7429c431187ee0c42098c3f7026111a6255846880ef12ac03b44a9895612a2272c50109fd119e2808466826714cc2724099813204ca2ddc09918ed16e604c85ba850f0a1c2dc437786ee31ca06cc0d918e516ee1bb8c788b73036463c411b81b2046a237c46f1f2d16de2378f94844f3d8411344e39ec2138a277cf5f09c50dbe1b78f5489bf137c7aa436986d213ba26ec4dd09dd16ce1b48f0a8b57137478540019d0a000226dce8509b5169e74184da8b4b396473645a39cae39b22d0ce591cdd002e0058e40897f002c71f44a3897e38fa151c4a30545126624c82a28967128c25944fd893212ca27dcd891b3d13e66c38d9e89eb361c6d041379a6a04da22bcd37026d0f2e69b8456805300a468e42938052346a144c289052504ce09983ca89e30a241e5437786ee318a06cc0d918c513ae7cc8f9e84ef2e7413b4371973a0dc21b5c36b1ea50c3e18784ea89df0c3c78644ed861e3c1a152c2a51e0913ae1528f0881b30364625409981b202621bbc0d906ed11be7c2846e887b3e0c21e42279ed2089a271cf67044d08a67b2822886df3c741b744df9e360dba1b4ceb906d1137675b836880033a6c00044db9d320002155ce970555136674a82aa85533a4c15444c99d220aa2153ce8f054d131e74682a68983130472440ff81fe38ca260c0ff1c5d002e70d800a897f386400542259c2e089225ace150449088e7088222842b383410a4211896a08420ffce09042103fe07f81fe896b03fc70542a39bc60a8a259cde105450a866ef82a0895f3774150429f9bb60a7a256cdd9053d0a766eb829c894b375414e4295894a0a52146cdd1052903fe07f828c894b03fc6e944a39b7612fa24ccdb9097d12466db84c0890b36d426044839b66131a23ecdb1098d11e66d784f088e736b4278447188e213d2142cda909e903fe07f828488e336ac07fc0ff1b1911b66c880ff81fe35d2235c0ff1af104de6a6813688af353c09b42839a960a0a227cd4905050a066a38280888f3514140427f9a8609fa222cd4104fd09f6222827c84f734f413e40ff81fe09ea222cd3f01ff03fc69144439a4e03fe07f8d088883343407fc0ff19e1109667a80ff81fe3372211c0ff19c10a6e65e829a853332ec14c429788460a5a121ccb7052d03fe07f8242884703fc65c4293992e0a4a1e5cc9505250a466498290872f3244148428f872e0a3a11fcc8d051d03fe11f80fe872f323c11fc23f18e1046e11f8c748133046c04c4287850e026211fcc61047f08fc6244377847e3132015c02b08490dd627e842485633e8c15843739f4a0ac213bcb8904ed0dc65c58276844f089c23542298452108a113c22708d908a611484da86df0dbc23c436b86d611021b7c36f08f90dae1b5844286df0dc41b9436b86d60dba1b8cf2309050dae790844486d30da4242430f861e1242152c2a507950da61ba8368861f0dc41b542a5854a0c3a1bac3751dc90dc61b88ee2854b0a947704375888e0dd21b8c39706ed0a961528370888f3b0424c43979d7e128a152cebd088d07fe70381fe854712bc23842a18966129214fc4b509590a7627584de852b13b4227428d89ba) (ReplayFast.packedGroup 6 0x6406541ad835a075a1decd21077b1cd468f43b39d6a0ece1b483b389da1a4202dc3bd1c8900fe02d803f801e00fa183c3b3060f2b84183c3070cdb0c7434043b387662b821dec8751c850ece1d983bd87ae08b2183cae1060f0734183c31d060f0ef420740b995c202e656f80b9817219b217cc30705f30be456546919e2e137a345ceb30d173ac4345c4ed0d170a94345cf170d150b1e16381dc8d1f35c4347cd730d1f1e9c56a42c7858e1a363d187be8d173c541b546899ec61a261b084ee84eb264413a46879c8a1a1e4388e428d0b24c4342c89d0ae91a0e2548cec812f023c04bcacb012f1afc04b468187be04d233ec409026919e6268866f8ae21582336c3b30459184e18685288a23122428845e9933217a62f283248bb32b342ecc39d0bb3019c08745c1959a170620785c1821e170616685c180e214822d9c4290b67144c52a43898712159a23fc51d08ff11fc2b344ff95c213fe1eb83d48823184c208c5e90821110e2f484438c2616ca039c5e900e7184c2e0402b8bb200ae309802b80e600ae2f4802a861f184c18740ff8bb203fe03980fe884b1764212c07308850dd603983758bb2109209bc5d9026f01cc1ba4029805204da22bc02908ad0f2e01483ca81b301cc06c428780e60a1a1bbc07306ed046e039811a88d701cc27f429b80e60a6e2ec846a84871764121423f80e608fa04cc09905351406039850089bb184c26e43698c260da21b7c5e906dd0a3e2ec828e89bf17a426f436b8bd20daa2d5c6130b5513b630984ec854b184c152442380e6108e2ec842284fb01cc13ec5d904f919ae2ec8ce28cd31764672403380663402171c79b06fd01c6171807180e22b42333c2d30ccf2b9c333c81315a919861df81cc8c5b2b74316c8570c59197e171865f80ca14c232ccacf0cb3091c2c4465591c2195647284cc8ca7227c329c89715d519464e982748c9f18ec327c0790689192e04a864b8c16085a324c3010c93216456e45bb83a616ea323ce730c8f2294738464595ce19162c186458ac6191607585338a3a075a01ac03b006b095401ac03515d101e6229807885270b2c52c40bb90a602ea144c4c705130a9c120c6150a6500a60198029852600a668380299a0a00a6014824199da09065978cee813301cc04cc09904833224120cc870483090414446159d0e185630a8e888c273b6c309c3a11db917a67a785e9891a3d32019c0330bb333642ecc18b19b501ce5e2807380e6176656e85d98bb217a656885e98bd22f0a039cbc500e72b34039c073178500a667f80288513140414442f985f2184e3098adc8c33186456a40f9988a03e607c8c468c8738ac321c3011c59190608a81d68a2b145452a441f883e2b9a27fcc5f09fd18fe17b80388493092429e43c595c20f161d083c48a130f14570411781d2045e08b84d0878b0f14284445b88b618f61ae84cc8c77134431dcb4909a9050663781418cc231b209cc1390283050419b44119a72104630c84118a0610466948411882213ba31cca5d0c732dfc52d46358baa2b82316c5e30a3118ae5158a568c531e943de447b88f6075a307cad10c1f183c29e41278a4e049e09385288c4f3d64313c3a71ead18967568625859a3aaa1d3c3a70465188e7228623968a390a183ce2b060f0c1c71646218d6a1f0230fcc6f0c3f1974636461d9af6364a30dccef0c3717fc67646199a42186615e8d1e8c07180c20740f5988a03d607a8c468c2f364c23946159ce618565a58e708c2738ac309c85b1c5918466778611849233b2307cb710a5d1836252860d9d66183610a860d8992183671a860d9cfa18367258e60822f045c0eb460981a61826593814889571b04255c6b503b9053e0ee814f8296053e0a784aa8bfb364c2fe46079cf61322301c3310c0724f4301cacf0c072b84301c3c515bd17fe12485ff801212a22fec4730bfb129410a45b3851a16ce73385b39d0216ce26c85b3898216ce73185b39cfa16ca22fc6c915950d5622f835481ef03dc0e6437b86f617f61ce85fd8ade295a2fdc35715bd17e64de85f993a207722b7c99915b912ae2c684ab8ade12ae36b83a483d320b40f4c4ab03d117de51481dc8beb3bfc2facf010beb0f6c2fac3e3039917ce08a833c88bb034422ec45d0f7117c632f85f18caa07422cfc59f15ad17be27785b685f338ac17cc2f91c5917b658f82f48b3f08e42cfc59f05e917ae17b85eb812600e22f2c99907d9177e36d85df8dc20e922eec7450bbb1cfc0ee42b7856e2b7229fc2d315cd14ee29f853b8a761352179c2f30571176e56785db848e0eaa16ac5a905ab117c16ac35d05a917665e185d980e22f122ebc5a90baf0d7407445039eb2140e1198f56834b39cc0d2ce71034b173c0d2c89b15d503ee67780fb834a33b207cc0fb01f303e40e644a983620fc2253c091094f02c4253c105094f09c4253c4a7095312a428144a795ce129e0eb84a7894e0e9e0fa83a68bab26642eac3ed08250ebe56f83af81260eba2e9c98f14a9174656885d1930a174652b85d1837a14f22e7ce730b9f229c73843af875e2b7a2dfc08107e1104626f8411888a104678b84119af6104627684119b261046759841188e610462648411894a104673e8411842a10462088e608b0f02542c344fb930a13ee29e84fb837a2962278c98d09e3215413a44518892)) (q (ReplayFast.packedGroup 6 0x2b2c075c61f01d7196c075c65901d71b0c075c18f01d70614075c43901d70354075c26d01d703ac224c8b308932274224c44908eb075c23ac1fd08eb13c423ac1dd08eb1e8c3df44498a3a11d219acf91066b080419ac59d066b083419acacb066b10e419ac4d5066b061419ac18f066b0ac419ac431066b16dc19acf81066b112419ac5330a1503ae72d80eb9c0603ae56e80eb883a03ae6e580eb8d1e03ae6c580eb841e03ae69c80eb83ee03ae68f80eb805203ae27c80eb996603ae04c80eb8cd203ae01980eb959603ae0c380eb9a0a03ae68b80eb9a6203ae22780eb9b0603ae6cd80eb896603ae25180eb856603ae64380eb8a0203ae1cb80eb853203ae33580eb99fa03ae68980eb9a5a03ae22380eb9afe03ae6cb80eb892203ae25780eb896a03ae71d80eb8b4a03ae73880eb8b4e03ae56880eb98be03ae56680eb840203ae57080eb8b3a03ae10680eb887203ae26a80eb830a03ae0c780eb95aa03ae31280eb856203ae1b380eb9e2203ae19a80eb886203ae2d880eb9f2203ae30380eb81e603ae23a80eb8a1603ae0eb80eb9f0203ae07586cf8b6e1b3e2ac86cf8d121b3e1ff86cf88061b3e21186cf84ee1b3e01086cf821e2c6a303cae10c0f1674303c2b10c0f10c4303cdcb0c0f2b74303c41d0c0f396c303ce030c0f2b5c303c3670c0f3c44303c5750c0f10bc303c3eb0c0f3694303c6450c0f11f4303cb3d0c0f12b4303c5590c0f088c303c51d0c0f38dc303c1d70c0f3954303c4490c0f03bc303ce690c0f3e04303ce430c0f39fc303c5b70c0f393c303c4d90c0f3994303c6070d5116c653585b18a9a16c62ba85b188ea16c61f585b183ae16c6075855884db2b7c136c93304db0acc136c6c504db2b2c136c43904db2b54136c65b04db1674136ccb304db2284136c33504db09b42d8ca6b0b6315342d8c5750b630fac233c56308cf2cf42ac433587ea0cd65398335952a15d2136cf9104db2b7c136c8a104db39cc136cc5f04db2b34136c20104db1674136c20d04db2b2c136c43904db1354136c18704db3414136cad104db0614136c18f04db2b54136c65b04db187c136cdcb04db0acc136cc8704db0d8c136c35104db2b74136c62504db1074136ce5b04db380c136c2b104db24cc136c00504db0d9c136c68f04db083c136cd3904db07dc136cd1f04db362c136ce8704db10c4136c26d066b147419ac0f3066b075c19ac575066b112419ac0eb066b0fac19acf81066b160c19ac2cf066b16dc19ac2d1066b1a2419ac423066b09dc19ac371066b0044022c04515d109b62ce826d856209b6218826d9f2209b6739826d98be09b6566826d840209b6106826d959609b621c826d89aa09b60c3826d9a0a09b6568826d831e09b656a826d8c3e09b66e5826d856609b6643826d86c609b61a8826d95ba09b6312826d883a09b672d826d9c0609b61b3826d8d1e09b6107826d9a7209b60fb826d9a3e09b66c5826d9d0e09b6285826d9f0209b62db826d8d1209b6211826d84ee09b61b8826d802209b6022826d84da0cd619a846788ce16c623185b181d616c62ac85b1858216c61f485b195d20b3a211c029084713e4211c099084719a4211c0330847345c211cd310847113c211cd830847366c211c4b30847128c211c50108470e5c211c299084719ac211ccfd0847344c211cd2d0847111c211cd7f0847365c211c491084712bc211c4b5084738ec211c5a508470ddc211c2110847090c211cd0f084734a4211c445084735ec211cd930847120c211c4ad0847088c211ce37084701cc211ce3508470854211c4a5084711cc211c47908473694211c27b084710ac211c0f50845142e100850b8b3a142e106850b9596142e21c850b89aa142e0c2850b831e142e224850b83ae142e289850b8a1616c623f85b187f6156222dc5b108b51b1e3638ad684eb273c13ac85504e91b3672786cd9c961b3673286cd9cc21b3674086ac8d8f1e3415c46c58c661b163028526883b0be420ec41d15bd062611a8189830206260c486c5841a0e0a361c2470d87176c361c5290d8724cc19946bd8bca2b8235ccad70d7320342cb46b79332295221dc2cb087710ec35bca9905a72b9c169c2d305751ace049821c8abf2b9c2afc2bb0abf2d842af44d3899a134e5b084d28d630e84358c39f14a9117e06a845f81a2117e22f87b88d5f396c357c62309811ab673e86ad85561ab620b86a88d572b9c355c3e90d570b4415d452187ca2ba20f5c1eb0a432df429046a98d121aa631286a99d660eca353c2ab0d4f0ecc353ceb3082f132420bc2a9082f185473b43e395c20f8e20b83e396b2103a1edc3e307b51a960a681dc87b70f6c352c2970d4b000c0e646a395c21a8e1ae86a3873a103a34dcd0f0d37344434dcd050d3703ec147411f8a32047e08f85468d332b8434cc365081d0da62d383699cfe0da626c83699d6a0da673d836989920da6759836986d21a6673b8699898e1a667588699861e1a661b786999e2e1a6678c86999e1e1a661b382a489c73d8c271c4e30d3316dc34cc2b50d3313ac34ccf930d330d8434cc43d0d333d6c11446978c3e2b5234ace770d2b0dac34ac4c70d2b3c5434aceb105491a4e78a869186d63d6a00dcacb003709dc00dc01b06e1039662280e581ca311a340c2990cd504b6567812d95aa04b632e812c8cdb) (ReplayFast.packedGroup 6 0xe441bfc50b06ff08041bfc20d06ff036c1bfc08106ff10e41bfc63b06ff13441bfc36506ff0db41bfcf1106ff156c1bfc3bf06ff3e441bfc0e306ff00c41bfc7bf006f2b3401bc0e3006f09a401bcf81006f396c01bcd8b006f1a3c01bcd1f006f32c401bc099006f19a401bc033006f140401bc397006f0a6401bc66b006f33f401bcd19006f34c401bc44f006f360c01bcd9b006f341401bcd13006f34b401bc447006f35fc01bcd97006f124401bc4af006f12d401bcc5f006f03d401bc0d9006f084401bc243006f1a6c01bcd29006f111401bcd7b006f364c01bc483006f12b401bc223006f38f401bcadd006f107401bce37006f395401bce69006f00a401bc4f9006f12cc01bc00b006f169401bc625006f10a401bc593006f0ac401bc367006f3a1c01bcadf006f1e6c01bcda5006f11cc01bc4a5006f085401bce35006f394401bce65006f3a0401bc4d9006f3ad401bc03706ff043c1bfc06906ff00841bfc52d06ff09dc1bfc83d06ff04dc1bfc43506ff11b41bfc5c506ff09ec1bfc07306ff39ec1bfc28506ff138c1bfc4c906ff07fc1bfceb306ff0a341bfc4ed06ff39841bfcf170d2900de06a87b880632b34018c031006f00dc0b4408186da02062c9808195960206136808185c602061bf808195ba02063d380818c7602061ae80818d4602061a28081826a02061df8081810215ee2bd85c18af2170607182628a172b5c285c5930a172b34285c16b0a171164285c4490a1701c4285c5c10a172b2c285c26d0a1718cc285c6050a170dfc285c50b15b917060b585c186da17062c985c18b822b322d8c16b0b630db42d8c2af0b632b5c2d8c1c30b630e442d8c5930b632b342d8cad50b630acc2d8c2010b6308342d8c18b0b6316c4306c6070c1b1164306c4490c1b01a42e0cb1b0b8305a42e0c0d70b83033c2e0c2370b8307342e0c3d50b8313dc2e0c5490b81181e1008607841a181e21c84d48b83204c16945b1959616c613685b18c6616c630285b186fe16c656e85b18c7a16c6224850b8fce142e2c2850b86621a8a224cad708931e34224cac70b3510462b683d48387070c1c8cacd07232b4413340eb95aa03ae15780eb81d60e4623a8ae6830314040c0c39703030a640c0c66b030336940c0c0f5030311f40c0c0d9030312b40c0c2110303088c0c0c24303031a6c0c0ce37030334a40c0ce4f030311140c0ce65030335ec0c0ce810303364c0c0c4d9030311cc0c0c60d076503ae075818183a20606157818195c206061008181841a060656b81818b3a06061c88181870e060656881818baa06060c084119586104618a82df82fa29720c0cae103032b7c0c0c18105bf167416fc2b105bf3c4416fcad505bf0e4416fc38705bf2b4416fc47505bf10c416fc20105bf083416fc5d505bf3e0416fc1f705bf347c16fcd8b05bf083c16fc18b05bf3e4416fc44905bf063c16fc18505bf10e416fc63b05bf134416fc4d505bf2b7416fce5b05bf239416fc2e505bf2b3416fc5b705bf104416fc2df0a17154c285c5430a171ee4285ca590a170354285c2cb0a170634285c5590a170ffc285c4030a172c6c2e0441195ba104642a84118a8e10460c68a5885bf32cc16fc2b305bf321c16fcad505bf187c16fc50105bf0e5c16fc29905bf19ac16fc59d05bf0d9c16fc2df08230fec208c54908231914208c55916790b7e6e582df8d1e0b7e69c82df99660b7e04c82df8cd20b7e01982df99fa0b7e68c82df9a620b7e22782df9b060b7e6cd82df9a0a0b7e68982df9a5a0b7e22382df9afe0b7e6cb82df89220b7e25782df80520b7e27c82df89660b7e70182df896a0b7e00582df883a0b7e71d82df8b4a0b7e31282df95a20b7e56a82df9ec60b7e56b82df9d0e0b7e56f82df8ace0b7e23f82df81e60b7e0eb82df82060b7e07782df99da0b7e72182df99ee0b7e72982df9a1e0b7e73482df9a520b7e26d82df888a0b7e6bd82df9b260b7e24182df895a0b7e11182df9c6e0b7e72782df9cca0b7e74082df89b20b7e75a82df8b560b7e35482df88220b7e26482df9b4a0b7e73d82df901a0b7e21782df8a9e0b7e73982df9ce20b7e2ca82df8c9a0b7e0a882df914a0b7e3c582de88eb2b5c23acabd07e9112656584498c661ee21c8cacd04d10b7e56882df8c4a0b7e20e82df9ec60b7e74382df95be0b7e25682df84460b7e71b82df9c9e0b7e73282df9d020b7e26c82df9d6a0b7e35482df8b560b7e26482df88220b7e73d82df9b4a0b7e0d282df85be0e462f0852a8303062c0c0c2b303032b540c0c39103032b440c0c18703032b2c0c0c63303032b5c0c0c1810893165c224cb750b290e4656b8391958e1b1a0c0c3ab03031f9c3e040eb95be03ae49980eb81d60606157818195ae060615981818d8a06065658181830e06065688181958e1b1a075cadf01d724cc075cae101d70604075c2af01d506062ce81818402060610681818c76060621c81819596060615986c481d72b84075c59d01d70804075c20d01d7062c075cadf01d72b74075c0eb030313340c0c4d10303036c0c0c345030310e40c0c181072106260c581898962062621c818983120e46568826d959609b6319826d8bc60e42075cadd01d72b84075cadf01d724cc075c17501d73c44075c1f701d70834075c18b01d73a1c075c2b301d71b14075cad501d7)))) (q (q (q (ReplayFast.packedGroup 6 0xde34f80379c0600de1008037841a00de0c58037831e00de0c38037830a00de68280379a2600de6968037888e00de6bf80379b2e00de2488037895e00de25a8037801600de2ea803781ea00de06c8037842200de12180378d3600de6948037888a00de6bd80379b2600de2418037895a00de11180379c7a00de3dc80378f7e00de33a80378cca00de33980378f3600de3d180379b4a00de2398037894a00de10a80379c7200de72a80378b4200de0348037806e01061348a5c806f175401bc503006f0ac401bc4eb006f3d8c01bcae7006f110401bcf11006f2b5401bcadf006f288401bca23006f074401bca73006f162c01bc03700830774020c07b00830d74020c04101032b74040c2751f2101ee573807b89a201ee09a807b846601ee14b841a80d30e7c034c3a105dd010656f80418b8a0106743804186ca01061ae80419d5a010656e80419cb6010620e804190aa010671a80418b0201060398041913e010644b804189de010657580418b6e010608f8041948e3e0201bc009006f04fc01bc0e903ad00c61da8031877e038a017c021005f0abc017cae7005f2af456b402b95ae00ae3c6802b957e166a010cadf004303ac010c2af00432b5c010c1c300430e44010c59300432b34010c20d0043062c010c02100570e7c015c39d00570e84015cadd005709b4015c99900570c54015c031005700bc015c34d005700ac18e402f933200be1d0802f852600ba018cadd00632664018c20100630834018c18b0063178c018c62d00631164018c2cd006310e4268402b959a00ae1ce802b95ba00ae1cf802b872200ae1d0802b933200ae015803185962962015ce8700570abc015cad700572b34015c39d0057396c015ce030057372c015cd8b00571a3c015c20f005734e4015c1f70057347c015c16b005732c4015c099005719a4015c03300570acc015cc8700572b54015c61f00571404015c39700570a64015c66b005733f4015cd19005734c4015c44f0057360c015cd9b00572b7c015c1c300573414015cd13005734b4015c447005735fc015cd9700571244015c4af005712d4015cc5f005703d4015c0d900570844015c24300571a6c015cd2900571114015cd7b0057364c015c483005712b4015c223005738f4015cadd00571074015ce3700573954015ce690057006c015c137005711b4015c27b005711e4015c4a500570854015ce3500573944015ce6500573a04015c4d900570434015c10900572c6c015c39f00570e44015c3a100572664015c3150057062c015c26d0057063c015c18500573e04015c59300571a7c015cf110057082c015c02f005700ac018c78d00632b1c018c44900632384018c53d00631744018c5d30063204c018c80d0063199c018c80f006317fc018c26300631e9c018c07b00631f04018c041006319d4018c67300632164018c41f00630b0c018c5810063151c018c0f3006326dc018c15f029d00ae7c8802b830a00ae0c7802b883a00ae158802b86ce00ae347802b841e00ae69c802b83ee00ae68f802b9b1600ae100802b841a00ae303802b887200ae312802b89a200ae75a802b880e00ae23f802b83ae00ae081802b81de00ae676802b9c8600ae212802b9c9600ae015803183fe00c6730803189c600c626080319cfa00c629c8031899200c6263868a805f062c017c26d005f0614017c999005f0e84017c2af005f2b5c017c593005f0804017c20d005f150c017c2ef005f1adc017cac7005f0d7c017c189005f0ffc2ac402195be0086075802182d60086157802195ae00860e180219a0a00861c880218b2600861b3802198be0086566802195aa008630f80218d3a008634f80219e2200866e580218566008664380219c06008665880218d1e008610780219a7200860fb80219a3e00866c58021831600867438021805e00862ab80218aa6008620780218d3200861ea8021870a00863dc80218f7e0086756802187d60086565802181aa008633a80218cca00863cd80218f4e00862f280218a16008630380218d460086289802195ba008672d8021883a008658d8021821e00860348021804200c629680318a5600c613b80318ef600c641e8031886a00c61e780318b8a00c621180318d1200c619a80318afe00c6539803184c600c62ba80318dd2194a017cadf005f03ac017c5b1005f036c017c16b005f0abc017c1c3005f0e44017c593005f2b34017cad5005f0acc017c201005f0834017c18b005f142c017c081005f0dfc017c3d5005f08dc017c031005f0d6c017c02f006f2c6c0b4403195be00c60c58031841a00c6100803181d600c60b5803195aa00c6157803195ae00c65668031872200c62d8803181b600c61598031838600c621480318a1600c604080318b2600c61bf803187aa00c611b803187d600c621c803189a200c61b280318c7600c656e803186da00c630f80319e2200c66e58031990e00c67018031841e00c669c803183ee00c60718031806200de087803784d200de03480378a5a00de2958037907a00de21a80378cb600de3df80378f4600de01b857b9f2215ee52e857b84ea15ee535857b837a15ee34281dc86ff0abc1bfce0306ff372c1bfc20f06ff34e41bfc1f706ff03ac1bfc16b06ff0acc1bfcc8706ff2b541bfc61f06ff2b7c1bfcad706ff070c1bfcacd06ff164c1bfc18b06ff) (ReplayFast.packedGroup 6 0x17ae236827a87a70f4c56545e9831e085a299c28d0a67399c299c02f0a6739ec299c4170a6739dc299c61d0a67131c299c4ed0a6719ac299cf170a670a94299cf15023f047c299c3610d210be617c85e8801714cc005c68f001717ac005c2f9001500be17c802e8b5717ac34041818d1e06062f5818185f20606299818086d314cc1b4444385f2110e299844281ff1a3c07fc5eb01ff0be407f44258d1e10962f5842486eb17ac1ba41378bd604da14dc5eb053508fe2f5823e842317ac10844bf85f212fa260c2f90981137629984dc851b0be414644f98a6616aa251c2f9094509f62f5827d8d1e09f213dc68f04f503ae07584f98d1e13e227ac68f09eb03ac27a46758d1e35ea337c2f91c6919ae2998eb0806700cc6984099813233f2334c0331a65199e3478d7e8c871a3c6c1462585f238da311c2f91c7518762998eb28c1b14cc75a4607813233ea2b7ce450adf21e4721441d9d021072253cc6f0add0ece62280d880c301840e6416182c22b42039c53300e73954039ce5100e739ac039ce7f00e71364039c00100e70ecc039c073094f3acc253c20b094d105620a8ad08c072c6c13143f3938a0fca2ffc0f5159917ee62285fb963a311a2fbc68319dd115e725841d9cc20f2e29983ca851314e414443cb9cfa1a9a1c7c3df071d03ae01980eb879603ae56a80eb88ae03ae1de8d3880670264019c03301d733ec075c0eb083b03ec68243198856341a17cc41d05f32b7417cc2f906330c6456f43cb9a620f2a04cc0990bd732cc2f5c0db196117a629985e98d1e17a66c585e99a5217a614085e99afe17a66cb85e988fa17a625685e9844617a671b85e980e617a671a85e9842a17a625285e988da17a623985e984fe187218cc3190bd3190c56545d380de07322e8c5eb159517062e285c18c8e17062fb81d082f705ec0e845b9959a09921f0cacf07c303441f0434785de0d1e57383478aee0d1e1168347868e16e616685188b6339942d8ce4b0b633a042d8ce610b6300043564587878e05222bfc6890b6d15ee49d857b8bf6180a136cacb04db1afc136401d84ee007600e83708af314cc2bcc5470af339fc2bcc4d90af3136c2bcce510af30d842bccf630af313bc2bcc6a90af301cc2bcc4c90af3396c2bcce7b0af3188c2bcce4b1ccd15be3318ad48a8f39542a3ce690a8f39ac2a3ce5b0a8f188c72745439b2e11f229fc4ed0a7f0a9429fcf170d25064e42b81928187030c29fc0bf0a7f13ac29fc5b70a7f140c27745339d5a14ce1668eaa8a1719bc26b4407959e101e2938407880e0eaa271c0711599129e72584a78992129e7338e7a84930924568411388ee044e089856088ff03cc19b447b8032075a238c3fb0ac50cc6570833187260cc222cc51d08b311dc2b0442395ce108e06184238a3a107a210cad508432034210c79b084310bc0e2c1c50b31101e49c824687ff274c27843d380860f4e57d803a877316a42ea439181b60e460b282b886ff0f940ae436b8c962b7a1b2cae106cb0d741b2c39d06cb16a41b2c3c7081d0d6e245863a8673083419cc93b0ac10bce06d82f384760bca19ac353081d0cc657083318b260cc61ef83d4860f16a42104187830e0c1e2108ae085d30194174c3b902cd0b9e17382e984760ba6333825285870b9c161c23b05870ae4161c59505872dec29f429981b60a66174859483672b840d9c59d060d06b60d981ac80173694005c099001733ec005c0330017344c005cd330017113c005cd830017366c005c485001712bc005c457001713e4005c4fd001712d4005c00b053338ec14cc50105330e5c14cc681053333dc14ccd0f053334bc14cc447053335fc14ccd97053311f414cc4ad0533088c14cce370533395414cc5a10533036414cc21105330a3c14cc2950533111414ccd7b0533364c14cc4730533129414cc215053338d414cce51053339ac14cc4db03010a4e570829387420a4e566829382b6103a0f5c1eb15b909d61cc837c84672b84119c22d0467103c119c3990811089e3bf8252841b0cc4106c3d3159d04f604a813d866204f609e852684173974105c6231cb507de24a81f7878615720e1c8651595036e06d8acc837f06fc0e1c1c9084d062628f85b8830f2af40c3c33915c105ae33d80d282cf01940b3c06702cf057c0b3c56f15a1057e032815f80e214b20aec58302bb158c0aec4f30a65053e1a2814f899e053e31d814f889611ea08fc36b044d00ce0198d1881d700cc68b4099813219a206dc15d01b72b3c06dc6a101b7059c56b4037806e2b8205ec579094d02063628ace807f00fc565407b885217a2020c18b0b0d00de1da80378ac200de05e83d48053270c2384021804200a631b802983161ee2010c18b00430084014c62f00531f04014c7a515a900865708021804200a2017ce61005f398c017c6af1cb900a6566802984ce2b42010c02100532b2c1c24021855e008656b802195aa0086010802995ce00a64098029805e00a612980298ef600a601580298b5200a66e580298d1e00a66c58029841e00a669c802983ee00a668f8029805200de27c803781d600de0b58037996200de04c80378cd200de0198037856600de64380378c3e00de2808037872e00de14c80378cd600de67e80379a3200de6988037889e00de6c180379b3600de259803798be00de56680378d3a)) (q (ReplayFast.packedGroup 6 0xa960e682a589ee160a120cf1504830904152428d87760d3a017c28d005d174623385d18582174603f86ac8aff1e3415c44f98afe2b9a26fcd0509bf34a426fc29509bf16ac26fc5f7051d0c3e4c2862a854f0aa4153c4df054f3c5c153c30f04831a3c120c241054d13761a284dd83ae137622584ce86b30d64565436f89ba0dba26fc4dd09bd113e27c84de854f0a9c33542838cd20a0a019c033089d171e334844e8133026468a45c38132344a121c6071a2508fe11f82428423084412142ab85561832154c2a90c390896112862285070a0c321444f889e190a140c2810ccd111e223866682bb0574573453d8a7a2b5a1c7c38f15c111662c88458844f089c56b430785660c1a2dfc18b0f710f4e24383d286cb0d94570446788ce2b9a2d5cd210b57079c68f453d901a094a273cd9309cf343c29e43db9dfe0f6e1ed8f0088d311a4273458d9cd216362a38e5c84ff09fc33a456d88a6134a28cc47d0a33364c28cc4ad0a3311cc34844d989b2183225ac4b50c45129e72584a79ca6129e73584a79cca105e73086a88513105c144c2890a31050663681418282129a29fc28f08d90dde62f837689b71aec3dc400189b60006000853f8c2a39fa29ecd290889131e73b84c7882e131e26385198c3a1466335853e89ff169434043b395aa0ece6e583b38d360ece252866e872f14041cbc397076716ac1d9ccf70767090c1d9cced076708441d9c25f0765108e4dd8423939e0772202c1dd080b0b642e14215842a1a4a1e9c18f00f10f3673982f8870701c41a341e983d220aa1acc0670c7d0d1e56683479636043a125c3970b55078e25281e39a1e078e23981e39a52078e2228d92832703540c9c18b03272dbc2e8418795be061e31881928223078c5744103849619b2037c0bf084501ae56b806b80d601be55e8ae680d72b5c035c3d300d72b84035c5a900d70f1c035cacd00d7056c035c2b300d70cc4035cad500d72b0c035c48b00d7061c035c35900d71574035c0f300d701bc035c2fb00d501be56a806f878e01be566806f82b601be06a806f831601be35f806f8f6201be360806f88c201be10d806f85e201be0f8806f8ce201be2c3806f8b1a01be15e806181ba0186270806080d72b5c035c2b300d72b84035c3c700d716a4035c3d300d72b34035cad500d7122c035c35900d72b0c035c55d00d713fc035c18700d71164035c36500d72b74035c99900d7056c035c33100d71efc035c7a700d701ac037c0fd00df15b4037c57100df15dc037c10300df031c037c4e100df1354037c1cd00df038c037c23b00dd040e566810381aa040e58d8103959a040e087810384c6040e03880ef895214aa035cacd00d72b5c035c2b300d70f4c035cad500d72b84035c3c700d716a4035c48b00d72b0c035c55d00d71efc035c7a700d7056c035c35900d71b64035c4ff00d7061c035c45900d70d94035cadd00d72664035c3a100d70e64035c31d00d72964035c0e300d70b2c035c06f00d708ec035c77f00d701ac077cadf01df0d5c077c5c7065501be0ad806f95ae01be06a806f8a7a01be296806f8bc601be565806f811e01be1f0806f8b0e01be33b806f879a01be2ca806f831e01be2df806f87f2098a035c0f300d7122c035c0d500d72b34035cad500d72b84035c36500d72b74035c5a900d70f1c035c15b00d708ec035c83300d701ac037c67100df09b4037c58b00df023c037c38300df102c037c40500df0794037c58700df04bc037c0c700df0754037c35f00df01bc077c11101df2154077c1d701df0b34077c36301df0d44077c0ef0207040c1a3c519068f2ba41a3c07100ad01ae52c806b859601ae56e806b95c201ae1f0806b828a01ae565806b8bc601ae42b806b8c5a01ae295806b868e01ae035865489ff2b34133406b80d613fe06384a887a72b441e9cacd04cd01b62ec806d80da0f4a1dbcae1076f0edc27f42918b560a461cb829185221b8664486dd8c3e036236dc5710acd1326264861c851f084414746d984d22b3236bc00f0085107620e84ee8dab102420c44939a42124e0ed8d1e86772b7c19dc49306770c1419d46cb86b62b72337c46d0cdf0854337c27b0cdf19bc365c2850d973944365c1ff0d951b4e06e80388bfb17f433742b59f260ad2368c2150da319bc368ce510d5d1b3e34586a08d9739ac357436582b60d921ffc6cb07fd1b1656586c586e21b1613b86c580221b1600b8ae88d5f0a34357ce670d5f00bc354ce810d51007600e8aca86ff0d141bf46ad859e2ba2350cadd0d43151c350cf630d430d84350c4ef0d433944350c0730d4316c435046a980020f2a353cb7b0b29129e25381d08d4317140e845e9800e075a1c1c08f070717a41c1468f898e19aa2bfc57f0861189623c868e8447088c312469b9a421a6e2ee8d1e88af2b7422bce5b08af064422b45b195ba16c672d85b18d0e16c222bce6508ad14861f485208d2b12dc2b14443850a110e0ff844388861a56146869584161a56733841c888b111433a46938cde392a348c4a50d0b088c342c2150d0b1894342468d8d6a1a321c1c40507051a3e252868b842a19ba0cbc197084d1a267218689805a33b2342c66f00e51a0e2538c6c8d030a54340c4450d0319d4340cd930d0311cc340c29f0d03088c340c6250d0301cc340c66f0d03085433dc4a51b95) (ReplayFast.packedGroup 6 0x21e28e80878662021e1db8087819a021e21480878a26021e52e80878596021e2078087818e021e04382f189860bc623082f1868e0bc63df82f180e20bc63d382f18a560bc6254860284d701f4135cae104d70f1c135c593082900d601a826b95a209ae5668266806b2b8401ac593006b2b3401ac15b006b0f1c01ac26b006b103c01ac03505e3117c178c77f05e31794178c34705e301c4178c26702c109ae566826b95c209ae1d0826b873e09ae1ce826b95ba09ae35b826b95a209ae566826681bb0acc06ecae101bb0f1c06ecacd01bb056c1784035959a00d61338034810f2b341334035959a00d6245803584d200d6566803595c200d60ad803580fa00d61e380358b2600d623b8035891a00d61988035876e00d6066803587aa00d615980358ac200d62b8803580fa00d65708035878e00d615980358ac200d6566803582b600d6207803587aa00d6043803586ca00d6286803586c600d656e803588aa00d629d8035806a037613580dd8152037606e83118622141e274826e88ab2b3422ac36508ab2b7422acad108ab2b8422ac6c708ab132c22a448d80fa1236570848d878e12362c9841488ef2b3423bcae108ef0e8423bc39f08ef0e7423bcadd08ef1adc23bcacd08ef099c568445d88ee117628e856682d702540b5445585661156566845582b61156068845588aa1176565845d8cee0f8222ac2b308ab2b4422ac4610f7111362e28532887f1a9c15c42d78a0e098a03fc07f05ad109e6948427851e344220ac48b082b0acc2ae4301884e0c061808572816f018c05b440d81aa117204bc08f012f10fc04b430186022b720a4c473029311e40a4cda5029309ec0a4c42b0a7d05160a48145828a1036047826c87cf1b7c676425f81d6097e27e825f8946097e280825f872e097e125825f8132097e687825f8b8e097e697825f9b36097e223825f890a097e6cb825f895e097e23e825f896a097e256825f8446097e72a825f8b42097e1bb825f9a52097e222825f9b26097e239825f894a097e345825f9ca2097e735825f8d5e097e0ff825f850a097e13d825f88da097e147825f826e097e676825f84be31121e2c3eb0ae9078e34581e399ee078a156c7a30c4108663bd821885270614149c18f03ad0866407825280fb2b8403ec07d0433056c566407d843201f603e82938b522b8210cc269159907c677f81f187ce3c02068cad101a31afc068c5e3082901f603e80d181aa034656680d18f72034606881f1959607c635f81f195a2099a03ec07d03e32b5c0f8c2ad03e308e4284407d80fa07c656681f18d4607c61e38ae080fb2b0c03ec07d03e32b740f8c1f104332b8410cc3c704330864149cad105271adc149c91905270a4c1e2c2cd078b0f14206cadf081b1034226c2b3089907c615981f1891a07c656181f195ba07c631c81f18b9207c656881f18d6e07c64cc81f1874207c61e281f195be07c622a81f183e214e623085398f7e14e629c85558a561556271834683e32b440f8c99903e312340f8cacd03e32b0c0f8c23b03e308e40f8c1f10aab0ae42aac0d30aab09b42aac6770aab1ee42aac6b50aab108c2a3c1bd0a8f197c1a34455878e2b82226c0d3089b24ec226ca8b089b122c226c0f30ad1021611a8085810a113626a844d889a115622a85ba8a132b5c284407d8a8e01f62aa807d95c201f603e85e995ba17a656685e9873a17a61ae840e85e31e6c178c6b905e31ef4178c67705e1151e5618547956e151e56b854795ce151e15685478b3e2cea03ec2b300f9142617a8b3a832f1e6c3de407d80fa065e566826480fb01f40cbc3a1032f1adc0cbcad1043101f603e81978a8a065e2aa81978c72065e10c819795a2065e35b8197881e065e0be8197859a065e284819795be065e206819781a6065e49d81979516065e2a881978a8e065e23081978f72065e33f8197832e0cca2a3c2cb0a8f2b5c2a3c23b0a8f0b9c2a3c4b70a8f13e4129440d811e103621f81868433099c566407d80fa08661d082198d6e086656885c880fb155403ecae100fb172403ec40f00fb0d5c03ecadf0a8d00d65688035933200d611d8035846200d60f88035857200d60698035829200d61c280358cee00d603e80358b7e00d601a821884d70374135c0a904d507c611d81f195a207c604781f183e21036565840d843610322e4c2671599151e56885479332151e24685478c72151e2e4854788c2151e1a385478f7e151e27185468b9308ec2e4c2350b932b442e4c9990b930d1c2e4c4e30b9314c42e4c1430bd1061e04a8187811e061e04b8187830e2b2a2a3c52b0a7305342f444ff846a2b4227cca99058110565688415932e105220ec5ef090d02d656e80b58a8e02d600080b59cb602d672880b580e602d673280b58b9e02d6740845681633c44058cae1016302d4058c0b1083b390c20ec135083b392c20ec35d083b132c20ece67083b396c20ecf63083913ae56383ac899f12d427f42b189f20ac2061c0c3056110c621882b0890f13ac15842a9930a1722120c4cf0483121c266411f8a72047e154811f89da047e78b811f8482047a303c4d70c0f2cdc2674487890e0d122f4c1bd084511be2f485dc86e71adc56e42b185620dce2d68372877734b414142a799ee026207bc539054d039662280e5988e039607280f6869f08a41a7c43d08dd))) (q (q (ReplayFast.packedGroup 6 0x39a420b42dd84860b7614382dd84960b7667b82dd9a1e0b7669782dd85060b766cd82dd890a0b7614082dd9b2e0b7623e82dd85420b7625a82dd888a0b766c982dd88e60b7614f82dd8cf61a1216dc0d706f90b5e73382d79cca0b5e1058e4a857b036c1ea42b386ce0ace1ed8ae6852f01d414bce51052f399414bce81052f3a1c14bcadf052f000414bcacf052f0f2c14bc073052f398414bc5c5052f392c14bc687052f0ccc203412b94e60cda01acad5006b04e401ac12b006b091c01a429184ce2b32146cae1051b135c146c571036508ae1eb822a85172b3c145c5db05170c3405d427388120b4a138c0db04e305942ca421b95ba086e72d821b80b61b320e0ca2d0383246452c41b3883206ce590822c82172b84085c35702170f0c085c67902170cac085c10b0831061e1b681cc810f3484043cd1f010f0ef4043c73b010f34e4043417d95c205f61ab81b282db07fc0b6c29d0da105ae570816b863a19f20adc49b02b7112c303411995be04661a98118828b182c0a2c2c9028b2b7c0a2c4890ab905061e183a88253122c094cae70253004c094c01902530034094c34502530d7c094c60702531914094c23d025308c4290411382262b3a092ca55024b1af4209411995be04661e183ae8227091c309410d81b604360b2859680c3018419f4105901a165206ec18d03d5034e0b180d382ae2ba2066c611019b03ec56840659596019603280cd80320de2059c78b0167179c059c8e30167180429140978066025e6cd8097990e025e56780978c3e025e28080978496025e15380979a5a025e22380979b2e025e2488097895e025e25a809781d6025e25980978946025e72d80978b4a025e67b80979a1e025e6948097888a025e6c980978906025e25680978446025e03a80978002025e56e80978cae025e32680978322025e05a80978302025e3458097894a025e0a480978bf60362043c445010f17f405a407f86a201fe24f84d080ef0fa41ea40759caa1632035cac30a7901a61b380699e2215e2030c0e900c319042684015802a2b5a02ec4a3099d00d63d2856a802b0acc00ac015006b2b1c01ac06b006b122c01acabd006b2b9c01ac5ad006b2b3401ac7b9006b00d402ec23b00bb118402ec26715a100d65668035806a01761338ad0806b01f401acae1006b0f1c01ac55d006b2b5401ac197006b1ef401ac561006b03cc01ac5bf006b1ee401acacd006b056c01ac331006b0a3401ac0cd006b0d9401acadd006b116401ac6bf006b086c01ac999006b025c01ac6c1006b2b2c01ac609006b161c01ac061006b0af401ac58b006b0fe401ac03500bb00e402ec04300bb02a42e940358f4e00d6570803582b600d632f8035895200d658d8035821a00d62088262802b2b3400ac267002b2b3400ac365002b2b7400ac015006b2b8401acad1006b1aec01ac77f006b266401ac52d006b01c401acacd006b056c01ac45f006b09ac1a34015802a00d606e8ad4802b2b3400ac267002b122c00ac07d002b2b8400ac307002b01f400ac0f3002b341400acad1002b005401ac429006b2b3401ac0f5006b369401acd39006b00d402ec48700bb2b9c02ec2b300bb2b8402ec3c700bb056c02ecf1100bb380c02ecf9100bb0174034c55d00d316cc034c51300d3031c034c06900eb103403aca5d00eb362c03acf8100eb0f5403ac40f00eb05f403aca2100eb03ac03ac5b700eb0b3403ac07500ef3d8c03bc36500ef143403bc4b100ef130c03bcadd00ef396c03bcadf00ef3a1c03bcf5700ef118403bcc5f00ef0d1c03bc91b00ef051403bc4ef00ef1ee403bc12900ef0a1c03bc07100ef2b5403bcdcb00ef110403bc43500ef0a5c03bc52b00ef204c03bc3f500ef086403bc68d00ef050403bc29100ef13f403bc5c500ef198c03bc41b00ef05ac03bc67700ef036403bc5c300ef128c03bc58b00ef070403bcc8900ef0f8403bc0d300ef171c03bc28b00ef084403bc18700ef366c03bc1a300ef343c03bc48500ef146c03bc52500ef34bc03bc4af00ef05b403bc12500ef111c03bc4b500ef27cc03bcd9700ef169403bc9f500ef11f403bc68100ef0fdc03bc28f00ef1d1c03bc1190bed01d6566807595c201d60ad8075878e01d62148075806a01d6573807580d201d6262840e80bb16a4570401589160056566801584ce005657080158b5200560438014806f059c1a34015959a00565688015881a005603e801595c200561e38015856600562b0801581e60056135801582b6005601b8015881e00561ea8015806a0056573801595aa0056409801587ea00561298015847600563c68015868e0056089801588c2005629d80158c7a0056038801580ba005613980158f7200563df80158a6e005629a801585ba005633b80158f4e005603b801589ca005616d801587c2005603a801580a600560768015802a01fe03f80b384c602ce16b80b381660416082827084d70e84135c39f04d70e741b940878916021e159808780fa021e5708087878e021e2d4855c806b00d4043cacd010f2b84043c3c7010f056c043c593010f09ac043c5b3010f0e84043c40f010f12f4043cacd010f021c178c26715a1021e135808780fa021e570808795aa021e06e80878b26021e566808782b6021e1e38087806a021e2d980878742021e1ea80878566021e2b080878aee) (ReplayFast.packedGroup 6 0x1234058428b88ee0a2e2468310802b00541454097802a025a1b2c36508ed0a5e00a8296829312340a4425f891a097a26fc48d09bd0a3e246828e84231234108424b891a092a1cbc48d072d09b613684768ba70e1423b413d827a11da010c02108ed06062468180880f00542034081802a0202096c0150259174634b84768b9f192c23b42e385c611da2e4c0150cb116fe30f8476824f0054093458d802a176a2c4c5df08ed03fe24680fe86eb12341ba4137891a04da14dc48d053509f6246827c87630ec423b4387870e11da122c24508ed161e1c28476848f091c23b4585870a11da1d5c01507550e8e00a83a2874b0e9423b434b802a0d2a199c33308ed15ce49c84768ad700542c4430d861a11da2b4c0150b09159e5b984768aab182c23b453f926a11da29ec93b08ed14ee30284768a7318dc23b45378ce611da29ac69f08ed14ce34e84768a5318bc23b45278c6611da292c65d08ed148e32684768a2b199423b45098cb611da1f7c01507dd141e00a852889f70054293448195be120624085f289cf0d9c570427f888a09fe13f84e79a72139e1de846c801711dc005c48d00173694005c61f00171404005c24b0017317c005cacd001703d4005c0d900170844005c0990017343c005cd2f0017112c005cd97001711f4005c4ad0017088c005ce5b001734e4005c5c7001713d4005c4fd0017128c005cd9b00171214005c4af001712d4005c5a500172b74005c46f0017191c005c5cf00170334005c19100170c44005c087001510d62a0843489cb2b84272c5a90d450dae00a836b88ee0dae106836b87860dae1b5858489bb11dc26ecad509bb0b7c26eca5d09bb074426ec24709bb288426eca7309bb076c2c544cf802a133e29384c580821ee2261c16515990ce619c8476897b2b1c25ec51115c112c61ee810e8953065c56a44a7873e0c7a24dcae1093716a4286448d802a321a23bcacf00290926568824985b20922237c5c308df171c237c4f508df366c237c4b308df128c237c21108df343c237cd2f08df112c237cd9708df1244237c4af08df12d4237c5a508df11f4237c4ad08df0174237c22308df0a3c237c07308df0664237c68b08df1a6c237c33f0949118656b8461878e094a22fc4fb15a1098e20a826281bf037c3694455878e0ba2226c6c10f710056566801584ca005208ccadf0233125408c41b999de06e60dc8cec8897111c225c281089734e4225c3bd1a5110fe06a8196886b0ff415d44278d16129a19bcad5066f1e6c19bc823066d109668784259a221096683842588560a3a080cacb0203024c080c29302030404212c043084b032423d416d806605b6280816d849605b606c816d842205b604c816d9a5a05b6223816d9b3a05b609b816d9a2205b6694816d888a05b66cc816d892205b6257816d896a05b627a816d896605b6251816d88da05b613d816d9b2a05b6241816d895a05b6111816d9caa05b62d0816d80ea05b619f816d82da106609b841988da106613d8419850a106621284198856369208fcae1023f0d9c08fcf11023d0b7e16f8a54875b0b941d6407d80fa10661c28ace882f0b2c11544158f4e2b52209c52d082714bc209c1a70d490cd65708335873a0cd2152c0cf054b2b9c152c237054b035c1524411819e0d0a206c3a10a290e56282850e836333b40d8c1b119dd066e0cd8395834203320ccc199072b067406642d79ca20b5a01ac62f00690d0e1ca8ae085bb0d0c56b417384ce2b32058c31105b902b605680b082271744573408f811e044a01ac1730069101e3618ace872b164c1ca437b873e0dea115c22b15cd0cae1958aca87ef0e7c5664343878e0d0a0b4c169159902ce34f80b285330fe414c41b383662b82035c06b15ad0f8621f8ad686530ca456b43198b860c6618c82a683cf062c3dc41db83ce076a0a3c7b9028f051c3de43db854201721eac47d07ab120c1eacda507ab364c1eac42b07ab109c222433f84220cfe273814886772b7c19dce870899090619d8ade818b372c062c4a5018b1a2c062ce51018b0b5c062ce81018b0004062cad5018b2b9c062c367018b10c4062c2b1018b16dc062c6af018b07fc062c285018b09ec062c46d018b3484062cd1f018b16ac062c493018b1cec062c743018b115c062c35d018b1374062c241018b031419f41db83b611ba0e2c1c5066d01de570807782ae01da089c0950227024c089c11315bd0f2e11883cb894213521e4cda5079303d41e4c285079304dc2f5431f87920c7a1e3c77f078f2b4414841e39cb6078e07581e389fa078e25181e38b86078e1dd81e39b36078e24281e3895e078e25a81e38b4a078e69681e3888e078e6cb81e388fa078e25681e38446078e03a81e38002078e0ee81e3819a078e0f1821a845b2b84116c3d7045b0ed411643b794460ede48c8a56875f03cc1d7c42f075f2b541d7c66504f10ea656a83a9832e0ea617d83a98cca0ea621084aa867f372c19fc4a5067f1a2c19fce51067f1abc19fc1ff067f0a1419fc27b067f11b419fcd1f067f000419fc4d3067f045c19fc007067f114c19f4373959a0dce62f837381ea0dd21b2cc6f06cb17c4636433f84360eca19dc09306750cae181832b81ae00e2188c2870623092c188ccf70623343c188c29506230a3c188c6dd15a90c1e2568dca85e3394c178ce4b05e3)) (q (ReplayFast.packedGroup 6 0x25e0ce80978e72025e34d80978016025e2158097812e108202dc5bf00b7140402dc24b00b7084402dc09900b7341402dcd0f00b734bc02dc28300b7112c02dcd9d00b7365c02dc49100b712bc02dc4b500b703ac02dc4b300b7128c02dc5a500b71b0402dce8700b72b7c02dc4ab00b7033402dc05b029318240a4c28f0293394c0a4c27f029339a40a4cd93029300040a4c483029312b40a4c2230293393c0a4ce6502933a040a4c2f1029313640a4c68b0293113c0a4c4a502933c5c0a4c149070f13b41c3cd1f070f13241c3c73b070f069473d41938dc6064e32f8193868e064e1cf838682332b2c08ccacd02330e7408cc06702330d7408cc1190327036c0c9c3430327033c1a341198b72046656581198232064e62f81938b7e064e28081938496064e563819385aa064e68281938b86064e566819380ce064e55e81939e22064e70181939f22064e1b381939b16064e07581938b2a064e40681938fda064e3f281939b4a064e1d581939b96064e07a81938a72064e294819389fa064e06c81938946064e10881939a1e064e69781938896064e14181939b3a064e6cb8193890a064e23e8193895e064e2568193896a064e11181939caa064e2d081938c0e064e69c81938f7e064e34681938d82064e0c9856f8bda15be743856f894a15be345856f8ade182e72e860b9332182e134860b9f02182e158860b80e6182e2e2860b8b82182e1728a588c131b9c304c5e10a6115be2dc856f9c0615be6e5856f9b4a15be6c5856f8b7e15be280856f849615be563856f85aa15be682856f8b8615be62f856f81ea15be06c856f842215be687856f9a5e15be225856f9b2e15be23e856f895a15be111856f8f7e15be360856f8bda15be252856f8d1615be16b856f959615be033856f832615be743856f850615be6ce856f890a15be257856f896a15be075856f89fa15be251856f9caa15be2d0856f8a5215be29c856f823215be55e856f9e2215be1b3856f84d215be7c0856f856215be237856f8c8e15be2e2856f895615be0e8856f8ade0bc2303c5b90c0f1654303c7e50c0f1aec3df45159a7205b2287c5b90b3509e612982798fca09e63df82798d8209e61298279843209e61948279857209e62e582799c0609e635a827995c209e6409827995ce09e61b382799b9609e629a82799e2209e662f8279959a09e621682799a0a09e66c584568297372c0a5c5cb02973c440a5cadd0297380c0a5cd8b02972b440a5c60f029726640a5c14b04f3054c13ccc5f04f314b413cc5e704f3115c13cc2790a1f1e6c287c80d0a1f143c28ac5950a2b14540e244578b7e115e28084578496115e2e184579cb6115e56e845781d6115e6d2845781ea115e27e845781b2115e25184578422115e68784579a5e115e22584578506115e6ce84579b2e115e242845788fa115e2578457895a115e25a84578446115e2d2845780ea115e00084578bda115e25284578d16115e728845785ae115e740845785e2115e22b860780b6181e3a081dc8bdb16fc2f6c5010bdb092c2f6c2110bdb343c2f6c4730bdb364c2f6c27f0bdb0a3c2f6c1990bdb1a6c2f6c30b0bdb34e419f45cb8a66172e40885948b7b122c2dec5a90ab9160620e81348afb36943e6441d9ec61076158841d864e10762be841c86f70b2c1bd4081841a02061e1808181022b7a13fc29504fd02ee29c80ba89a70d6c269c35d09a715c40d94183945a060e3cd818394b2060e17d81838306134e38187e2891301c428d43af95c20ebe2c986d4870f0e841c3c39d070f172c56e43538d920d4e29387b8869716f41a5c3af0b290b2655e82dc848b1554122cadf048b0b24122c4890489072e56e81cb85ee072e03381cb86a6072e1ce8324838f071c0e5c1cb09a5087e2f68ad683430f0c19a419f959a067e11d819f85e6067e570819f84d600de0d08037833e00de5668037828e00de2c28037895600de06a8037806e2b2a0d1c54b09c9054656a8151848e054656f815181b605465668151847605462b481518696054606a81518a4e05465398151825605461a38151959605460b981518b1605463d8815180e205462ec81518a5605460a881a3843e068e0d183878b020e1e28d83878246194a10fc5dd043f102c10fc21f070f2b2c1c3c3870c0f161456846059a0a05b207bc0d901ef0a3c07bc46d01ef09ec07bc28501ef000407bc1ff01ef00bc07bc6af01ef39f407bc0f70c0b17d4302c01b01fd180e3f385948c03149c56545fd959a09a20d6c1ad045d15ae1348acc8aaf09a456645518b2e15463f3856a842f155c10bc551042d17ce56682688be31f9c1f745ef8ec617be3f28ad487a3036c1e8c3d1093510be56a842f85da10be11d842f901a10be21785948bd317a4570442f95aa10be21785ef8a2a065a2f5c6950269178e56685e395c2178e09a85e38bc605aa2f4c16b0bd308dc2f1c5210bc703842f1c059021d177e34586cc8bb708ec2edc2ed057115ee566857b87ba15ee02c834682572b54095c5090255123656b848d878e0ae223bc76308ef07dc23bc55515bd11be246846e870b0e1423b44258af611da0b6c48d02d91066246841887ab1234212433f891a0cfa1d7c3af08ed0ea61d48476879312341ea4373891a0f22188c48d06e502ce0598476828b051423b4035806a11da058c4770163) (ReplayFast.packedGroup 6 0x1166e580458b72011670180459e2201167c88045957a01161b3804581ca01160e68045818e01160a48045840a011669c8045808a04a640681298b2a04a61e8812998be04a67c0812982da0ac2022cac3008b0e14022cacb008b2b1c022c48b008b0f0c022c357008b16b4022c1b3008b0f94022c3e9008b020c022c231008b08f4022c093008b08dc022c3d7008b0f7c022c1cd008b031c022c201008b00ec022c305008b16e4022ce03008b372c022c14b008b3414022cad5008b16fc022c501008b092c022c5c3008b0044022c377008b0844022cd0f008b34bc022c283008b112c022cd9d008b362c022cd97008b1244022c4af008b12d4022c149008b0814022cd39008b0f24022c33f008b0a7c022c223008b01d4022c4a5008b1a2c022ce51008b03ac022c4b3008b128c022c359008b396c022c5a5008b3c44022cf91008b2af4022c367008b3694022c129008b1174022c5f7008b0c44022c27b008b0a14022c1ff008b1abc022c2b1008b09a47c0403b868200ee01d804584aa0112094c3c3025316b4094cac702530d5c094c1b302530e14094cacb025308dc094c0930253020c094c3d702530f7c094c1cd0253031c094c20102530d64094c14b0253122c094c129028303040a0c4970283135c0a0c513028309bc0a0c46908c504a66d28129958604a62dc81299c0604a65638129891604a61e181299b9604a61ab8129829604a6682812995aa04a62df81298a0204a612581298b8604a62d68129870a04a6008812986ee04a610881299a1e04a66978129850604a622581299b3a04a66c581299b2e04a62488129895e04a625a8129836604a61eb812987be04a60e68129818e04a60a48129810604a610281299a7204a61e48129867e04a614f8129844604a603a8129894a04a634581299ca204a60758129896604a62518129959604a611b8129812604a6100812986b204a672d81298b4a04a678881299f2204a655e812986ce04a62fb8129862204a613d8129850a04a60ff81298d5e04a6158812984d23e02063cac3018f16e4063ce03018f2b1c063c48b018f0f0c063cdcb018f0d5c063c14b018f3414063cad5018f16fc063c501018f092c063c5c3018f16b4063c385018f0044063c377018f0844063cd0f018f34bc063c283018f112c063cd9d018f362c063cd97018f1244063c4af018f12d4063c0eb018f12cc063c4a3018f06cc063cacb018f08dc063c083018f3c44063cf91018f2af4063c367018f0504063c1f7018f1164063c50b018f03cc063c577018f144c063c42f018f031c094cf8102533694094c12902a717dc0a9c2b102a711f40a9c28f02a712b40a9c27f02a7088c0a9cd9302a701d40a9ce5502a711cc0a9c5a102a712940a9c68b02a739440a9c6af02a707fc0a9c28502a70c440a9c27b02a734e40a9c45502a7080c1bc41338b7204ce7018133891604ce1e181339b9604ce682813395aa04ce2df81338a0204ce12581338b8604ce2e381339b1604ce6cd8133802204ce1bb8133842204ce68781339a5e04ce22581339b2e04ce2488133895e04ce25a813389ea04ce2598133894604ce1ab8133836604ce5658133846e04ce11d81339e2204ce7c8813386ce04ce04f8133860604ce0be8133865e04ce13a813384e204ce7c0813389c204ce4068133856204ce6d2813389be04ce23e8133888a04ce25681339b2604ce111813388e604ce03a81339caa04ce25281338b4204ce34581339ca204ce357813383fe04ce142813384f604ce099815388b2054e2fb831082672b54099c5bf02670524099cc5f06e5020e56180838786020e2d68083958e020e1ab80838366020e1eb808387be020e0a580838916020e25e808389a2020e07480838cf2020e2b880838712020e1c2808386be020e06380838a26020e5658083830a020e0498083846e020e1ac808382a6020e2318083843a020e2328083810604ce099819d80760676054826e82a72b2c0a9c09302a72b1c0a9c48b02a716b40a9c45502a708140a9c20f02a712f40a9c4d102a703a40a9c32b02a7125c0a9c1010399052e563814b8916071a008cacb00230d5c008c1b3002308dc008c3e500230f5c008c3df00230074008c01b00230dc4008c277002305f4008c1cd002300440a5c01702970c0c0a5c0d3029709d40a5c23106bd052624581499a3e0526249814983de0526268814986be1b6a02ec26700bb2b0c02ec03100bb0f0c02ec38500bb2b2c02ecd8b00bb016c02ec16700bb0f0c02ecd8b00bb2b5402ec5bf00bb0ed402ec3bf00bb16e402ecadf00bb2b3402ec0e500bb317c02ec0d900bb016c02ecdcb00bb140402ec24b00bb084402ec09900bb341402ecd0f00bb34bc02ec28300bb112c02ecd9d00bb365c02ec49100bb12bc02ec0eb00bb12cc02ec36700bb3c4402ec5cb00bb380c02ece8700bb266402ec58500bb02cc02ec60f00bb14b402ec11900bb054c02ec5e100bb396c02ec7bf00bb052c02ec1a500bb1f9402ec57d00bb113402ec3ff00bb09c402ec47d00bb035402ecd3900bb043c02ec05d02930c7404bc01b026d016e682805b86ce016e2dc805b9e22016e56a805b95be016e62f805b959a016e2e5805b9b96016e701805b9d0e016e360805b8ea2016e35f805b9a72016e08c805b95ba016e72d805b9332016e059805b80b6))))) (q (q (q (ReplayFast.packedGroup 6 0x123408ac5db022b0d6c08ac115035f10e40d7c539035f14a40d7c217035f023c0d7c63505bd015e2dc8057959a015e133805795a2015e06380578916015e23a805795ce015e2c8805780be015e0e3805781aa015e29380578a72015e29480579596015e100805780ae06be2f981af958606be3df81af857206be2ed81af831606be38b81af8c9e06be16f81af801e06be047804280af16e402bce0300af16fc02bc50100af092c02bcacd00af099c02bcd0500af170c02bc0f100af015402bc05100af014c02bc04900af071c02bc52700af1b1402bcc5f00af08fc02bc13700af344402bcd2f00af0a0c02bc44b00af367402bc27f00af366402bc49100af362c02bcd9300af120c02bc2a100af12d402bc0eb00af0a8c02bc4a300af012c02bc31300af394c02bc5a100af2b4402bc0c700af2b2c02bc3d300af14a402bc53900af067402bc0d500af122c02bc47500af2b9c02bc05f00af00fc02bce8700af2b7c02bc1df00af3e4402bcdcb00af12b402bc22300af393c02bc057035f04640d7cae1035f3c440d7c1af04eb08ec13ac59504eb172c13ac80d04eb203c13acda504eb09a413ac47304eb3e0413ac4a504eb0ac413ac68b04eb0b5c12ac07304ab0bc412ac1a504ab02cc72e41af80aa06be02881af80a606be02481af8d8a06be56581af891606be57381af8b2206be02581af862606be22d81af86b606be31e81af9f0206be21c81af868a06be15881af836206be00781af84fa06be01e81af88f206be19181af894a06be72e842680af16e402bce0300af16fc02bc50100af092c02bcacd00af099c02bcd0500af170c02bc0f100af015402bc05100af014c02bc04900af071c02bc52700af1b1402bcc5f00af08fc02bc13700af344402bcd2f00af0a0c02bc44b00af367402bc27f00af366402bc49100af362c02bcd9300af120c02bc2a100af12d402bc0eb00af0a8c02bc4a300af012c02bc31300af394c02bc5a100af2b4402bc0c700af2b2c02bc3d300af14a402bc53900af067402bc0d500af122c02bc47500af2b9c02bc59100af017c02bc03f00af3a1c02bcadf00af077c02bc5fd00af0ae402bc48d00af165c02bc5db00af1ae402bc21900af3e0402bc78b00af34e402bc81100af0d6c02bcda500af0ac402bc1a500af10e402bc34500af2c6c02bc68100af003c02bc1af00af3c3c02bc03d00af015c12ac3210c7908062dc8201959a0806133820195a208060638201838e08062938201959608061e9820181aa080623a820195ce080602f820184aa08066e5820084ab2b2c12ac59104ab16e412ac03f04ab2b7c12ac53d04ab2b0c12ac59704ab176c12ac7e704ab0d6c12ac50704ab10e412ac34504ab025436b42018b7208067018201959a08066c5820184ce0806682820181e2080602a820180a208060298201809208060e382018a4e080636282018b7e080628082018496080662f8201847e080609b82019a22080613f82019b2608063cd82019b4a08062398201894a080634582018b8608066978201889608066cc82018906080614f82018446080613482019f0208063d18201850608066ce8201892208061508201896a080607582018546080625182018096080618982019ca608062d0820195a2080606382018916080623a820195ce080601f82019d0e080656f82019f22080615882019e22080616b82019c9e080603a82018a52080629c8201833a080662f82018a4e080603982018d5e080617882018b8a0806323820183fe080672e82018666080616c820185ca080616f820194b2080608c82018b82080620c820187fe34e20e3c5b9038f2b340e3c267038f2b440e3c475038f2b9c0e3c0c7038f16fc0e3c03f038f2b7c0e3c3ab038f1ef40e3cdcb038f1f9c0e3c7f3038f16540e3c597038f34840e3cae1038f0f1c0e3cac3038f0e140e3c269038f0d9c0e3cd39038f3e440e3cf81038f0ac40e3c5b9038f031c0e3ce03038f2b340e3c2d5038f34140e3c055038f01440e3c053038f01240e3c6c5038f362c0e3c0f1038f3c440e3cc5f02d906863f38ad482332b8408cc35d02332b0c08cc5ad02332b5408cc4930233347c08ccd21023304640d0c23b034315b408b419d89ce06762208ae681e33114078c0f1188d054e62f815381ea05b208ac53d022b1ef408ac55115a900fe2dc803f822a00fe247803f807e054e5688153846a054e0a98354807f2b8401fc3c3007d054e08a8153959a054e0a9819d95a20676566826682a7031c0a9c0db02a7068457041158b522b8201fc5a9007f00fc08ac335159900fe2d4803f81b600fe247803f86ba00fe2c2803f959600fe17b803f812600fe1a0803f82a600fe179803f898600fe363803f81d200fe31d803f8c7a00fe08a803f88a600fe01f81d682a72af40a9cae702a70114566414187c22b9a01fc293007d04a62c8863a818f2b1c2bf408388462a2a022cac7008b020c022c23d008b08c4022cac3008b0f0c022c5ad008b0d5c022c1b3008b0fa4022c3e5008b052c022c48b008b2af4022c385008b2b2c022c093008b08dc022c045018f0c0c063c133018f00ec063c2031a7101162d68045958e01165618045891601161e18045870a011600880459b16011604180458476011656a80458b7e01161ab8045829601166828045836601161eb804587be) (q (ReplayFast.packedGroup 6 0x2b7401ecacd007b042401ecac7007b2b4401ec78d007b143c01ec0d1007b2b2c01ecacd007b035c01ec0cf007b036c01ec03d00af00fc02bcae700af204c56a403f89ee061a01ecac7007b1e3401ec50f007b0fe401ecae1007b036c01ecacd007b00f401fc409007f0db401fc593007f05ac01fc03f00af204c56a403f8972160a01ecae7007b204c56a402b94ba00ae165802b84c61ef2013cacd04cd003e566800f80be003e007802781b6009e5708027873a009e0158027804e00f60c5803d89ca00f62d4803d86ba00f61df803d807a00fe0b4803f81aa1ee2015cacd0057003c015cae100570e74015c0db0057012c015c0490057014c015c5ad00572af4015cac700572b9c015c2d500570db4015c4e500570d74015cad100570efc015c13500570e14015c5e91595009e5668027804e00ae5688266804f122c013c053004f0124013c00f004f161c013cacb004f2b34013cae1004f0e74013c0db004f16e4013c04b004f1394013c5a9004f0d74013c3bf004f0ed4013c135004f17a4013cae7004f009c015c23b0057166c015c81315a9009e007802795c2009e566802781b6009e2728027876a009e2c380279596009e1ce80278b52009e1ae8027877e009e024802780a6009e0258027826a009e2f4802795ce009e2dc8027804e00ae015803f90262b52013c00f004f2b84013cacd004f036c013c4e5004f0efc013c587004f2b2c013c05f004f0e74013c5a9004f0d74013c03d004f05a4013c0cf004f17d4013c0d5004f1134013c049004f014c013c04b004f0ed4013c135004f17a4013c487004f2b9c013c055004f0144013c6c5004f17f4013cf81004f317c013cf11004f16e4013ce03004f362c013c0f1004f3d8c013c2d5004f1334013cd05004f114c013c619004f189c013c027007f156c01fcf91007f2b5401fcdcb007f16dc01fc5bf007f0b7401fc51509dd009e007802795c2009e2d4802786ba009e266802788a6009e566802780be009e1ce802781b6009e2728027877e009e01e802782d2009e06a8027889a009e30c802785aa009e682802786b6009e2c380279596009e06780278bea009e024802780a6009e0258027876a009e09a80278bd2009e5738027841a009e02a802780a2009e36280278bfa009e7c0802798be009e78880278a6a009e2dc80279c06009e6c5802781e2009e01f802795be009e0ef80278b9e009e56a80279b96009e2df80278432009e16e80279026009e15680279a72009e0b68026807b0384170402795ce009e2b48027889a009e1d28027874e009e20e80279296009e20d802794ca3e42007cad5001f16e4007cacd001f362c007c0f1001f017c007c03f001f3a1c007cadf001f012c007c049001f0144007c053001f0c4c007c1df001f0154007c267001f2b44007cd05001f031c007c475001f2b9c007c431001f1644007c48b001f015c007c517001f161c007cf81001f2b2c007c6c5001f0454007cf91001f0ac4007c5b7001f01a4007c119001f2b84007c39d001f0d74007c15b001f06bc007c00f004f00f4013c021004f0a4c013c439004f0614013c18f004f1164013c129004f0b0c013c15d004f0ff41a3400f95c2003e1b3800f86ba003e788800f8b72003e701800f8b7e003e280800f8496003e2e1800f86ee003e108800f9a1e003e697800f8506003e225800f9b3a003e6c5800f81d6003e6cb800f8922003e151800f8946003e245800f8b22003e078800f807e003e743800f95be003e025800f8092003e028800f80a6003e189800f83be003e0078027804e040e1af810399da040e11d8103851e040e2ca81038b96040e62f810384fe040e4068103901e040e13e81039b26040e6d2810388f2040e14281038906040e14f8103853a040e1508103844a040e11181038d16040e729810385ae040e2d08254807b2b3401ec5b9007b099c01ecad1007b11d401ecae7007b015c01ec587007b2b2c01ec1df007b012c01ec049007b014401ec053007b0c4c01ec03f007b2b7c01ece87007b03c401ecd8b007b341401ec0c7007b164401ec48b007b145c01ec055007b1b1401ecf81007b045401ecf91007b0ac401ec431007b16dc01ec069007b2b8401ec35d007b06bc01ec367007b0e7401ecf11007b046401ec5bf007b380c01ec05f007b010c01ec03d02070bfc081c2fd020709bc081c4e9020704c4081cb1b0207043c081cc5f0207049c081c1b302070ebc081cdcb02070f5c081c16d020704b4081cd390207040c09ec20706bd049e04a812795ce049e2c88127841a049e09e81278a82049e1da812787fa049e09381c78a0e071e29c81c788ce071e04781c78a4a071e1a281c783f6071e08181cc835f041c20840699c0601a62df80698a0201a612580698b8601a61bb8069842201a668780699a5e01a61418069889601a66ce806981d601a66cb8069892201a61518069894601a623a806995ce01a60638069857201a62cb80698d7201a610c806998be01a63c58069902201a66d28069826e01a60d2806988fa01a613f8069854201a618380699b2601a625a8069844601a623980699ca601a603a80698cf601a62d080698d1601a6725806985ae01a61b480699cc201a672e806980d22b8208ac587022b2b2c08ac5b9022b031c08ac48b022b11d408acae7022b164408acac3022b) (ReplayFast.packedGroup 6 0x96125802584ce009668280258b860096012802b891a00ae69c802b8b8e00ae6cd802b890a00ae6e5802b895e00ae25a802b95aa00ae2df802b872e00ae687802b9a5e00ae223802b9b2e00ae23e802b895a00ae111802b9caa00ae03a802b801e00ae72d802b81d600ae151802b894600ae2d2802b8b2e00ae408802b804e00ae016802b95ce00ae1b0802b886200ae568802b857200ae3c5802b87f200ae2ed802b95ba00ae4cc802b84d200ae7c0802b80aa00ae028802b809200ae029802b891600ae52a802b8b0e00ae16f802b879e00ae48d802b95c200ae565802b8d8a00ae1b3802b8b3a00ae02c802b826e00ae13f802b80de00ae6c9802b88e600ae062802b9f2200ae01580699a4201a63f280698f7a01a63df806981aa01a62948069831601a63608069811e01a601c80698c3201a60978069808601a618480698a9a01a600682728057017c015cacd0057099c015cd0500572b44015c2650057380c015c26900573e04015cd8b00573694015cc5f0057009c015cf630057003c015ce5b0057097c015c02b00d313bc1a7402d959a00b6132802d804a00b623a8ad480573694015c0f100570a1c015c24b0057170c015c5c70057366c015c485005712bc015c4b5005734b4015c4470057365c015c47d005712b4015c223005701d4015c0d900570cfc015c4a500571a2c015c2d700573a04015c373005707fc015c02f005739f4015c2ab00570a24015c4c100571a2407f4025959a0096133802595a20096570802584d60096566802584ce009656880258b0e0096565802580b20096012802b81b600ae007802b95ba00ae4cc802b84d200ae025802b80a600ae024802b80aa00ae073802b8af600ae087802b800a00ae06a802b94aa00ae3de802b85ca00ae3d28ad4804b3c44012cae1004b036c012cc5f004b2b34012c0f1004b0a1c012c24b004b017c012c267004b3414012c5c3004b362c012c0eb004b2b44012c265004b380c012c269004b3e04012c04b004b014c012c049004b0154012c0e7004b3694012c027004b003c012ce5b004b2b74012c1fb004b026c012c0a1004b0344012c393004b17d4012c069004b2b9c012c431004b1024012c32d004b05f4012c0fd004b00b4012c02500572b7c015c20d005733b4015c10f005733dc015c0d50057343c015cd2f00570a0c015cd9b00571214015c2a30057128c015c5a3005700ac08acf91022b16dc08ac103022b34e408ac227022b155408ac569022b068421b402b959a00ae133802b95c200ae568802b933200ae134802b862a00ae3dc802b805604562458115923604560c5811585ce045656a8115848e04562ad836a80d32b84034cacd00d30e4c034c0db00d3099c034c00f00d32b74034cad100d32664034c26900d3012c034c05300d30124034c05500d3039c034c069022b01f408ac3c1022b2b2c08ac059022b043c08ac0d5022b1ee408ac147022b12ac08aca6102132b84084c49b021316a4084cadf021310940414069814201a65708069813601a62fa8069959a01a61c9806981a201a60fd806981b601a6078806980be01a61338069801e01a656e806995a201a6025806980a601a6024806980aa01a607380699b4a01a601380699cb601a60ef806980a201a67c880698b0e01a624d8069959601a6362806995be01a6743806980b201a6087806981aa01a6034810990262b52034cacd00d30994034ce0300d3362c034cc5f00d30a1c034c24b00d3099c034cd0500d3170c034c11b00d30844034cd0f00d334bc034c28300d3366c034c0eb00d31214034c2a300d3128c034c5a300d32b44034c44d00d33c44034c53500d314cc034c0db00d32664034c26900d33e04034cf6300d3143c034c22700d31dec034cd3900d30694034c44700d3169c034cd9700d311f4034c2a100d30c1c034c4b500d3088c034ce4f00d301d4034ce6500d339fc034ce7b00d31364034c4c900d313b4034cf1700d30dbc034ca5500d31ee4034c14700d3246c034c70300d30c9c034c36500d333bc034c4ef00d30a2c034c31100d316dc034c44500d309ec034c0690213364c084c47902133984084c67b0429040e14381038496040e67b81039a1e040e69781038506040e14581038502040e6ce81039b2e040e2488103888a040e6c981038906040e1508103896a040e72981039cd2040e000810381c2040e23981038446040e33d85de81db33bc076cced01db10ac076c1a915a1038614380e18496038667b80e18516038668780e19a5e038618380e18502150a068ce4501a30c6c721405f8bfa017a034cf1100d33d8c034c48700d30ad4034c36100d305f4034c43d00d32b7c034ce8700d308a4034c1a5098d017e034805f80be034656a819680d3003c034cadd0c71017e566805f80aa017e029805f8092017e293805f9596017e02c805f81aa017e2dc805f8096017e570805f80be01a6568806981ce01a63ea80698b2e01a60b4826a80bf2b34133403d81d600f614a803d850200f66cb803d892200f6151803d888a00f66c9803d89060f6a013cacd004f03b4013c03d004f009c02fcacd00bf003c02fcadd00bf016402fc0d11595015e155811e807b009c01ecad1007b2b1c01ec78d007b00f402bc5b9057100f6563803d959a00f6570803d807a015e0b484a6807b009c01ec00f007b))) (q (q (ReplayFast.packedGroup 6 0x126024805180a2014e1e1805395be014e4df805388261efa028c6a300a31584028c0db00a30a340a04049848a01260d380498ec601261858ad4804f2b74013c5d3004f2b2c013c7bf004f2b34013c14d004f104c013c39d004f072c013c067004f17e4013cadf004f0c94013c53d004f1554013c301004f07243b140258a7e00962848568801b0034570400f901e003e3bd8594801b2b54006c00d001f06e4007c053001f0124007c055001f2b34007cda5001f01a4007cc5f001f14d4007c533001f036c007c0f1001f0094007cac3001f3e44007c5b9001f380c007c05f001f3c44007cd8b001f16b4007c027001f003c028cadd00a3014402cc08700b3143402ccadf00b33a1c02cc26d00b3016404dc269013705cc04dc34701373e0404dcd050137035c04dc0cf01372af404dc38501370ac404dc5f501371b1404dc04b1b95021e00680878372021e6d2808780d2021e62f80878a6a021e2998087959a021e0788087804a021e56180879f22021e2dc80879c06021e02f80879e22021e6c58087804e021e007808780aa021e02880878092021e0298087873e021e7c08087957a021e1c280878562021e57380878d8a021e1b38087808a021e133808795be021e74380879a0a021e6e5804b9cb6012e143804b8496012e153804b99ee012e2df804b81b2012e147804b9a22012e697804b8506012e225804b9b3a012e075804b890a012e151804b8946012e6cb804b88fa012e150804b896a012e2d2804b84fe012e6c9804b88e6012e14f804b8446012e03a804b8002012e14d804b894a012e043804b8d16012e13e804b9ca2110a006c025001b2b0c006cacd001b2b54006c05f001b0b8c006cacb001b026c006c0a1001b0314006c027001b01a4006cabd001b3e44006c39f001b3e04006c2b1001b16b4006c0f1001b0154006c053001b0124006c045001b317c006c5bf001b0364006c79b001b20dc006c83d001b362c006c04b001b039c006c267001b095c006c25d001b0984006c22b001b0c74006c00d0197032c076c52501db1664076c05b0f7d031606a81968143017c050cacd014301a4050cad501430b8c050cacb01430164050c0db01430d1c21f409b804a026e55e8ae680d30094034c06901372af45734069804a01a655e8069814201a6013806980d2026e1ab809b8862026e566809b804a026e561809b9f22026e133809b84d2026e682809b9f02026e158809b8b6e026a050cacd01430094050c00f0143017c050c027014301a4050c35701432b7c050ce87014310c4050c367014303c4050cac301433e44050c5b90143380c050cf110143362c050c0eb0143396c050c05501430144050c0490143014c050c0ed01432b54050cdcb014316fc050c80d01430b8c050c50101431654050c6c50143092c050c3c701430ddc050c319014333dc050cd3901430f54050c5c7014334bc050c44b0143366c050cd97014312cc050c4910143128c050c4af014312d4050c5a501430284062c539018b14a4062cc5f018b0a6c062c445018b364c062c483018b12b4062c223018b031407fc5b701ff1a8407fc68b01ff129407fc47901ff09ec07fc31101a3099c68240c59f02155a050cad5032d020606a810e80d310c4034cacd00d303c4034c02500d32b0c034cf9100d316e4034c02700d3017c034cf1100d3003c034c05500d30144034c04900d3014c034c06901030f0c040c08101432b7c050ce8701431b14050c0a1018b3e04062c14b018b0ac4062c5b7018b3414062c0c501a303b4068c4a901a3362c068c46b01a3092c068cd0501a3170c068ccf701a3343c068cd2f01a30a0c068cd9b01a30d9c068ce0301a303ac068ce5b01a314e4068c52901a3317c068c28b01a3046c068c28101a30a3c068cd9701a31244068c2a301a3128c068cad501a3372c068c5bf01a309fc068c80d01a312bc068c37501a3364c068c59501a312d4068c48301a30f1c068c5a501a312b4068cd3901a3088c068c27b01a3189435040c58786026a050cacd04d101a62ab806980d2028601380a18916028601280a19586028656a80a18b7e02866e580a18b5a028656680a18366028621880a186ce02867c880a18b72028670180a180be028678880a19b16028602a80a180a2028602480a180a602867c080a1870a02860a580a1856202862db80a18d8a028668280a18136028640680a18b2a028611d80a1878e028633c80a19a7202860a481528137003c04dce5b013716e404dce030137372c04dcd8b013703ac04dcad5013716fc04dc5010137092c04dc5c30137015404dc0510137014c04dc0490137017c04dc38501371b1404dc3770137084404dcd0f013734bc04dc2830137112c04dcd9d013712cc04dc4a30137365c04dc491013712bc04dc4b50137169404dce8701372b7c04dc36701373c4404dc02701372b7404dcda5013706e404dc47d01370a3c04dc4ad013709fc04dc2230137364c04dc0750137395404dc4730137000404dc4a501371a2c04dc297013701cc04dc21b0137155404dce730137191c04dcd39013722cc04dc4ab013713c41d94069804a01a65668069808a017e566805f95a2099a016c29304390096788802480572b54015c27f0057185c062402580be0096566802584ca009670180259b4a00966c5802598be00960788025850e) (ReplayFast.packedGroup 6 0x364024c019009334e4024c01100932b7c024ce030093372c024cad7009308d4024cd050093362c024cacb00932b44024cacd0093038c024c07b00931474024c48b00932b84024c36700933c44024c0d500930124043c5d9010f0d74043c3d3010f0bcc043c15b010f0464043c1d7010f00740a94011846a004656880119a0a004602a801181f2004656680118916004656a80118b7e00466e5801195c200461b380119e2200466c580119c0600460fb801187860046008808783de021e68f816c809314e4024c529009301ac024c055009303e4024cad5009316fc024c0d900930064024cd390093380c024cdcb00933694024c5010093092c024c23500933414024c5c300930844024cd0f009334bc024c2830093112c024cd9d00931214024c4af009312d4024cd8b009303ac024c4fd0093128c024cd97009311f4024c4ad0093088c024ce5500931684024c23b009301b4024cad100933e04024cf9100930ac4024cacd009301ec024c431009316dc024c48b00932b84024c36700933c44024c049010f07bc043c549010f347c043c33f010f05b4043c4a5010f0044043c68b010f3a1c350404995ba012629c80498a52012656a80498b7e01262808049849601266e5804995ae0126570804986ce012678880499b160126701804983ee01262ae80499d0e012635080498d1601262528049867e0126690804980ba09e200cce030033372c00cc06b0033369400ccad5003316fc00cc5010033092c00ccad7003308d400ccd050033170c00cc2110033343c00ccd2f00330a0c00cc44b0033367400cc485003312bc00cc4b50033362c00cc0eb003313f400cc4a30033365c00cc47d003312b400cc2230033395400cc5a100332b2c00cc055003308ec00cc06d00332b4400ccf8100333e4400cc2b100332b3400cc0e3003301ec00cc51d0033172c00ccae100330d9c00ccf110033081400cc2070033080c00cc3bd0033051400cc6bb00330ba400cc1f700332b7c00cce870033141400cc0870033035400cc5390033010c00cc01900932b74024ce5b0093183c024c3ff009302cc024c99900930934024c0cd00930584024c28f009304740244019873a00661ae801987a600660b4801982b600660eb8019880e006600c8348810f2b44128407b959a01ee56b807b847601ee570807b846a01ee568807b871201ee2c3807b9c0601ee6e5807b80d601ee6d2807b9b1601ee56a807b8b7e01ee280807b849601ee682807b8b8601ee245807b8aca01ee102807b9a7201ee2e3807b9b3601ee242807b895e01ee25a807b83de01ee68f807b9a5a01ee223807b9b2e01ee23e807b895a01ee111807b80ea01ee075807b89fa01ee251807b9caa01ee2d0807b800201ee02a807b877e01ee07c807b846201ee11e807b86ce01ee788807b80f6021e14c808782ae021e1fe80878ac6021e24f80878d8a021e62f816c80f7159403dc20500f734e403dcad500f716fc03dcdcb00f7317c04d406b847601ae56b806b80da01ae570806b9b1601ae075806b9f0201ae701806b862e01ae03d806b9a7201ae03580879f22021e04380a1958e028615880a195aa02866e580a18916028611a80a18b7e028640680a195a2028668280a18a0202862ca80a18b0e028621580a18496028606d80a1959a028615380a199ee028662f80a181ea02862e380a19a1e028606c80a1851602866cd80a19a5e028622580a1888a028625980a19b2e02866c980a18946028624880a18906028625780a1895a028625a80a18446028603a80a19caa02862d080a18002028605080ad871202b61df809a81432b5c050cae101432b44050c31701432b9c050cacd01430114050cd8b01430d2c050c05b0a9d026e06c809b8a02026e125809b846a026e682809b95a2026e573809b86c2026e036809b9f02026e218809b9f22026e2db809b95c2026e1b3809b9e22026e6c5809b80aa026e701809b8aca026e0f7809b9a3e026e0b6809b867e026e00d809b894a026e0e6809b8812026e0b5809b8d16026e25b809b9ca2026e0568558810f0ca456a406b847601ae0358ad480f708ec03dc20900f7081403dc07b010f01ac56a407b95ae01ee2b2807b869601ee3a8854e80db2b3413440698b7e2b5202ccae100b32b9c02cc40900b3157c02cc37b0bd5015611d805595ae015602a805980b201a6129806990262b5202fc26b09fd016656b8059957a015657080558476015656b805580aa01660518059813a016657380598812016602c805f8586017e2b1805f959a017e570805f876a017e051805f813a017e204805f896e06ca02ccae100b3028c02cc09d00b32b9c02cc40900b308ec02cc05500b3036c02cc22d00b312dc233405595ae015628f8055831201565738055957a166a029ccef00a733b4029c1b107e1014656b8051959a0146246805195c201464cc805195ba01461ce80518bca014606d8051878e014621480518b0e014635d805189160146565805182ce014615b805180f6014617e805189ca01462d48051877201461da8051826a0146103805184060146057805187ba014603681cc8093069417c4027932a009e4cc802795ba009e4c78027834e009e38680278e0e009e38880278e26009e214802795c2009e1ae8027804e012624580498b5201261dc8049959a012611c8049840a)) (q (ReplayFast.packedGroup 6 0x2b0c03cc19f00f32b8403ccacd00f3017c03cc2f300f3015c03cc98500f30b6403cc10900f329a456a405795ae015e0368057846a015e568805780fa015e56580579586015e0cf80578476015e5708057959a015e02f805785ce015e179805794ba015e02b8079821201e61e08079837a01e657380798bd601e632f8079846e0d1a02bc06d00af2b5c02bcac300af0b7c02bc31500af08d402bcad100af297402bc07d00af2b2c02bc23b00af0ae402bc53300af2b8402bcacd00af017c02bc2e700af0bcc02bc50f00af015402bc43b00af2a6402bcae700af0b0402bc23700af12dc02bc34700af012402bc16b00af019c02bc65f00af000c02bcadd00af056402bc1bd00af0b9402bca6b03d100be25d802f932a00be1ec802f876200be52e802f81e613e2008cad7002308ec008c011005f2b9c017c01915a9004603680119f0200467c880118476004656b801195aa004600c8011886200462db80118b7e004628080118496004670180119b160046075801180d600466d280119b96004627e8011894600462e5801195c200461b380119e22004602a8011847a004611a80118462004656880119a0a00462e180118b0e00465658011802200be563802f818e00be265802f897600be179802f85ce00be10c802f8a6a00be566802f854a00be62f802f81ea00be06c802f842200be687802f9a5e00be225802f850600be6ce802f9b2e00be242802f88fa00be257802f895a00be25a802f844600be03a802f9caa00be2d0802f809200be0b5802f81c600be001802f803600be2ec802f826e00be56e802f84fe00be6c9802f88e600be252802f8d1600be16b802f9ca200be740802f805e015e10680578786015e56f80579d0e015e05a805789b2015e02b807983fe01e6142807980f201ee13e807b86e601ee676807b833601ee0cc807b9a7201ee1f9807b840a01ee0a2807b8d7601ee1ff807b88ee01ee0df824880f32b5c03cc2f300f32b8403cc05500f3348403ccd1f00f3079403cc05f0bc5015e570805786ce015e788805786760eb2017ce03005f372c017c06b005f3694017cad5005f16fc017c501005f092c017cad7005f08d4017cd05005f170c017c06d005f08ec017c019005f0044017cac7005f317c017cad1005f031c017cacd005f03d4017c0d9005f0844017cd0f005f34bc017c283005f112c017cd9d005f1214017c4af005f12d4017cd8b005f365c017c47d005f12b4017c223005f01d4017c587005f0bcc017c055005f132c017c049005f05ac017c01b005f04dc017c27f005f364c017c473005f1294017c68b005f0b5c017ce81005f2b2c017cae1005f0b9c017c4bb005f0a94017c0e3005f1764017ce5b005f2b74017c535005f0864017c231005f08f4017cf81005f3e44017c431005f16dc017c5cb005f0d9c017cf11005f0034017c5bd005f06cc017c205005f07bc017c521005f34e4017cd1f005f0784017c16d005f0dcc017c191005f07fc017c02f00af130402bce7d00ad01265708049813e01261df823280332af400cc8130a1d00460368011846a004656880118b0e004657080119f2200467c080118562004603d801181e6004628e8011802200661df80198b7a0066102801983de006669c80199a3e006656680199c0600666e5801980d600666d2801995ae00666c5801995aa00662df80198a02006612580199a0a00662e180198b8e00666cd8019890a00662578019896a0066075801989fa006625180199a5a006622380199b2e006623e8019895a006611180199caa00662d0801980ea006611d801980da00665708019877e00660fc80199f0200667c88019886200662db80198562006656880198b0e006656580198b9600661b380199e2200661cc80198266006616d801995be0066743801985fa0066184801995ba006602980198166006667b80199a1e00666948019888a00666c9801988e6006625280198d1600667288019816a006635080198b62006640780348023317c008cacb002301b4008c06b00233694008cad7002308d4008cad100233414008cf8100233e44008c2b100230154008c0f900232b34008c431002316dc008cad5002316fc008c5010023092c008c5c3002308c4008c48b0023380c008cd8b002303ac008cdcb002313f4008c4a300232b84008c36700233c44008c00d00230364008c2110023343c008cd2f0023112c008c28300233674008cd9700231214008c47d002312bc008c4ad002312d4008c223002301d4008ce5500231684008c00100230064008cd3900230044024cadf00933a1c024c04900f30ab403cc44d00f3021c03ccd2100f3347c03cc61900f31a6c03cc5ed00f307b403cc07901171294045c68b0435021e6e5808795aa021e2df80878a02021e12580878b86021e07c808781b2021e10880879a1e021e69780878506021e22580879b3a021e2428087895e021e25a808781d6021e27e80878946021e6cb808788fa021e25680878446021e72a80878b42021e565808781c6021e570808786ce021e7888087867e021e0b68087894a021e13b808786e2021e00d80878d16021e00b8087839a021e18e808780e6021e19680879ce2021e32380878116021e0f1808781a6021e1ae8342809301b4024cf8100933e44024c2b100930154024c0f900932b54024c5bf0093) (ReplayFast.packedGroup 6 0x15e06a80578b7e015e6e5805781ea015e1b380579b16015e78880579a0a015e054805789c2015e02b80599a720166026816c80af081c02bc2030071013e07a804f95aa013e2df804f81b2013e568804f8d1a013e6e5804f95c2013e55e804f95ce013e022804f9d0e013e56f804f86ce013e563804f9586013e6c5804f9e22013e682804f801a013e35d804f8d82013e02d804f9a72013e690804f810e013e0b6804f89c2013600e804d86fe1b12024c7bd00931f9c1d5403795ae00de11d803780da00de5688037807a00de563803780be00de24d80379d0e00de56f80379f0200de56180379f2200de55e8037886200de2db803795c200de573803786ce00de1188037847a00de15880378b0e00de5658037802200de6c580379e2200de682803780f600de6d2803780aa00de7018037959a00de62f803781ea00de018803786a200de1ae8037896e00de56e8037854a00de0598037868e00de0b3803788aa00de32f80378d8200de01b804980ee012656a80499b96012636280498b960126025804987ce002a01bc54108e100c601b803198be00c65668031893600c6743803195be00c656580319b1600c65708031801a00c62078031826a00c602480318aa600c6018804d8a42013611b804d821e0136044804d82ce013622a804d83160136360804d9a720136110804d83ca01366908086807b08c401ecad1007b08f401ecad7007b004401ec06d007b015401ec05f007b01ec01ec23b007b161c01ecacb007b0bcc01ec07d007b297401ecd05007b2b3401ec0f5007b317c01ec287007b092c01ec2e7007b362c01ecf11007b2b8401ecda5007b3e0401ec08b007b013401ec04f007b01a401ec6c5007b08fc01ec137007b343c01ec057007b151401ec541007b3e4401ec40f007b126c01ec6a3007b12dc01ec4cb007b2b7c01ece87007b396c01ec03d00b3006456a403d9a0a00f6566803d81ea00f662f803d850e00f6125803d8b8600f6697803d850600f614a803d850200f66ce803d95ce00f6152803d856200f61b3803d807a0d1a02bcad700af2b4402bc06d00af015402bc05f00af08ec02bc58700af2b2c02bc2f300af01f402bca5d00af0b2c02bc2e700af015c02cc40f00b32b5402cc01900b312dc160405795ae015e11d805780ae016600c8ad480af2b5c02bcad100af08f402bc01100af029c02bc23b00af01b402bcae100af0f0c02bcadf00af3a1c02bcacd00af01ec02bc03100af015402bc05f00af161c02bcacb00af0bcc02bc07d00af297402bc2cb00af015c02ccf9100b3341402cc0f500b3317c02cc28700b3092c02cc5c300b3022c02cc06900b3013c02cc04d00b31b1402cc23f00b3343c02ccd2f00b30a0c02cc13700b30a5402cc28100b3367402cc2e700b3362c02ccf1100b3369402ccf8100b32b9c02cc05901370b0404dc2bb01370d9c04dc3df0137033c04dc4bb013700bc04dc10f01370ac404dce5b007b01c401e408b95ae022e568808b8022022e036808b80aa022e02f808b8476022e2c3808b9596022e179808b80fa022e52e808b8596022e287808b8572022e570808b801a022e56a808b8032022e573808b8a42022e15e808b8a820b4a03ecae100fb10a403ec5e500fb266403ec13500fb0adc03ecadd00fb02bc017407b846a01ee568807b8b0e01ee565807b95ae01ee03d807d959a01f606d807d847601f6570807d95aa01f61d4807d887e01f64c2819280f72b5c03dc23b00f7165403dc80d15a901e602280798b6601e635b81ca80bf004402fc06d00bf015402fc23b00bf0e8402fc05f00f308d403ccad100f3341403cc58700f301e403dc2a900f72b5c03dcad500f70ea4082407995ae01e657080799e2201e66c58079814a01e67018079959a000e07c80039b4a000e7c080039586000e7c88003957a000e21880038b6e000e573800386ce000e563800381d6000e1d08003808a000e1ce8003863a000e56f80039d0e000e56e80039cb6000e2e88003800601e600d80798a0201e61bb8079849601e610880798b8601e668780799a5e01e614180799b3601e62428079854601e6251807980d601e656a80799b9601e62258079895e01e66cb8079896a01e623e80798b4a01e62568079844601e635080798d1601e662f8079826e01e62808079849601e61bb8079842201e6687807984fe01e66c9807988e619ea035c573017500f6682803d95a200f6701803d8a5a00f6298803d82c200f60de803d9a7200f6255803d8c8e00f202fcacd00bf017c570402f959a00be033802f87ba0d1a008c06d00232b5c008c23b00232b84008c011005f2b0c017cacd005f143c017c2f3005f0b9c017c05f005f122c017c235005f08c4017c49b005f2b44017cadf005f01f4017c19f005f2b2c017c02f00d701e4035c06b00f70b2c03dca5d00f7093c03dc63900f710a403dc5e500f70b6403dcadd00f7135c03dc13500f7002403dc3d3017901e656b807980da01e611a807995a201e603e8079959601e65618079833e01e611d807995c201e6566807980be01e61798079893601e656f8079884a01e6173807980aa01e607980798a9601e60d18079951601e60848079881e01e656e8079939e01e64dd8079930a01e625b80798c7201e62028079854a151a035c01100d72b5c035c06b00f308d403ccad100f3)))) (q (q (q (ReplayFast.packedGroup 6 0xf60b6803d8d1600f634d803d894a00f60cc803d88f200f61ba827a805b0fdc016c04b005b0e84016cae705dd000e56b8003878e000e001802d95ce00b600c8ad480072b54001cacd0007099c001cad700070f1c001c6bb00070054001cacd00070e74001cadd0007149c001cacb00070fdc001c3a10007000c016c079005b117c016cadf005b0ffc016c555005b141416340038d76000e175800387ee000e02580038742000e52a80039c06000e56b80038096000e1fb80038742000e18a80039b16000e00a8003959a000e1cc80039a0a000e2458003869a000e29380039e22000a00ac015005b34e41284015959a0056133801595ae0056025801587ee00561d08015862a00565668015873a005656e8015807a005602680158892005600a802d95aa00b6156802d9b9600b655e802d95ce00b6022802d9d0e00b67c0802d9f2200b6158802d873200b6035802d856600b6788802d8ba200b6280802d849600b672d802d98be00b6226802d9b1600b6701802d9a0a00b62ff802d832e00b606c802d94b200b6314802d9b4a00b62e0846e802b0fdc00ac04d002b112400ac3a1002b012c00ac03d002b16a400ac011002b2b3400ac39d002b2b7400ac06b002b0054016c587005b2b2c016c48b005b1134016c227005b0154016c5cd005b0edc004cad500130ab4004c24700130774004c1c500130024016ca71005b1e94016c58b005b0c34016c5dd005b04fc016c569005b03a4016c095005901561fb805595ae01560268055844e015669c80558a1e01563bd8055874201560258055881a01562248055862a015601e8055959a01561cc8055873a015656e805580d601561598055802a015678880558b0e015629a80558a66015624580558ba2015662f8055889a01566c580559f22015670180559f0201565738055856201561a6805595aa01566e58055870201560728055855a015600d805580aa015e682826680ab05b402acd2100ab1a6c02ac30f08ad01361fb804d8742013656b804d8096013600a804d906e295201ec5a9007b380c01ec3f7007b2b5c01ec04b007b0e8401ec315007b2b3401ec48b007b3e4401ec44d007b317c01ec393007b0e6401ecb21007b161c01ec011007b00f4026cac7063d00f6565803d95be00f6049803d878600f6788803d8ba200f66c5803d801a00f67c0803d8a2200f61ab803d89a200f6074803d817200f6120803d890200f60d9803d839a00f6072803d87ba00f630c803d80c200f6149803d803600f6080803d83ea00f6032803d80c600f622a803d883a00f6682803d9a7200f610e803d8b7600f60ec803d9b9600f2007c00f15ad0056025801587ee00561d0801595ae00565668015873a005656e801594aa0056177801594b200563dc80158f7a00565738015808a005656f80158756005609d8015802a01360c6804d83d6013638a804d8c062b5200ac01515a9012e4cc804b95ba012e1ce8acc8087120c021cd93008703d4021c28b088900f60f8816c806f168401bc5a5006f082c72940138472004a018c6490385004611a8010802708d4008cad7002308ec008c06d00232b44008cf1100232b84008cd05002301ec008cda50023017c008c01100273e04009c0550027380c009cd8b0027161c009c03d00272b0c009cac700272af4009cf9100272b9c009c43100270ac4009c23d002708c4009c367002716dc009c01300630a64018c2c300630b44018c49b006314cc018c53500632b34018cad50063372c018cadf00633a1c018cc5f006300c401bc0f5006f0d4401bc35d006f1b1401bc04b006f0964676401395a2004e2c380139596004e02f801380aa004e009803780fa00da009c06d00273e04009cad7002700f4009cac300273e44009cabd002710c4009c5b700272b1c009c231002708f4009c2b100272b9c009cad10027161c009cacb002708ec009cae1002701ec009cda500270044009c05500270034009ce0300272b34009cc5f0027055c009c04d0027029c009c541002710d4009c3fd002713dc009c56300270f74009c1cd0027127c009c4390027034c009c0890027004c021c04300af059c027404d95ae013611d804d80da0136568804d95c2013601e804d957a0136573804d8022013603d804d81b601362ca804d959a0136022804d9d0e013656f804d82ae013662f804d9f020136561804d9f220136218804d8b6e0136563804d8462013611e804d856201362c3804d959601366c5804d9a0a01366d2804d80aa0136006804d9c06013656a804d8d1a0136024804d81aa013629c804d809e01363df804d82ce01363f2804d9a42013602b804d809a016669c8059840a01661038059840601662aa80598ec6016622c805981be01660218059880e0166282805993a601660fd805983ba01660e6805983fa11ea026cad5009b16fc026cdcb009b03d4026cae1009b2b9c026c367009b3c44026c087009b05b4026c0070099015e56a805795ae015e11d805795a2015e06d80578b2a015e00880579c06015e02a805780da015e03d80579b4a015e2c38057807a015e7c080579586015e7c88057958e015e55e80578562015e11e80578462015e21880578b6e015e5708057959a015e62f805782ae015e02780578f7e015e3f280579a42015e565805782ce015e5738057808a015e56f80578092) (ReplayFast.packedGroup 6 0x2b54057cc5f015f03d4057c0d9015f0844057c069015f34bc057c44b015f365c057c491015f12bc057c4b5015f00dc057c509015f0134057cae7015f1644057c179015f05c4057c19d015f02a4057cda5015f10ac057c79b015f2034057c28f015f010c057c47f015f09fc057c4ad015f364c057c223015f01cc057c68b015f1294057c479015f01e4057c27b015f124c057c311015f006c057c261015f0974056c2bb015b107c056c409015b0efc056c309015b138416d40a981d602a634180a98a0202a612580a99a0a02a62e180a98b8e02a66cd80a9896602a625180a981b202a610880a980d202a669780a9889602a66cb80a9892202a625780a9896a02a601b80a982f202a60b880a9833a02a623e80a9860e02a611180a9816202a603980a999de02a667680a9833202a634580a9837602a625280a980f202a669080a983b6347a053cacd014f1b1c053c26715a1029600880a58b262b82050c09b01432b9c050cad701430abc050c2bf0b3d027e0b8809f82ea1722043c175010f05e4043c30d010f1424043409b8136027e568809f84ce2b3204dcad50137027c04dcacd0137317c04dc0d10135027e56b809f84ca2b3204dc68301370e5c04dcd0f0137142404dca73013716e404dc81301372af404dce03013711d404dcacd0137086404dc533013714d404dcf11013703d404dc09b013f369419b409b9b16026e02c809b8d06026e280809b8496026e2e1809b8b8e026e6cd809b81d6026e697809b8896026e6cb809b8922026e151809b8946026e0ba809b82f2026e186809b8a12026e043809b94e6026e743809b8b8a026e0b8809b833a026e23e809b8542026e25a809b806e026e058809b8d02026e677809b99da026e09b809b8dd2026e1b8809b8ca6026e2ba809b9282026e090858a811716ac03c40878a76021e293856880f70994566407995a201e6682833e80d3343c034cd1100d33414034c0fb051d009e56880278d76009e1e3802680b305d402cc17900b30c3402ccd3900b3155402cc06900b30f1c02ccacd00b301b402cc50700b315a402cc0db00b3035402cc52700b32b8402ccacb00b3099c02ccad100b31aec02cc04d00b30d1c02cc07100b301640af406d8a122b52034cad700d30994566404b80a2012e59d804b959a012e028804b95ae012e1e3804b8532012e570804b84b6012e133804b95a2012e2c3804b8d76012e0258069959601a60b3806981021ee2028c05100d3087c566405180a201a635d806995a201a61338acc80a30f1c028c05100d32b0c034c5b900d3172c034ce0300d32b1c034c48b00d33c44034cae100d32af4034cae700d33e44034cd8b00d30d4c034c7bf00d31ee4034cacb00d32b34034c0d500d31154034c26900d3099c034c10b00d32c6c034cf8100d32b44034cadf00d30ac4034c04b00d30ee4034c55500d305a4034c59500d31f9c034c5ef00d3141c034cdcb00d3274c034c20d00d30ce4034c05f00d3134c56e4051959a01461e3805184ce014656880518d7601462dc805185720146129805185ba0146028806981b601a62c3806995ce01a6570806982c201a65658069963601a6025806980e201a61b6806982d201a6040806987ba01a61528069873601a62458069866201a621c80698fce0daa032c17100cb05bc032c3330f790186000818080bf16fc02fc50100bf092c02fc3bd00bf2af402fcae700bf0d9c02fc3c700bf03ac02fcad100bf341402fc16100bf1aec02fc5c300bf2b3402fcc5f00bf179c02fc5e100bf183c02fc3bb00bf34b402fc04500bf366c02fcadf00bf3a1c02fc4b300bf155402fc39500bf141402fc4a300bf369402fc0cd00bf093402fc0f500bf121402fc28b00bf33dc02fc1a500bf036402fc4af00bf0a0402fcd0f00bf0a3c02fc4b500bf365c02fc27f00bf00dc28c40278a5e009e013816080b3009c29740579a1e34ba02ac19507dd013600185b880972b34025c00304c900f6177803d882e2962016cb3b05e900562dc800395aa000e566800384ce000e025800387ee000e1d0800395ae000e18a8003805a000e00180159a72005600a803d959a00f61ce803d95ba00f61cc803d872600f67c8803d9c0600f652a803d89d600f6177803d94b200f6022803d95be00f6743803d9b9600f67c0803d886200f62db803d9e2200f6346803d9b1600f62e8803d8a0200f6125803d9a0a00f62e1803d8b8e00f66cd803d8a5200f629c803d833a00f662f803d959a00f6075803d896600f6251803d807a0136003804d8d82013617d804d9b4a013607a804d890a013606c804d895e0136108804d896a0136687804d806e0136697804d8896013626f804d9b2e0136222804d88fa01366c9804d895a0136239804d8446013625286ce807b2b7401ecf11007b3e0401ec2b1007b174401ec501007b092c01ece5b007b14a401ec539007b067401ecc5f007b2b3401ec527007b170401ec03d009b0014026c333009b17fc026c1c1009b0364026cda508dd00f62e8803d839a00f6072803d803600f6218803d8b6e00f6280803d849600f62e1803d847e00f6687803d9a5e00f6225803d9b2e00f609b803d84fe00f66c9803d890600f6256803d844600f62e3803d9b3600f6075803d892200f6151803d894600f6150803d896a00f601b803d833a00f6158803d8d42)) (q (ReplayFast.packedGroup 6 0x28603180a1804a028624580a18b52028604180a1802602862ea80a1811e028604f80a18082028653980a19026028609580a18f46028629a80a18a66028605780a18432028656680a182ea02860bc80a1861a028652e80a19442028655380a18aea028644e80a18ca6028625580a183ba02863dc80a181aa02861a380a180e2028603380a18a56028656e80a18246028627880a190aa0286455851a80831424020cf8100832b34020c5a900830164020c175008305e4020c30d00832b9c020c2b100833e44020c04101432974050c55b014329ac050ca8b014306dc050c2bd01431394050c69901430fac050c237014315d4050c347014322bc244409f9f02027e566809f80b2027e0ba809f82f2027e186809f82e2027e203809f813e028623a80a181aa028615880a1868e02867c880a180e2028603380a18082028652e80a194d6028654580a1836e028645a80a19176146a047c509011f3e04047cacd011f16a4047c059011f05d4047c179011f0c34047c171011f036c047c10d011f101c047c475011f2b9c047c2b1011f3e44047c3cf011f1534047ca6b011f2a2c047c2d3011f22cc1e24083959a020e1338ad080c7000c031c0af15a100960128063885a2b42012c029004b122c012c5a9004b01cc012cad7004b004c012c40b004b2b54012c509004b2b34012c5fd004b00ec012c059004b05d4012c179004b0c34012c171004b1754012c02500c707f4031c5d700c703a4031cadd00c70b34031c36300c70d44031c0b300c70104031c3f500c7204c031c01900c729cc031c53300c7162c031c43300c70754031c5dd00c70794031c4ab00c7039c031c44d00c713c4031c53702a101067c0804182ea01060bc8041861a010615880419f220106346804194d6020a012c029004b122c012c5a9004b01cc012cad7004b004c012c5d5004b102c012cad5004b17f4012cf81004b2b34012c059004b05d4012c179004b0c34012c0a1004b02bc012c0a7004b02a4012cae7004b0ac4012cf91004b2974012ca6b004b1a34012c3cf004b02f4012c109004b06f4012c041004b0d1c012c0d5004b131401240418816010656a80418a120106006804182e201060ba804182f20106038804180c6010632f80418a56010616280418082023e044808f811e03162b480c595d2031641880c58f6203160ea858e817b2b9c05ec6ab017b152c03b40a995aa02a62fe80a982e202a60bc80a990261372053c351014f1344053c0910269028656b80a18026028600680a182e202860ba80a181b602860ab80a182c6028620380a188ea02862e780a195ce02860c780a18526028603f80a18b760442014c07300532b5c014c02901432b1c053402980e600a656b80298bfa00a6057802995a200a60018029889200a656a8029800a00a606d8029810e00a65658029815e00a656880298f1a00a600c802995ce00a61fc8029932a00a65638029959a00a62d48029963600a604d8029868e00a62ec802980e200a60af80298cbe00a656e8029828600a64708029814200a65068029805202a60de8a5c81431b04050cae701432b54050c509014305d4050c17901430c34050c1ab01430e34050c1dd01432274050ca77014315d4050c3eb01430f642c1409b959a026e067809b81ae026e06d809b82d6026e25c809b854a026e00c8ad480e70994566403b8b5200ee039803b95aa00ee043803b80762b2a039c2651599016657080598142016602c8073813601ce01d8073959601ce2c3807280772b5401dcacd00772b5c01dc0b100770f0c01dc495007705c401dc1750077021c01dc0a9007702ec01dc58d0077035401d40b1957a02c657380b1808a02c61338ad08077004401dc3570077134401dcad70077003401dcacd0077123401dc3f500772b9c01dc07f0077128401dc43900771acc01dc03b016302bc058c0b107c500ee1ab803b812600ee0ab803b82c600ee069803b807602f60ec80bd860a045a05dc0db017702bc05dc0b10a1902a605480bb81b602ee05780bb95a202ee026849a81532b5c054cac7014d02861328acc813716a45704073815e2b4202ccacd00b30164039c26715a10166050805981b60166566805995c201660b2805995ae016606380598136016657380598172016605d80598916016603f80599c0601660b1805982ae01666c5805980b201ce74380738b8a01ce56a8073810e01ce34180738a0201ce125807381ea01ce62f807381b201ce1088073813201ce2e380739b3601ce075807380d201ce6978073888e01ce6cb8073892201ce15180739b9601ce2578073897e01ce25a8073806e01ce56a80738a1201ce0bc807382e201ce0ce807384ce01ce78880739a0a01ce05480739b4a01ce21580738f3601ce4068073851601ce02180738b3201ce2228073895a01ce6c98073844601ce03980bd8d1602f625280bd88f202f603c80bd84f602f668f80bd862202f60ea86c48177164c57040b9802202e62d685da8163000c56840a195c2028605080b182e62b42057c267159902b657380ad8b2202b2050c0a1015f026c057cd8b015f0164057ce87015f1714057cad5015f021c057cf11015f16e4057ce03015f372c057c0eb015f1a0c057c501015f092c057cacd015f2b2c057c267015f3414057c5c3015f171c057cd9b015f12cc057c4a3015f) (ReplayFast.packedGroup 6 0x16e4020c48b00830ee4020c12500830b7c020c33300831ef4020c629008305ec2a840098bfa00262dc800984a600262cb800984760026570800981b6002601c8009891600262d48009809a00261c28009824a00265658009801201061b680418082011e0178ad4808317f4020c039008316e4020c253008308ec020cae10083122c020c3b900830b7c020c7bd00830ccc002402f95c200be3d2802f800a00be172802f95ba00be1ae802f871e00ba004c5b90013165c004c0db00130104004cacd001317f4004c253001308ec004cae1001300e4004c38500132b2c004c04d0013126c004ce8700132b7c004c48b00130ee4004c2df00132974004c5a900131184004cd3900133c44004cd8b001303ac004cf810013004c004cc5f00132b9c004ca2500132884004cda500130014004c0f500130ccc004c28700131134004c14700131ee4004c24b00130774004c70300131c64004c647001333bc004cd050013090c004ccf700130a2c004c0e1001300a4004cd0f00131114004c22300131264004cd2f0013364c004c4a30013111c004c4730013365c004c67b0013120c004c68b00130a84004ce5100130b5c004c4b5001300dc004c075001339fc004c4d900132b54004cdcb00130024023c5bf008f1a6c023ca71008f07e4023c031008f0424023cadd008f3974023cf91008f0d6c023c35d008f03dc2c040418b72010612980418f1a00e201ac177006900e6566803995a2099a018c91b00d500a62e180298b8e00a66cd8029890a00a624880299b4a00a66cb8029885600a6223802999ee015a013c363004f023405b4025959a09a2009ce030b71004617680108007000c009cacd00272b4413340038006004e56682668007009c001cad70007004c001c48b00072b84001c5a900071754001c3c700070584001c4e30007000c012cacd004b0094014c27100530d1c014c0d509b50096013802595ae009640680258d760096020802595c20096014802595ce00965668025808a009656f80258aaa009641b80259c0600966c58025877a00962df80258a02009612580259a0a00962e18025877600966cd802581d600966d28025890a009615180258946009601280318b5200c6009803187f200c602880319b9600c62578031896a00c601b803198be00c607a803181b200c6108803180d200c61078031842600c61e380318a0a00c674380319a5a00c61c28031891600c62ea803182c200c62718031958600c67c88031800600c61b380318b9600c6788803184d200c658d80319f0200c61588031808e00c60838031807200c6018804b8f7e012e328804b8fce012e2f7804b819a012e02f804b8a0e012e458804b851e012e72e83cc808f0d1c023c081008f17c41cd404195c20106013804195ae01060018041878e010615c8041959a010606d80418b0e0106565804185d2010658d804181020942014c02700530b2456b402795c2009e2da80278026009e157804a804b2b84012c5a9004b2b84012c025004f00a4013c3c7004f2b34013c5b9004f0ae4013c253004f0b74013c391004f0fe4013cae7004f099c013cad1004f009c020c58700830134020c07100832b2c020c36d0083026c1a34029802600a656b8029855e012a012c013004b16b4012cac7004b2b5c012c2af0095004e0098025846a2b42009c23900270044009c5ad00272b5c009c2270027204c009c0a515cd001620080058026001656f800595c2001600280258b5202ea002c401000b2b5c002c029000b2b34002c2b9000b004c002c005004b2b7c012c02500830104023c78d008f099c568404195ae010605c804195be01065708041878601065668041801a010624a80418a2201061ab80418b520106214804195aa01060d9804181d201062688041867a01061fa804181220106240804195ce010625080418d620106286804181a601060238041843a01060f3804185261802012c095004b024c012c601004900a60148ae08077124c01dc01d02d900a6014803b95ae00ee1328acc8053004c014cadf005302c45664005959a001613280058026001656f800595ae00165708005800a00a60588acc800b2b5c002cae1000b2b54002c013000b2b7c002c3c3000b0014014c48d00530b74014cacd0053036c014cae700530cc4014c35300532b2c014cb1b0053018c014c4550961009602a84fa80272b84009c013004b01ec56b401382ea004e0bc8013861a004e00980258aaa009656680258b72009603680258a0e00962b4802581b6009606a8025815e009603180258706009a009c029002701cc009cad700270164009c02500272b2c009c01300772b0c01dcabd00773e4401dc2b1007715ac7c04025810e2b52009c07300272b5c009c5fd00273e04009cacd002700a4009c5a90027004c012c48b004b3d8c012c03b004b0164012c179004b05c4012cad5004b018c012c02500830084020c08300831754020c0af0083023c020c09f00830104050c813014329cc050c12b01431e8c050c41501430284053c487014f2974053ca21014f0424053cf91014f16dc053c0c3014f13bc053cf59014f3d5c053c327014f1274053c007014f1134053c6c1014f1374053c503014f0354053c21d014f0d1c053c01f014f01c4053c0ef02fd028603980a195ae028656a80a18a12028601480a18bfa))) (q (q (ReplayFast.packedGroup 6 0x3241be405580460156250805480470144011c00900470184011c51f0047007c011cb75004700e4011c48b004716b4011c01100470094011c5d5004701fc011c367004709dc011c01b00470134011cacb00470fa4011c57100470f7c011c409004715dc011c4d100470efc011c35700470d8c011c40300472b34011ce8700471b14011c3dd00470144011cacb0047018c011c37d0047008c1a3406380ae018e00480638b5a018e008806396ea018e1ad806395ba018e0fc8063907a018e019806395aa018e00280638746018e34380638072018e566806381ea018e72d80639b96018e7c080639f22018e55e80638862018e2db80638562018e78880639066018e27080638306018e0d6806398be0162030c01f00c30024030cabd00c32dd4030c05700c3122c030c5ad00c30044030c07f00c30144030c37100c32b2c030c27700c3005c030c01d00c3006c030c00d00c30184031c40900c70efc031c38900c71384031c35f00c70d14031c1d700c70d8c031c4f3022501860048061957a01862d6806188ce01862508055800a015656a8055801201565ba8055804a01567c0805580ae01567c88055957a01561588055891601562d680558022015603f805586ce0156028805586e20156565805584ee015600b80558066015641e805580c201561d18055866601560328055832e015602a87b880c30024030cb7500c300e4030c48b00c316b4030c01100c301fc030c05100c30dc4030cacb00c309dc030c01700c3006c030c04d00c30034030c1fb00c3017c030c0d31599017e1b6805f8cc203f202acdcb00ab2b5402ac00900ab3c4402ac03900ab16b402ac04d00ab003402ac7b100ab2b3402ac0b100ab034c02acadf00ab3a1c02ac13500ab0d7402a401f8012007e55e801f8b5a007e24b801f8a3a007e233801f80a2007e1b8801f9596007e13b801f802e007e004801f96ea007e02b801f8916007e2d6801f8022007e24b801f878e007e05f801f8182007e01c801f959a007e268801f86c6007e1ab801f809a007e006801f87f6007e201801f846e007e290801f88b2007e2dd801f8042007e10e801f803e0d1a02bcac3001100ce00480338066015e01c8057957a015e570805795ce015e0228acc80670834019c05100672b2c019c009006720f4019c3c7006716b4019c01100672b7c019c567006714f4019c573006717fc019cf910067122c019c02500673e04019cabd006710c4019cad5006716dc019c4070067015c019c40b00670084019c21d00670224019c08d0067017c019cda500670024019c8410067380c019cd8b006703ac019cdcb00670f1c019cd390067347c019c03300c3366c030c4b300c3128c030c48500c312bc030c4b500c300dc030cad500c316fc030c50100c3092c030cb7500c3122c030c5ad00c30044030cae100c32af4030cae700c301fc030c36700c300e4030c04d00c33c44030c00d00c32b34030cc5f00c301dc030c26700c32ba4030cd0500c31284030c2cf00c3170c030c35b00c308bc030cadd00c3396c030c1b500c31a1c030ccef0205017e004805f907a017e56f805f8ace017e2b9805f804a017e56a805f880e017e01c805f8916017e2d6805f8022017e570805f8baa017e419818280af002402bc83d00af2b7c02bc56700af15cc02bc53d00af083402bc02500af2b5402bc40700af16fc02bcf8100af3e4402bcabd00af10c402bc5b700af2b8402bcae700af0d9c02bcdcb00af2dd402bc2b100af00e402bc48b00af16b402bc01100af175402bc5ff00af3c4402bce8700af20cc02bc05700bf2b7402fce5b00bf1a1c02fcc5f00bf060c02cc00900b3210402cce0300b3362c02cc0eb00b30f1c02ccd3900b316fc02cc50100b3092c02cc0d900b3084402cc09900b3171c02ccd9b00b312cc02cc4a300b3168c02ccb7500b32b3402ccabd00b32b9c02ccda500b3099c02cc06900b3121402ccd0500b334bc02cc44b00b312bc02cc10300b3365c02cc4b500b333bc02ccced00b3066402cce5300b306ec02cc1db00b339a402ccd2100c1015e004805796ea015e24580578b5a015e008805795c2015e03f805786ce015e01c8057809a015e788805780a2015e42080579c06015e1e380579a72015e6c58057801a015e1ae80578c76015e31e805785aa015e025805787c6015e25080579a0a015e0ec805781a6015e62e803a80ab002402ac83d00ab0eac02ac52300ab00e402ac44d00ab1dec02ac78b00ab210402ace0300ab0f1c02acd8b00ab2b3402ac00b00ab099c6824051870a00e200ac039002b036c00ac50d002b0054570404b88a6053a023c2b1008f34e4023cc5f008f2b34023c0f5008f0a1c023c24b008f00a4023cdcb008f12bc023c4b5008f3694023c5c3008f2b54023c5bf008f0364023c211008f01a4023cd2f008f112c023cd97008f11f4023c4ad008f088c023c075008f3954023c0eb008f1264023c4a3008f00dc023c02b008f002c023c28f008f18f4023c4530bed010634580b480130024020c041008f2b9c023c81315a9010601c80418082011e06d804795aa011e002804795c2011e2c980478bfa011e0268047870a011e1b680479596011e03e804794aa011e16f80478666011e01787bc80832b54020cae10083164c020c5b900830294020c03900830014020c5fd0083) (ReplayFast.packedGroup 6 0xc017cd39005f00a4017c0eb005f171c017cd9b005f0a8c017c4a3005f3a1c017c36d005f0e14017cacb005f1a34017cf11005f007c017c197005f1ef4017c629005f1134017cda5005f00bc019c1d1006711f4019ca59006707ec019c68700670a84019c5c100670734019c5a3006712d4019c0970d010086566802181b600860108033886200ce00e8033801200ce14c8033804600ce01c8033809a00ce56a80338b5a00ce00880338b7200ce13880339c0600ce002803384d200ce07a80339f0200ce5618033808a00ce001803384ce00ce24580339f2200ce56f80339d0e00ce69c803398be00ce2ea80338b6e00ce1588033809200ce29c80338a5200ce1998033808e00ce3df8033806600f604e803d814600f601e804f876a013e1d7804f92320fb2023cad5008f2034023cda5008f0024023cd8b008f03ac023c5bf008f1404023c24b008f008c023c039008f3414023c029008f1264023c4a3008f170c023c0d9008f0844023c069008f34bc023c44b008f365c023c47d008f0a84023c4b5008f00dc023c307008f088c023c385008f3c44023c01f008f16b4023c011008f1f94023cdcb008f3484023c03b008f01e4023c35f008f1294023c35d0d9d00ce56a8033803a00ce004803384e200ce4068033800a00ce06d80338b5a00ce0108033804600ce1348033807200ce022803395be00ce0248033866600ce7c08033958600ce7c88033856200ce21880338b6e00ce0088033891600ce2ea8033853200ce62f803384ce00ce6d280338b7200ce701803382c600ce0ab8033870a00ce0238033859600ce52c8033923200ce019804e808f0024023c023008f00e4023c6c1008f036c023c021008f16b4023cad5008f0074023c271008f2034023c269008f3e04023cac3008f3e44023c2b1008f10c4023c5b7008f099c023cd05008f0a64023cc5f008f0114023ce87008f2b7c023c48b008f000c023cda5008f16e4023c00f008f172c023ce03008f058c023c157008f0e14023cf11008f007c023cd8b008f0044023c06f008f011c028c04f00a302cc019c4a10d95008e563800880430074010c5b907c1007e004801f95c2007e1b3801f957a2b9a00ecae1003b2b3400ec025003b2b5400ec009003b3c4400ecb75003b008c00ec057003b3e4400ecf81003b0ac400ecae7003b0d9c00ec01d003f11ac00fc24b003f00e400fc48b003f014400fc841003f380c00fc3c7003f34e400fcd8b003f03ac00fc5ad003f004400fc5bf003f0ddc00fc211003f026400fc5c7003f366c00fc01f00430464010c35d004318f4010c2d5004334b4010c04b00433414010c0790043111c010c1b10043372c010c02900431294010cd9700430a3c010c4b3004312bc010c68b00430f24010c46d0043128c010c4b5004312b4010c27b004300dc010c223004301d4010ce5100431abc010c1ff00430a14010cda5004317ec010cc5f0831007e011801f95ce007e004801f96ea007e01c801f808a007e245801f8b5a007e008801f80aa007e03f801f803e0086019802180a200865658021907a00861e38021801a008602c802188160086010805f843a017e04a805f8112017e283805f81a6017e574805f8a42017e292805f81ce017e168815480b3001402cc00900b3008c02ccae700b300e402cc04500b32b7c02ccadd00b300c402cce8700b3122c02cc5ad00b3004402cc5d500b30d9c02cc03300b320f402cc3a300b317fc02ccdcb00b32b7402cc68700b3002402ccb7500b300e402ccc5f00b3396c02ccf1100b310c402cc05700b33e4402ccf8100b316dc02cc2b100b320cc02cc05903050156011805595ce01561b380558862015600e805588d601561258055801201565ba805580ae015624580559f22015601980558072015642080559c0601561e380559a72015641e80559b16015607580558b5a01560088055894201561e5805595aa01566e5805586b6015626880558b7e015656e805586ae01561bb805595be015674380558422015604c80558b8e01566cd805589660156251805580aa017e0e7805f810a017e0ea805f83a6017e682805f9a42017e228805f8052017e687805f867e017e696805f9f02017e257805f8896017e252805f8062017e2db805f896a017e6cb805f8d16017e788805f806e017e1e4805f895a017e111805f80ea017e2bc805f9ca2017e2d8805f8b8a0e8a02ac00900ab2dd402ac05700ab008c02acae700ab2b5402ac5bf00ab372c02ac36700ab007402acf9100ab00e402ac84100ab380c02ac3c700ab34e402acd8b00ab347c02acc5f00ab17fc02ac26900ab3e0402ac26700ab0ac402acf110c09008e55e8008803f014400fcacb003f002400fc5ad003f004400fc163004d0076004801d803a007e55e8ae6803b007c00ec009003b2dd400ec039003b122c00ec5ad003b004400ec025003b175400ecabd003b01fc00ec367003b014400ec371003b2b2c00ec277003b005c00ec01d0047006c011c04d004700cc011c833004720f4011c00d00472b54011c061004703cc011c51f004704e4011c02300ab001402ac05500bf0d6c02fc4d500bf134402fcadd00bf0d5c02fcacd00bf0b9402fcadf00bf3a1c02fc06b00bf0e8c02fc1fb00bf073402fc05f00c70f74031c3bf00c7034c031c2cf00c7018c032c64500cb)) (q (ReplayFast.packedGroup 5 0x672d80019d0e000641b80018a6a0006566800181b6000600880018baa00060028001803a000601a800185ca00060e8800183f60006343800187ba00067298001868e0006734800189c600060b380018cbe0006000800b83d6002e02d800b90ce002e690800b8b16002e2c48180800f317c003c009000f372c003c013000f362c003c0eb000f2b54003c5b9000f0074003c595000f2034003cda5000f13f4003c4a3000f16fc003c501000f092c003c023000f00e4003c003000f34e4003c291000f3414003c029000f12bc003c4b5000f00dc003c5c3000f003c003cac3000f0084003c5ad000f0044003c48b000f172c003c025000f3e04003cabd000f3e44003c2b1000f0e14003cf11000f007c003c0d9000f00ec003c211000f01a4003cd2f000f112c003cd97000f11f4003c4ad000f088c003ce55000f01d4003c02f000f2b74003cacd000f0114003cadf000f3a1c003c0b3000f02d4003c02b000f002c003c68b000f0a3c003c00700671294019c08b00a500be004802f8b5a00be008802f86ba00be025863c804303d45664019804600660108019801200662d680198022006601c8019870a0066565801995aa00665668019804e006602680198b7e00662808019849600667888019803e006600e80199b160066075801981ea006600980198b72006656180198a1a006624580198b9600667c8801995be0066743801980fe006613480199f02006600c802f800600be133802f856200be69c802f9a0a00be2e1802f805200be2e3802f9b3600be151802f894600be0178033877e00ce2708033815600ce351803380ee00ce6e5803395ba00ce2578033816600ce62f8033868e00ce25a803381b200ce0b38033806e00ce108803380d200ce36080339a5e00ce22580338c3600ce30c80339b2e00ce0a98033808600ce03c80338d8a00ce2568033894a00ce0f9803384460102017cad5005f008c017c021005f2b34017c009005f00e4017c04d005f0db4017c269005f099c017cd05005f0074017c019005f2b0c017cf91005f3e04017c2b1005f122c017c5ad005f0044017c5d5005f03d4017c385005f2b2c017c0e3005f00bc019c6a300670d74019c06700670d0c019c20d0067154c019c0810067033c019c169099d00be004802f8b5a00be286802f95be00be002802f8b7e00be56e802f9cb600be62f802f81b200be1cb802f80d200be01780338a5200ce1998033810200ce172803389c600ce06e8a58805f0024017cd8b005f16fc017c501005f092c017c5c3005f34bc017c44b005f365c017cc5f005f16b4017c50d005f2b7c017c031005f004c017c039005f) (ReplayFast.packedGroup 4 0x4001c003000b2b84002c5af000b0abc002c239000b00b4002c1651599000e56b800195c2000600480018002000e55e8ae680030064000c0090003008c000c03900030134000cad5000316fc000cf110003007c000c01d0003362c000c5ad00030044000c00d0003372c000c02500032af4000cac300030e14000c00300033e04000cf910003004c000c48b00032b2c000cd3900030ac4000c07f00030084000c0070003036c000cacd000310b4000c0270003317c000cd0500030364000c03b000300bc000cadd00030004002c0f3000b0e24002c3bf000b0174002cd21000b05b4002c01b000b0dc4002c277000b00fc002c017000b1aac002c6ad0159000600480019b96000600980019b16000656a80018b7e000628080018496000601180018072000600180019a7200060038001809a00061c280019596000600c8001958600061c58001885a00066828001805200062578001896a000607580018b8600062e380019b36000615180018946000601b80018b5a000600a800195be00062458001803e000601280019f02000655e80019f220006158800180420006788800198be000601d8001805e000656e80018062000606c80018422000603480019a5e000622580019b2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x210000100000000112000000100000020020000000000000690200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x210000100000000112000000100000020020000000000000690200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x210000100000000112000000100000020020000000000000690200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 55, 57, 58, 113, 125, 152, 181, 184, 188, 224, 244, 249] 0x210000100000000112000000100000020020000000000000690200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
