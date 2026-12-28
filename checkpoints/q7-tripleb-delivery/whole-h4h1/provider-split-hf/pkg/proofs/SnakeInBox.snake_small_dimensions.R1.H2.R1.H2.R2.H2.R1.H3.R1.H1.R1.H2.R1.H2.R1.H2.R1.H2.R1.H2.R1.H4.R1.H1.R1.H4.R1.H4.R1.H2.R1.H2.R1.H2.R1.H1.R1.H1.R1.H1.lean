import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x149e8c288)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2b9)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1646c1580)) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d63346584b)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1576a7290)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf616c2981b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043c871) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac3184b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x176ee65ca)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xd219431825) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d639c71863)) (.fork (leaf 0x16625449883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 47 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f69752c)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xc21642a849) (leaf 0x5602c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21e434865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ba2744d895) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16bed029c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619431843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x116a2b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e638c59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15e6b5294)) (leaf 0x1622bc48831)) (.fork (leaf 0x10615d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b899)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc2782f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1558fa)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 45 4 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 53 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ce9228a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642b849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1aa34c62895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1101bf)) (.fork (leaf 0xd219c32849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1686c929a)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1021842c851) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15aeae292)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee35c4b857)) (.fork (leaf 0x18624c41803) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1538f6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744a893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d432855) (leaf 0x12681c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1131a7) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15369f28e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xbe1742d84b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c69857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d638c658ab)) (.fork (leaf 0x17a2744681d) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x150870)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3446784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1616bb296)) (leaf 0x16e2d459893)) (.fork (leaf 0xfe17c2d857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x120810))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x15787e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14be9028a)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xb215c2a849) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x63e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1656c3584)) (leaf 0x1e62dc59893)) (.fork (leaf 0x10aa13) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba344668cb)) (.fork (leaf 0x1021c437851) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1596ab292)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee37c6b857)) (.fork (leaf 0x12622c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1528f4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xca18c22825) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(finish h)⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14785e)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1b21642a849) (leaf 0x6a054))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b435863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x107147) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2844e895) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe619431823) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d639c728e3)) (.fork (leaf 0x11218f) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61ec39853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14b866)) (leaf 0x1822c456831)) (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15687c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14685c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21642b849) (leaf 0x85))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21a432829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1696cb29a)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15d6b3294)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1548f8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744c895) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1488e0)) (leaf 0x1de2fc5788f)) (.fork (leaf 0xf617c2d84b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f879) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x173ee02a0)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61cc35863) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x10f1a5) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1626bd296)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2781f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2744888d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x18ff1862e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1458da)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b875) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2bd)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x164ec2582)) (leaf 0x1762dc59833)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e2444788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d633c6588b)) (.fork (leaf 0x1021c43786d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744c821) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x149862)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ae34c4b857)) (.fork (leaf 0x20220438841) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x10f1c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4d88f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1776e75cc)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e639c718a3)) (.fork (leaf 0x16625c49883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 48 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15069928c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c855) (leaf 0x5d03a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43d86d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a432829) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x16ced229c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1c61ac32863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15eeb6294)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc217c2d857) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1857032aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c71867)) (.fork (leaf 0x115195) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14d69328a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21842c857) (leaf 0x20238460881))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1161bf)) (.fork (leaf 0x1d21a433865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c64869)) (.fork (leaf 0x1762744d81b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x168eca29a)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14a8e4)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742d81d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d42a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10f1f5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 44 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1546a128e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xf61742d84b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a31461845)) (.fork (leaf 0xf61bc3582b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x172ede2a0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718a3)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x161ebc296)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1be17c2d857) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44688b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x18bf102ae)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x112a23)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c69128a)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xb215c2a819) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1021e434859) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21a433865) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x165ec4586)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842e859) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c436851) (leaf 0x122814))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844e821) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x159eac556)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee35c63857)) (.fork (leaf 0x18622c41803) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xea1b434865) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13a2644a893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 48 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15269d28e)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b21e42c855) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61b43584b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2744a88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16fed829e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xd619c31843) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x160eba296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc217c2b81f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1887092ac)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xde1a433827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b21e42c857) (leaf 0x87))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a432849) (leaf 0x11a804))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1422744d88d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14e86c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xce19431823) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1101df)) (.fork (leaf 0x19e2bc4780f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3346288d)) (.fork (leaf 0xf61dc39833) (leaf 0x123816))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e638c698b3)) (.fork (leaf 0x15629c51883) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15deb4294)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x19226444809) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21bc3582f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c66891)) (.fork (leaf 0xea1942a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1566a5290)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xf616c2984b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c69857)) (.fork (leaf 0x2022043e879) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32462845)) (.fork (leaf 0xf61ac3182b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1518f2)) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1a432863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c868)) (leaf 0x1e62d459893)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2b5)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x149e8c516)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e635469853)) (.fork (leaf 0x106a0b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bb)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xce18c23827) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x164ec2298)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2444788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d633c658c3)) (.fork (leaf 0x10a16f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x157ea8290)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf616c2581b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c841) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4d897) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1776e72a2)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1ca1a432863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a625449883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 47 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14fe9828c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xc21642a819) (leaf 0x5702e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x16c6d129c)) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619431823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8a1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61cc31853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1e634c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x15e6b5568)) (leaf 0x1e22c457831)) (.fork (leaf 0x10815d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646b859)) (.fork (leaf 0x13623445883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x184f022aa)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c638a7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 45 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14ce92522)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642b819) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1141bf)) (.fork (leaf 0xd219c32829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23a473869)) (.fork (leaf 0x1762744d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1686c9590)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1021842c821) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e23c4580f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da344668c5)) (.fork (leaf 0xf61dc3a873) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1151a1) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15b6af292)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21742d855) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18628c41803) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17def42a6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21d432835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15229c52889) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 44 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x153ea028e)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x104131) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1508f0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31823) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1616bb574)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xda19416825))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3382f) (leaf 0x120890))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1578fe)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62b45588b) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14be9051e)) (leaf 0x1da2b4558a5)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1021e43a859) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x165ec4298)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1021842f85d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c437831) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x159eac292)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be35c4b857)) (.fork (leaf 0x14622c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ca19431845) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da39471865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1478de)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf21642a819) (leaf 0x79072))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43683d) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11b806))) (.fork (.fork (leaf 0x109147) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17a2844e88d) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16f6d729e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639c728e3)) (.fork (leaf 0x11318f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1606b9296)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b84f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1568fc)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2644b893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 50 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1468dc)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf21642b819) (leaf 0x7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21c434865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422744d895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1696cb594)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xce19431843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e27c4780f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da374668c5)) (.fork (leaf 0xf61dc39863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15d6b3564)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a899)) (.fork (leaf 0x15226444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21bc3584f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x155ea4290)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xf617c2d81b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c698c7)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x151872)) (leaf 0x1722dc54839)) (.fork (leaf 0xda1a432863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a228448889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1626bd578)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2b3)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde19c31847) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128820))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b68f28a)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xc21642b855) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2bf)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1656c3298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e2444788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xce595242))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e891) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1498e2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c63857)) (.fork (leaf 0x20220430841) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1151c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e2844f897) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x152874)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xea19431845) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 44 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 48 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x150e9a28c)) (leaf 0x1de2fc588af)) (.fork (leaf 0xf21642a849) (leaf 0x6704e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17a2844e895) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x14f86e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xe619431843) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11018f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x15eeb656a)) (leaf 0x1622b454831)) (.fork (leaf 0xc217c2d84f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x185703604)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433863) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc2b837) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14d693524)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b849) (leaf 0x5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21a433829) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d893) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x168eca592)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xd619c32863) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61d439863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x15629451883) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15ceb2294)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d855) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15224444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x154878)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1b432845) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa25449815) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1161f5)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 44 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x148860)) (leaf 0x15e29c4782f)) (.fork (leaf 0xf61742d81b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3646b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d632c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1736df2a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x161ebc576)) (leaf 0x1762d459893)) (.fork (leaf 0xfe17c2d84f) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x18c7112ae)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c691520)) (leaf 0x17a2b45288d)) (.fork (leaf 0x1b21642b855) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1111d3)) (.fork (leaf 0x1021e434839) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21a433865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14d86a)) (leaf 0x1722d459835)) (.fork (leaf 0x1021842e821) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c434851) (leaf 0x122894))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844e821) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15a6ad292)) (leaf 0x1622bc56891)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x14624c41803) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x153876)) (leaf 0x1762cc5589b)) (.fork (leaf 0xda1a432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a7) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x152e9e28e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1b21642a819) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1706d929e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31823) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x160eba572)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4e899) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 50 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f69728c)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1b21642b819) (leaf 0x4f01e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102a03) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0xb4561234))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2744d895) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x14e8ec)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe61ac32863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1141df)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0x123896))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e638c69873)) (.fork (leaf 0x16629c51883) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15deb4566)) (leaf 0x1e22c457891)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1922a444809) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1111c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15587a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 45 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x156ea6290)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb614c2581b) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043e841) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219431845) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14c8e8)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x121812))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2b7)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee19c31827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110a1f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d441688b7116790cae55d8b4286532aec11443278226204a192ca0502c5080e1018c22864727644ed8c36863b1cdc66a87348617137c64a84e08613309c4e58cfb13910c1e5418a8918520e342264143828630a2182c2c304510bde61382f519320dca17ac377184d0bce0cd861085e311e461342ef984223a417442ed92ea0bae49889a085d3308433e8b51102501fe26d84e300fe14440b242e79846063c2b381e885cb060443d87ab0f450b8e206840902c90b7e5bc82d183fa308a166c9cd19ee2742161cac3158a058a160c9dd13ae059a159cbe718550ac652b82b08287050c51282b194b6059a156c9f913fa058a149c9cf184d050e6148a2102862892147c39b072e0582145d0f9221107b60f68f34851307b4799427983da3cc213bc1ed1e5d09d60f68f2c83430684724426d8342391a135c1a11c8909a60d08e4284cf068472041a5834a38ea12cc1a51c71094e0d28e3684a3069471a424d834a38ca0d4c1a91c3909260d48e1a848f06a470c42458352385a121c1a91c2909060058e0c847f07346db423b839a36d211ac1cd1b6508ce0e68db0846303dc6ca41c183823612117c1c11b05070e0e18d7683cb070c6ba41a79ace07940d38d58845b07946aa422b983a1a82114cbe7044f25645794225983e02ec23f812c84472f9c5d24221874e05820fbc32106dd07d60988c1e83e73d247a581f192b60c8c61341ed9e52000479541eb93de27cc61b41e983f2308a0f0cc1f025a00ac09941c596ca308c02d8c26837f2b1c5648162837b36346c780a38dc2028c61441a99c22060470941a59c5e38c40c8c1911845068e70f8c751c41068671e81951c7d067e38a8c24823b37f46fd8c6d1ba103ee6f2811d1bcd002e0058df71bca379c090800b036607346fb80fb1b4e36dc6e4800b039a03dc6fb80fb1bf237746ef8dd11b8a36d40f48da4824336ec6358dbc81f7379c6f28d9d18be367a005c1eb01f607346dc81b31b5607146cd81c11b1604840d081a3034a06a40cf800b220e441468d400b801634a20cfc19f1a6d06a60de8d40834b06a46a741a3834a357a0d0c1a11add04860df8d7c81f707340d980f70382070c6e68dcf1b7636f46db8da71b5236746cf8d971b0a35dc09081a70346355c6ac8d531a8e03ec6a241219ace35846b1812103c107ae0e681b301ee37846f18dd103ce37246db8da903d336546c68c571b1d079e6e88dbb18ce36f20f2c1e51a8605b46a241e58346351a0f0c755183d07366d681931b5d06ce07b81c51b3103de0e681e10366069c0d18d691ad6358c6ab8d591aa6351c07b8d4483c3070c6bc41cd8382361a0e2c1c5038606fc6bd41c5838236220e1cd71000635ca0e0cd7f02fe36020dfc1a1036635b20d0c1a5034235720d2c1a9034a35320d4c1bd035234fa0dec1bd037e44148818d18837f002c69341bd833e34d20d9c1a1034e356a0d0c1a50342352a0d2c1a9034a34f20d4c1a90366440c8808d168367002c69241a9833e34ca0d3c1a1034635220d0c1a5034234ea0d2c1a5034e440487f8d14834f002c69141a5833e34c20d1c1a11a72068c0d290fd21f634420d2c00b1a3d068e0cf8d2c834306840d190ff21fa344a0d1c00b1a410686697819f983634aa005cc171a3900260048cc1001506760048cbf0015066e0048cbd001506660048cbb0015065e0048cb10015001e0048c93001500160028c47000d06560028c45000d064e0028c43000d000e0028c41000d00060008c3f000506060008c3d000505fe0008c3b000505b60008c390005059e60e8c191865059660d8c171861058e60c8c1d185d058660b8c1b1859057e604800a82bb2fe4005415b97ee002a0accb830015055e5c0800a82a725bc003415192da001a0a1c96b000d04fe4b48006827b258c003412b922e002a094c7dd000d049e3ed800682471f64003411f8fae001a08cc7d5000d045e3e98006822b1e6400141138f2a000a087c6ff000d043637c800682171b0400141078d6a001a082c6b1000d03f6357800681f7198c00140f78cc2000a079c0070cbe0012078c0070cba0012077c0070cb60012076c0070cae0012075c0070caa0012073c0030ca60002072c0030ca2000206bc0030c9e000206ac0030c9a0002068c0030c960002067c0030c920002066c60d0011032e30380088193181400440c789220022062c48f0011030e19f800481830cf400240bf86760012056c339000902a619b8004814f0cd400240a58666001204ec3310009025e197800481230cb4002408f85ee0002045c2f3000102261788000810f0bac000408585ce0022041c1a7000902060d2800480ff068c002407d833a001203dc19b000901e60cc800480ef0574000407581a20012039c0cf000901c6066800480df032c002406d81920012035c0c7000901a6062800480cf030c002406581820012031c0bf0009017e043800080a30214000404b80fe0012023c07d0009011603d8004808701e4002404180ee001201fc075000900be0398004805b01c4002402b80de0012014c06d0009009e0158000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x29c461b449f888a319422744298ade2de4613405d80ba1a6c60f43758582127c0b342018402308a170c1cd11fe308c60f857500b607a2120cbbd176e30da11dc45308ce113a118c56d0362152a0f3c97f0cea26820e6cc25039a0b8461141cd9216307a0d9c17d05bd06a62148a5d185106961ba8c26834705b433441a18a1e0c2a09bc977169626a208dcc1f03ea317409b40fb8816101c61a40f79f3a0e2c7cf400b834613340d081a5038238b40d4823b0462002c07b81b3039a38346fd8e0f1b76079c07d8dbd1bfa1c6c6c740fb9b2a36a407d8dbd1b7637f46fd8d9d1b3e046c3a18c1e81f736dc6d28db51b96377407d8df2846308c46e28241023a376211dc241023a08ec6ee8df50016383a266ce4d1cad068e7358e69099a39640d18e5a899b0704714825904da09267268e548383092426682351bea070411d8dde899b382c11a8def1bca379c7048dfd18de37ea11ac1c11bb637640f381c3834e37020e0c1a70462371a0d3c235099a133c0e081c30996069a267c1bd1b2513362588da2899713342658c1f1ac21a6c6b144cd984e308c6b180611ac1132e6b0805d1ac5001e78d80071e3913167ab80051eb113067b284c11eca0d2c7b344c1984e25ec7b344bf897e307c8158485205112fe8148367205512ee84e8b53213d0ce619c8c2a897343a40ce90ea847f43c400490f2847708c46e5823f096206cc6d34231847612e40de8230897312c46d244b7892e01fa25ac185040e0802259cc230416013c16844b19b3a02f46cf41fd9bf637f43c5878502cd07e604c808c80f3308c0fc807903f912ae0c981648953128417f84e4894f30ac5e088731759129618c834505f1127e49c89a889332a0453e8c3689272d0467f8b3a892341f428d907e891f280436986ca891b1c243858162891730a42448d03144d122650f8c28890f01ec241c0b302c912067f78ff1075629e4614447d98562e946818bac84430e8c110447580c6019c12f446b98562f9c55d8ba488c70fe404e83fe88c32acc55a816288bf20546104057984e11fc02b836e88ab1dc40b34451846e08e40b04443977e2aac5d7444191da0b24610443f98b2098a21dcc21036210e66108175040e076a21ac2a502ea0992217c5d505520982216c239011910964c1898502c5017602e8c22881f154c25084da87e71444289816487e327b44fb816687b7288461443a1854a0a7203dc295053601ec1c8c2a702c90d5e83e8b0920fd0cfe53a8a7b02cd0cb65a5897d16750b7e12f8c5304c5056e0bb830a82630c5c20c83fa822f1e343c78c36806f1b4c39b40359846309c1b6856d067a0dbc0fc8097006701e40b24027984a222c4694023804630aa012d0cf0c024342011c13102b600d40218041004a009c010816d004630845a88c23006630845a8832d12ee0d5c6124033984e0dcc2be8abb1681008e611813102b600d461080330086010401b8003004a009c010802302da0db461288e90e1a0e8416f8117067e2d6c5aa897515862554183836107960e441ed433f866a234a08bcc2118460db461288e907420b7c38683f1184223a45618955022e0cfc3b7830706c10fc619a88d28263008c010803f02b604d460f8c5b02610ce686390c906722f14614415b806a30845a8815a87230e4457943ef984a23fc44188d687db23a4469437794da299c0b3436992fa2b1c59d415b86d20fb40ad8035006e0d7c612436988de309a16fcc2305be15c4195cc7903fd056e01980351842010401b8003004a00840b6815b11d230920adc15b18410b6e5b2832a82b70d9c1d08c250e1a0b6c0ad83610ede059c19f894f066a235c1b4874905be0c220adcc250e1a2a1c0ad833511a50d665858b0f186d056e386836712ea2b0c4aa833f06ee0da447d890904060b7c0c889d306b22bcc0ad832286ef1dbc1b3873f08e60dda1f6c473183d0f9e55f8abd02c50f964be89a087c70dcc61343e19d0e3a72155ced105563b4a1edc76f0796059c160894f134e054457e43cb8ee61dd41b143b98f8e0ee21e4cccb0ed504d609a8c1e878b28a4614410b821604540b143c18ba6098a1dfc52118690eee611820318f60b421dccbe905860ed657b8cf715f50ec619189a2875f1eb43d143ad97ce0b0c57b4377821a043c3b34199a162066485942db98461c341bb82db11a90dde61182d1067a15f41bb43ab9fde103c7f843a5a0fa41fc58a8b1702cd0e86611818f04060b6c612870d11a90e7e0b3893914510e7660f8c5b02610e662248ca708890e567e08fd686d740dc0cb90388253434c1b541178252045c57c4391823e2bf21bbcb5115762d021b6cc270ada0dca08cc11921b90dae08c90da86830d046144369921630921b3ca990902309a1b2cb11186d0d8e5f08bd9186d0d86474870d0e710d7e61088e902450d764dd89af13450d6e5f089091819048e61088150246204a094c12918410d6657a8d0f15f10d5e474870d12162cec46e888d037d045e08b8c20825304a4093881086ab309c2b6837486a72a24223434187aa32541eb433f82ce0b044ba892f13490cf6611856d05a10cee83e851520fd0ce686385df21910cde4d08cfb133d046686b819b21b1045e08b811910210cae5a8897706550cd6446888b02c50c965038324866722244438162866323a43868736865f32a4223432d92ee)) (q (ReplayFast.packedGroup 6 0x16b47f0422f845e16ac7e6422f83e616a47dd41f3800e134c7d24007800e13147c7400783e608bc12880071e7d07ce0f98f78845f167c11785a71e05167e2ce85a51dd9167626685a31db1133625d85a11d8512ee25d859f1d5d12ee25c859d1d3d12e613384cd1d11099e12182671ce9090e12682431cc10ee606b80d107710ce65be86aa834f069c2e241e5834e37ac0f284bb1c0509360d3824d097237b20ccc199067117060cc85c08b7b16f42e04609a0f64232303d0792119181683d908a8c0741e484545f5a0a6419a2f9d05320c917c680a82888bdf3fb480145ed9fd6400a2f5cfed200117a67f590008bcb3f047ec45e39f323eba2efcf9b1f5d175e7cd8fb08b9f09ac7c141ed9dee07b22e6cef903d9172e7678ee28b933b3c772400b80163a522e3c00b1d2517166f5824c834f17140d38dc28b8b36fc6eb423fa1c208fa136d0df047d096687090e48493437c87240db81b639f2116c0db1cf5002e06d800b1cfd07061168e6281b71714124826d04b2036c0e08e2a8b8b08b473345c3845a399211fd0e3047d046686a81188673431419c45c1a1860ce227ad0c109e916fe85f84f48333426c0cc45bda1320662265d097099516ee84a84ca8963424c25845b9a12212c22dbd057097f16d48244289a04e0a2213cd02504f10dae811836b097e40c21b5c36b207d16d62d985b5203a12fc81645b586d640ea2d9d0070b633fcc2d7cfdd0b5b3f242d5cfb70b533e84269cf8b098b07cc7ba426b9e8e09aa134cf4504d1094e7a0825289833cf412841f3800e13042628f3b03e63d32262c4c51eb513062608f6883db3c2c0f642459e120912119cf05046509d6780822e800f169c13a80071dfe134c7884007800e3c7a2d3cee90b4b3b542d1cebf0b433aac2cfce9b0b3b3a14266ce7104cf090c72e424d9c020792121c4bb099a099c1268e231bfe090a266ce4d1c9d12ee6f484b99b7e374a0decd5303790a2e6a881bc847f0a2c11f84b921dd08fe11f90f685170a2c25d84b921d912ee11f90f48333066485784bb214906660cc90b88997132c85684bb2145132e0cc90b6896312c485584bb214112c60cc90b485130a2425f903485130dac821427984f212fc819427986d6410213bc277097e40ba13bc36b207909ae135827703e63d5213bc4c51ec509ae2608f7084d309a413581f31ea509ae2628f6084d313047b7425384a609a40f98f5084d313147af425389823db2128c25104a607cc7a74253898a3d72128c4c11ed507b60f6825109a63c62128c0071e4d0916144824509a63c5a122c0071e4908ce13c823309a63c52119c0071e4508be13b822f09a63c4a117c0071e4108b6116826b01b6389c129422d9c9a394a0f2c1e504d209441228e2483cb393472841bd846612c40de822f03ca08b4265448595721ebc43d855e86cf0d9c2428c1e85e326044bb82f1088910b60bf80b5085905a60c081b9031205a2240cfef1fe21204266459b82fe1b3c365419d833a300a2bbc493168215dc61344a580021292247c181093a05c40b4443f82fe123a21ac2a502ea10fc21a42cf833a0b3c31743af83020eba221c17f0859056e289815a8743110c615435b83060e820cbc19714de2a9a01bc711006d0026004835a8b330734487459787fe326c20045698ad2002423b861b0c6d076639c8cd10e7d06ae0ca8513030a081c0bb81aa83af30840eb8c7103b10c9e1938c20873b0e7409a459591aa3092069c19301a50f461e88c288b2700044964591800a25ca2c7c9c9184d16360ce862e8b17235c612458991a630922c3ca2318510be600082f88b0b2894614458380061afa2c0c197154d0b361668c268aff274c6134579939a309a2b9c18102d10f4e1e98c2887ab0f5461443d987b230a224ac19709290f5e1eb8c28811b05fc046403182da00c20ffc1ff184515c60ca81aa83f707ec61141dd83ba30822b7c1d71841074e0e98c208ac3076461041db83b630822afc1810f450dc61b88c268ab7204c610454f833a300a1bcc379184d0dbe1b78c268a9b2ea4615453d975a30aa29dc009181914d65d28c2a8a6323646124527975e30aa28dcbab185514665d38c2a825f04bc60f412d825a307a28bc767183d14560bf86ca89e71da460f42478ec6307a11ac8d51849070e4688c248243002431b403d807a1a0461040db848e036c702811d1bf637f470387771bce37ac6ea81c31b76067c6de40db89e608d46f38de5024208d46f284f301b6070c6eb8dbf046612c40de822f03ca132c1168d511896354a090cdd11baa04840e140db9b76036c6de43779fde0ddc7f8440b984a234a013cc2511d2009a203c3ff05c6102c2038217043630d20eac1d518410d361a2834d02c114266158be9110611f2283c0e301c20582282cc23037206240f444ff8cfa0d8227ecc230306081c10144fb983e0b5c02a812c89f3128c0b041338266307a1b9cc2706de0dcc189804702c913de5a08cfd1671132e2658d64846b08d46f743398672433227ac339219513ce11a8df0837b06f46c844b189623682278c1b5036e0882277c0bb05ae0a52276c26118ee0992275c93f145113a68538b69215107e60bf839b03f1139e76888b91da5135e7f78a5d1fe113560f0816489a73c3c0e68f0c89a33b7c7708ed11da63b146488ebc899f3e744ef8f9e899b) (q (ReplayFast.packedGroup 6 0x1d8e02d836c8e8f308c3a38761984e308c029856d07c6012c19e475f91ca1b7c39b442987c60bd421481f115e51d5647185888ea721e45e18bb08e671ccc6114751800610640b2474f82d60a9416f474d8006059a37dc9570b250a7602786fa85330a7462d829883ff308c0ff8c4d04011d2e162825c8e8f016c01a474396a22d12020c041005207fa399c04f0e630b5c0f4472f808a00fc2b0472d817604ba395c09f07a91ca60fa8065025904ee09d81e108c60592393cbe90a6904ee60f813b016204ca392ca83151230a41c6844e8e4711fc22ac0bb07f101863b7845480bb018402e8c2684af01c4035825a84ab095c12a84da8c8f1c6434886468e4306540b3458794fe2a1c61b43c598520f142c341c1851639bc6118c211cb61ab40e08e771d15134e36a868f037a19a414584d28be31b542f842778d1e1b5413b45b989d216e225fc28b0d1e1b540de8669097e41ca1b5c6d506d5170e14585c284eb19a413a42538cd2094a134c66904d1173e33485ce845b0a2c116471f85160702121c1bd0516090a06dc28b01b508be0de8669051608bc7ef4007851619a40de80068b5b0a2c0de85ac899b0a2c0de84cc84a306f4334828b04a107ce0de828b0cd207cc7dc45a5837a0a2c2d2459f851606f42cf459d837a0a2c2ce8eea89730a2c0de84b884cf0a2c0de8266849b0a2c0de824c823b0a2c0de811c89770a2c0de84bb1d8d16f627485bc833313a40cc45c189d21702265c4e9099516ee27485ba8beb1a3c2fa45f38d1e17ca13cc6d504f10a2636a901705111c76347904e8e371a3c82845f98e221c4c0b14563950e153a181c941060630a216ec5f90ac611ec16e861b02411c563888713037d15ce0c685728e1f0584110831f07f11c260b283f306021372383c1d50082076a382c2ab1dbd1c0e2a4908e8e0311bc222469992aa1a6237fc9ff1402058a37ec567031607a237dc1fb1906080a20dcc29071a0b8c1a044138826106c61a46f99856220c5f585348def37f43bb8dfa83cb30a47e383ab03c91bd62fe818f052d1bce478855a8d0706f414584b91cdd19b6341866d03451bc604d86ef854e0992376c18f04011bae61282350a621c6419a46e99f221b9e7b98f7a8dcb3ea47b985b28dc713a483b86b50c1217042dd86d1823216fc09486d08dc32ce436ec97512f2058a197c32f08911b66237838d07f1171e5a58b4283cf0d9c1cc400b8516171c36c8e6d0dae079c00546d9845a002a36bc6ad1cb11a3e8228ac1208d0a2e70f817d1c4106f60de867f051519a6334868f18511b5680d8a8920311b46873823e83cf070406d413f8cea079c09f89a28d9f308401c85530d9b05ec0ea448994f61222026c04d004600c2317c2070c5d1b2e190846f08051b263b98775186d0f1666883c48a97159c2a546a396961a8a363c9a7135219fc5a981d48d8b2d3c0ce46c385fe1afa360c9a3027e268235fc31b05f11af63bd8779186d1aee1a3846f093d1ae604181648d131a244d446b78702059235ad08721120cec83490708d6741c484146b19d02087474145d18ba20bca0f2cfcf034f3f8c7fc411d834e04740f246af9ef63e42356ce81041e3a0a355cfef083e3fc2354cc2102ca188c01d856e8cdf19bc61346a7a0ba41c2352cc1f017604b2351cb5116a61a7461046a19d523ac234fcac70d310cfe7f7833f1fe11a760bd84e08d372d4459d46999262164a34bc349068605822bccc270af233d41494695809e07ea347cf3706063ce2334cf3712823ce2287c50f0cd11a363d2855e8d13331c4d346858abe058a340cfe71ff919de23c8c1e8c630164318467188b2111a337c95916ca15fa0d4c1a902c919a62868c348ccf112c64e84468ccb3ac4762466396a214564d18cf113490e7e3688514828730a40a182b10dba0e7a330c6790ee21cf232fc5530461197633e8b591341196e2fe818f09dd196613e828303d1195e06e80df02c11956214856d0b1d0a6e14c8c790535194e5a48b428adf30842b78c7303b91946614830108120f62327c6470669193633981a2888311042c5464b854a060c3194649836a0582323c6750345191624e849b02c102561d380dd0129190e0b781ad0ae5190615380b3053118fe36d876f0e7518f60b382c1129e15fa10bc8e311b90846108821705c518ee0b0845102d118e65828b0702cd166e373859a8c6f06c461083ec8c6b07342c54633853a318414f432b98460cac16844f9894213e2169c2d305b230d2318c03901be06bc018462f82ee076a316c2ff05f118ae0e681c28c5323ec46f858a8c4f081c10582e28c4b074c63f81d48c47081c10581648c4302841e8444396a2124a04ac0b9012a110a30fc2c907dd18766158bbf1562146230cc7170a29117622e8a851851185e1a7835102c1184e55b8ab902c518467fe8fff07563f8c7e28fce8c1f4164839460da0b241b213bd04b203e09da305cff5201117167e58fe48b6f3f2c7ef45b59f463ee22d9cf771f1913067bb8f9284eb09d426045b19dae3baa2d7ced71de116b625d8ec08b573ab476045a99d5a3b1a25cc4b91d39090e1218e788b4f397c73c45a5848639ca2d1ce5f1ce5168626990810b6e41aa269c4bf0b6e41ba25fc4bf09a616d482644bf897e416a269c4d304ee16cc81044d3898a16c480544c584a216bc7fb4251845e) (ReplayFast.packedGroup 6 0x18f4665829287930f2428b48a987ce1f1c57948a7858215e2452c95915f9012602480309147307c23c84448fcb111c634844e85ab02bc097414585aa05143f241f38a0e1112003c8911032218400385b50f3607ca368c0250b821b4201fc043007e1252450cb4d167516be2d7823291332aec284404596962ac459d402b805601141dd489780e6011c3c6489582f620e23cdcf870f363e22268cecb09a11d8e3b18c26912730ac55d853c84272d445a042118422084c07d46778e76331439f42bd833e1c3433b839885730af415c816491233a5c11e8e988e0b3af4764870489bf138c63b84de911f053c097488985c213b2443c1cd046922162398c1e8c931dec83a41b7836e1922440c43510ed21fe2d8827490fb16dc305487785c2059404f826490e7253c149440188023184201487182f60b14378444b889a3284225486f88f20364226416982e605a2433cc270ada0d1c1b748658946141a431ca89089d099e4308c1f1bca1bdc133429f85c20a7a126c24d10c336ec0cf8dbc906f3acc762883690bf1c747ca469d8aa61a7242ec97d12fe058a42dc17b101d2166051825c90af058405c83f890ab21d443b816290a705e412f424d849a047437b8de68e43106453a872080ff0594180807e88ab17f422a4723864217f43914597881a02c42cb4851984a2394205484f8176212a426c2331db63bba040c08102c9212e1fc8ca507f521260f287b880df0f4403783d886d7206c1b5828b0cd206f4262900e8467206c1194275903609d2122c81b0489173640d85cc83db206c0f640079036001a0f9c81b03e5211e2ee817b09b232cc26d417182c205c442343fd8bfa02cc1fe47218e420592423c64507e60c2a187c30f05f1211655d8b651685210e0718055006109fe0c7850a84df09fc13784ec908301740f4483f880601a41fc45ff8bfe14f241eca830cfa1cda2a6cc2b178627ec2a6483b82f2144c27046a189ae3f6a065cedf09a2139c35040c98196032427048398bba097241bc2ab1db520d6841908506ae4154306474da0fa41fc58b874c90673e747cf80f70d6d20c62b2850a905f098c12f82c901461cda416cab9075d20ae15482a31869042e085873685330a940c38298905321ec43e8162904f3e741f88f9e904b309c2ba805b06dd208e3e3855e90430ea429a481f8bc214f240ec0bb08e60fe23c4c7890cf21cd240dcefd05923bea06dc0db1cde39da40ccfb507523eca3a6d07d0e9a41fa2bec57d16ca309a40bc7130c991a163098684902b17845df83d490270c0426c48118e1a307a257c237095e15ca407c0a1058a0974406cc8904b500a601481dc9017024404e83d6901302a41e8431186220be2403cc23036207a2402c7170e32058a401cc2700b611e41b74801841a082461a47b386ce113a031c16505c2027c3d987b500c6034a3ffcc1f08e607823fec7b90ff73fe47fd84d71fb616da3fcc1c503d11a4e349869106dd086e1318c5904c9084e109821b05c51fde76882b91da51fd661483d718b20f623f9c5db0b191c6e5df871a8b9723fc0e145c98b9617247688ed31d92324475e410f8e72043c39b47f1801e004c110831908de0fe238dcc2b0a3233bc29345f5833e16222f9cf9d13ea3e7a26acc1f044211cc23184d485130a242fa4253851217ca119c23304a508b61168e8e81b7036c74845f58e3617d23f7c71b20c509ae1b58ff5201d09a6134866904d63e123f6c2691f011c761348f7e86d70dac38e4279a02609e22bec57d18450b2616488f5184110a617b84288c7b18f461340358ec200d22c9c0e50b251e061a6816109f21e02361c343072e1b0a310cc290bba1882317c62f18411a664ba86988dfb06e437e469f92fa1a7a314c62918491fae6158bbf15562e9a316c49b063e18b235fc3450d7d1d36292874c894b12841c782ff09491fa643a87ab0abd169e2e185a68fcf0e3c20247e5983e02bc09947e3871a1b2a3f0cbe70a4d1f7e5a886c08fbb24fc5a589a08fb72f0c28d47d997d6146a3ebc4ad095e05823eac8790a311f4e02c836e8fa3096c0bd8c208d7f12b435f47cfa02209e23e6cb510f9719f44d047c995622efc29347c593f630aa3e1cabb185519ae33581a28cbb24fc32e4135983e04cc62681348be317c42f947c18f3e0e2461a405d80ba308a031c06300ce09823ddcff90f731c74806836a8f6f007400a82e1015e0a6a0a4c1490eee307a3dac06f00ea09823d9c06b00e209823d8c73b19861cf23d7c88110fe058a3d2cdfd1bf6052437b8c1e8f2b01ac3ca47a391fe307a3d0c23519da16221c4cf9d07123e7a2c9c461126e164a3cfcf9f1f3a0e143cec4cf184d1e6e7ce8ca31f3d0e264ef8389184d182e30582768f33307c23f805b02691e5e1ab907120aa41723cac07104bd1e4e55f8b388f2325dc5a98b428f1f30940e18cd70a61089e5b2822686970d2c4bd8c268ab7308433e88f50ab51e3605f816480db097403682628f173b1476d46f3984219f437944b5896a308a1c8c03b0416077a170c2a5072106360c682e0896f177418084b68f0f309c0d28c9707c51e0618c838f0c591dfe83e907f09220efa3bec0b701191d362918165162a1d323bdc71b20c11de605d87688edb15b40f4476b825a318c097476987fe325c1fe476783b61c1c0194765984a0fb23aac7551849)))) (q (q (ReplayFast.packedGroup 6 0x19a2469c34311a525d66138f87099e16d24b9c85d05e2060428349719066064c413437592ee0dd2366c2c50d9925be1c6845912db11cc06c844a89cb154c0bd85dd09c925ae473853091871764461425984b208fa40ec1f112b220723bec34f0efa185a13ccff904f125a62df827892cf1fb47ca49238076075a257c923104d045e6fe81171bf506d60da84ae914b3df47b98874877b1ea42af43b387660ef41ff426d97ce2292124c24904d901ee16b80bb08e601ea1edc6d307b51d7e54186730ebd259608e85a292c73e544b0cfab116516e682f9071211216ec0cc8259047e23642dc833b2105257e7b988748ffb17143fe495d81860c4c1fd441d9d523ac42d4841c92a7254c316495b9fd23ff24abc473115f02ec09a44fb8a0e13ea43ac4c1121a22d42678f890b6504a684181288f4f3aa426682ab10fd1a1e38980cf0d0d1a0e55f88750f4d17364bc870b0d0509a62e682688b9f17342e741ed83da173a12cc11904b1092608c82488bcb22bc2f24951915e3f52459c8af1fa508b611688b281b7036c45942459dea0912458ce8d116115362a68c2a8b97172c61247af8f5e3092448c19f112120a64148c2a921f08dc48748cf919e307a48bc91718491d0e5b28742915722ac610494d881a17f41c6846f01660c84202459381aa164a25bc01d003212da37ec4970362154c2a546c389361b0a323c9790c8d1a7e37e8c228c5b27fc34f438f871e18b2115c05d045516fe2df81e4926f0f9c49b494b841612aa4a4c85d167919ae33c81d885f30c3417c40fd8bf203f43354947816a04b2216c099085925163e38514928723f4843459d835e06b40b042758b3a09d24a0c09f01a523f647e907c927b2c3483f42d5983e052416a48379db616ba0a2c145183d1b8e37188369227269c67e899e86730ce4489493790ba23040b1493587c216a2414cbbb0a4d1536414854c925f16ec09441a7834e09e2496c1db189215820e0c1c1116124ae2988cd90b1122d67d488b4923f073429846e3923e3b6a098c1310dc524a66118e6f0d5a001a479cb4f11e6158a27acdfd029e37ea094c1990b72046427a8259025208fa271c4e318e613722c5c8fb0b15172e40285ca924f24e44eb89a6924b0f9c27b4923832a20ca490c6c90ced242e4858c1e923f139c75e45b18b6209d2255d07d20fe0e942928523095523160fe88c48ed71dac60f491d8f7220647fc46d185ae04b2304c52309c5009683a80250c12417482a83570da11cde3f790748b6323b42d84107820e1cda48dcf9112191e8e48d80d90f45246e0cf81c2883b0aac76d44159fde3fc420a841d186924667798244922f21b4472858a8f5f1ebc47f878e88c311845a0491580961e32488ce8b1161215e11088568e3730ac558871a921f05bc2b9490d9f4e22d2485c2d70449241e7e78fe286eb2a0c1ba46398cf218e23fdc9770ff524166448296920708dc0c484ee91fb233483f48f991061e3a3bec5070ef9098612f8c7104c123d61f08eb291e315f46158abb09ed23b61f085aa91bb0e3446dc2e3080517ce7ce8f9f0be627c461b47219fde3fc435587209133226461548d989ea04a2390ca7b0e41235e7d388b51f9d23567ce83811f3d1b9637288b489070bd444b83fa8807100c1ff8313090508ce77782328da3421c2dd86d080873084105804303ad234e18c82f891a3073422045c79552171a2cfc59f04e9233e07080b702592336291852502c90dd61608374919719e44d147fb95522d942e345bf9fa23f8c3fd85bf1ff11d0e55d87428b371c5c2cd47a78f4e1efc2af476b81761daa464c5b50b6d231e4bf8334918b3dcc00348c388b616323a9cabb17ce1d4a2dac5b30b69230649886fa917f1dac60f47d598562f0c3ea48bd9f8a21f2451cc2510f21622430c8a3195221820dec1bd04a23f6c26b860a9177192c24348b9815e059245bcbd90a4d1a3e5f4868e8e8725dc3a148a980c20762083c1070e7501ee231807a91472a2422348918e1a228a430ca89089120d626586d090372a0c49f89a090331aac0b284199fde10647f847b1969625dc5a246e59f123df47c886e48a772a5429d47518326188a380cfef1fe21aac3a8833e89131b6c24446e3883e05921d0c601074112be0b784ae85733b4415c8ed28d0f1a1c335c66b02c514565f8822686eb145433c8374830f061c2b8436b82f60daa36ac3a90e0118f63d8873d0cfe0752024c63d02cd008e01180488d1f22a40b1457f984e0a4c665857e8d071a4432646698c1606f42dfc3ab1f8916868349071106913162df812886d717845df84da85170b242c4427790322244430836a837b20644308891103609dc33481bd051613148044025804a1b8a274c89110c21a0a269c89110c2206440d84d2896320644488861103613a4145868f0daa19a40de85a1096112fe40c889110c2206c25f45b5903216d22f2c8190bc90e5640c839484872184121422f90322184448881b045d16b643088910b59133643088910999094640c889110c2206c12845a590c216922cfc8611122167a2cec8611122167225cc861112212e208ec86102390f8644883e08977224443084ba801722440058ea51d75046601281188253009409448b590323ef2459c8911d4522c64488ea0915f20647df48ad8bc21462455c2bf0412076a31ecc27129e) (q (ReplayFast.packedGroup 6 0x59a3ecc7d91855228655888a0942701bc48a83d88fb31f6468586f8936f07c44db836e941f027c1304a0d9fd217bc2f886030b7a096426285bb210e41d43bd87cf10a30eac7fe473f8bc214f21e8c1d90e7e1ce40518a8907a11bee612870d10a111b649986fa8283307c0a0846d0265282e613856506360dba504c30307a5280e25d823293fb3fec3dc49f780a60db2025c2ff09b500ce025803286fb0df44154923924605924facc230c4605940c281fe8543063c16b82a0840b060c102462f836218ba4f9c207030608024f7cc23036215b41ee49ed857e098a497c17b081d1686834905f20e21684844892e93d7308c2b6805b0cb9054e6868b3a827b04f40a98af693d301cc03283fe81973ac43828ecb0195279e10a8c2293cb0b2411e858893bf067c22249d39842154c0bd8623036224b2317c5530c5d11561108454830f059417081869393309c190846f104a02dc34b46e38696011225dc24d0b8639dc4888eb309761b8c08849c18a0e10b24d6ca730d9125d604a87d084eb3af413a46d1983e02d4368492d925a308249bc47b08d22002475c1610c2e210a461ca83006d20f624b83f30d391f4627c89d28eb33dcc4ba474b81320232358ce811d06308c35889c88e4f02f43ac812c8d9f23942ee809f0d9b0b2447487d08d8b30ac44187268d133084164817b03a9164e30080bb08c5154644185348a4f08f443c82608a27222c145413f827e059a132cc2712ee2d941324449983e016c1ce441d843a117a1f5c6cd18410f8661082c50d9d0f76105805306550f2e4778bb90d89099661389591526163a0cec97716a6154c4224179868e0af2088c24d0b8639dc48885a307c2107475484cd055616ba084c85d0b26058a018c347006102261c5831506e100c6615803110f2238c2c48c2b006221e4471819f132a14c460f81cd00b60892026c1790a261372018c031183e016c044804d11a6242c0b48506809b128441e403198560134018868911d219f454181d9033a0134344803111d219f40ec8109022106765c68d0f111a222c4748b51033a21745a28b5d07950446615888d11162aec5a8882910ba149c5a28bb516ba2d8c36441099856222c47489ff0dfe08d43a4897f0c9d0136474898a8063044456085090946128432b8c2b04ca1804237809509f2267c02c804d00620f7411e8b971382042443343dd98561a2408884a30942195c560846f012a13e402c899f006215b40e1804d039a14fc3a18035054e0f72132c1111582128c615847d012a13e40b68448822305a4615808911a611bc04a816102da01643a1886703e218b419a88e91315042618982e1053602cc1f58165089a05e4084811104c90b2e2a886150596230a36ac17b0e951a260cf870d183e016c485449f8cfa117a224c3350002222c37f89c10c5a07c4237809511d6219a1eec46f06de0c4c36a849f089222b41ee83eb01fe042434480d313591ade61582c313bd0e2e1c586b6855b0ab449b49d793ae1d8a4f1c2c3104527861f189d7812e0dba285c3150a150ec64bb83b0937f262c60f49b5839a26d2475c05902c1235611e876491a70e8c46948a9872a17a2452c18302c90e0e1708383105508160d886230409153e475854e81ef243445288d501ee0ae443f465d85ae14120a1cbc30285131e541865c829f07c44ac880282471c34474812311d222a2044c347098e053c044883d983e016c25185071215131e263870d11d20c0c541867d006e30ac01389be899311bc02d80bb05ae141c09c44c7829e132426384a308de0224615856d012a195c27c899f00b2013401889ab05c220f40b586890946022432b853f065d20f61d4844d132a1a2608889d682d730ac43c8bc31319053e23789e10c76307c02d890b05ae233c05d812f11d2067c6158027183e038c2b6805b13560b5c181883d150619f436987390d120b540a7808702ca05ac28349db8bfa276a4f0cc2b13c222344458303137d09c6138828104c52786474898a93bf2f9c23e4169846e05a2123c4f319b2091a4edc32104fd276604d80d293af042412d49d382c211440b449d1950619f419b499b91d2272a344c80313361b7434449cf8a0e1ca23eccc2b11061f624e6c99f02c2016417349cb8bf216224e4c21502c927160e689ba8a9f2a042a749c38a0e11323edcc2b10f21f6a4e0c647131e0cd22a7cbbb0a9d26fe541899c8f931f24615491f923e04b24ddc8e90e1a16524dcc2d705cd267e0dd899e936b06440f4476b8dae244231dcc1f00b60b5c3b5416b82d618ea4d9c8f70a6126be0c2820487bf08540c281fa814f01643c340918122029c0d243dd87ba0f7c1b749ad82f205923c5ceb10f1608ca4d5c091014e0dea16fc2a505bd1a363df868c8ed7307c23f876a927b24f483e4947983e06ec0dc81610a0e251a0f9c47903e5267e0dc8160933b19f45a8885d13410b7e0bc82de9337016c23c880313be0dea4cac87911c6262a4c9c97713232d2c5548b44931f2b0c34c498d8a36343c28c413b983e036460f82d7017611cc09d498b8b123364298498998562aac28442459db60912492c97f1249258e38e89628f7b1ef43d48684930f2d2c4bb8b42930719e43b887388ebf1c4c3af49178e1a245a4c0cc2b11062fa4449497b802e005400c86a892f33eac2f244e790fe139c3d34669845e) (ReplayFast.packedGroup 6 0x173402e8c1f03d214e429b87e4819b072c847855313f630a42ee8c71058e0b240d88a0507520c9419a81810a26262c0cf8c1f089610b4475893705fe12a406687f483bf423c61181b1184e25dc4fd8c290bba154c0bd8365096a05ec2a98c230362063c2b381df0356123225acb650e862644317870702ca0c0455d84b504d9145e8478191031e0ca4594822685d3423c61181b10402080c2be85390a6614dc02e82e90f66163a28ac1cd05ae1bac60f44e5854a081c2b844dd919a204c0b244b58a4613620d5c2a50355077e611820b0082077a256c17b0bba203444a4365854e0d92246c49702ca0fcc18084e483533fc435581a888f702740d244338c3611dc2274431947628fc279441d836230821e5c70b027a1d2433b43bb90f22f0429e42f18e0e1ae2174c65f12b2309a167c16310ba123433986c100c21ce20a4cc27068e052215bc05305a101be520806e84970c0c4d2418d80ba307c03081670a2e19dc0c981cd0146210416880790066245404883d682e323e461241498ada200a09bc7ab0de501be68283a9140a423c0378c2511061e3c47f8c1f026e30843b2899b033e1c54177867d02fa1eb439f849702920c0c26d852d083905265a888ff183e423c0a48a89066e26840c6854705e105268478473089504de4fd806f140e3094611817105d204dc1dd908f11061e3c0d8818d185225dc0a48b21037e19cc4d08303108d05266128883140e2814167878f11fe308c4fd806f211e04dc0d88567039a12d460f84b305d234140c6897707960ea40b883bb1852423c24b8c251106207c03f897703621e3c47f8c1f11ee24040e6884702f60c0c17f85070836115c2298149183e01c415b806707e211ec09941498d9e10cc2188c1f0e5201540b080ab011a04cc125853d0292227c5db8bbd0e6a0c8c33e86c6886705ec60f856704b60afc1f8861b08f617dc0904431886210cc37e44a7983e11e402d87288777423c61288830f1e308c0d88567039a12d447f8c1f09662a2420d4137a11e01bc61288830f1e308c0d8818d0ace073425a88ff183e12cc0b889fb185234141d48ab1026e2a2429e82e3102904de5a58136831b309c1a3818c86bb1c4c326867306b90ba62a9908e831b1e0c6134171984a220c5038a050f1e23fc60f81cd211e01bc611856713f630a468283a905d206c4259818d13ea05c4296852b0a520c444b983cb01320eea174cc2511061e3c47f8c1f039a423c61087651336060462c8099013e185c20e82e90a8e11cc4ef43cb83021a7c0b185f900ba19321ddcc2303620584475805503a20eea0c6c09f185105c604c908f1846159c0d88c2511061e3c0e688ff183e12cc4fa818d037e2ac40b68170831b423c611856703623094441878f039a23fc60f84b313ea23dc4808c59107a0f2c0c0869f031a058c2fc805d184e261432643cb9696423c30b81b1094e2a241e584ad1512423c30b85670a7e10cc29e83111766058447580550cfe0ec44eb44ad8a9612b429e88eb03e62ecc33f84dc894f423c30b81b10fca14fc29e831117722ecc47588a50cfe309c25383b089bb0ec461344a78f622d7c2c3441da11e14ac23989de85d33084474841d0f5a0ba220ecc23211e12dc24b883b02ca013c1dd8b510cfa0572167c06f13f634141d48c2511060b3c4c58c1f1852220c3d1908f08b211cc225417182e2125c1a7831087e3125c287830a866718542c642cf9852309444187a3083a0fc484784590896308c2b382c90f1e23a40e688ff184210e460f80a1094e11a423d84b302ca0ccc0bd892d100218542ed82ce894f30a484784b715621cfc40483d4883b423c2a387030ce10fc6847852d0a5619c2025c5dd0095097e04f825e86cb027c12d431185f60c42014c62302ca00a4168433398521754215872a82bb082c20e413d92fe205a093c53d094e178403f406f9576308c4fd8c29140e34141d48a05211e270c09380d1184a220c2e58c1f027a328429b8547112617843c788170e260b5c02e8589136a0b244728515184e200c23c80350e5210dc037413d940a049c50389c313f630a468283a9184a220c06885cb183e2aec611908f0f1e205c389867313360b5c47b890100ba162431b8c2111de1cfc0ae8c23211e0d1c2b68479136a218c28a8af315ee1d8c01a8b1f16ba064c09e89a307e227c41b2415d984e2d9411387b115fa2d144da8b530a7214cc2b5855d02f622ac3f2869d08ae114c1df41279576341419287c715ee423c5028a070d1e0ccc2af812702fa25145b18b5d163e270c4fd8c290752137429f852b0a8e224c2f08acf02ba138458a8c25184e0d1c61187af0f1e307c0e688f700b611e42c388ca89bb3094613834718461ebc3c78179183e073431b805b08f2218c09e88ca82a30bfc26e413d827a05444d448cb98460db401a819307e3059c1f888ca9387423c4bf8b2d0d1d245e48b8c24914b11e44e143eb8656080402988a4805b080401681e883a73084162817b07d631fc0e9415382a62cf249dc9b50f6b31fc0fd4077813e10341ea406f813e01bc1ea808700ea1ed4283807704b51ef622c886e8f07308c0e688ff031a307c23c805b006a282c4e74137985630941e58ab111062fac3ec853d140a281c5188a3d17661e3c3d888f712022d7c61b83b1064619cc33c81370b020c9449d87830f7a))) (q (ReplayFast.packedGroup 6 0xd1c4fd8c2907521c3401482d90a2a18ac164823d11160cd421a885d02da19cc09e85cd00ba0cac0638b53169605ec2ee84ad031a21dc13184f901220952014cc250e1a01bc50280cd13f630a41d48029047a0cd4339813d0b9a177402e908f13de308c2b68347013a0b2416286eb07961d2405183d104c20244170409d9846423c0d8856d13e627bc1a38c2900c600742378034805301bc611908f019a15b40d889f3184a1c34082834713f630a4682828b0e7e05640b789fb184601bc8478c2902b2114c54484571a0a30943868a07140a0a2c066856d036227cc4f783a9013a27ec614815908a6115c6828c250e7e01bc386828b1846423c066856d036227cc082834702fa0d94014818d02260cac403820d0a2e09c42b488011056109c17980c103350276095809d00ba04f4192868503020644100821902ca027c256409da11e04ac5a58c290e7e308c2b681b113e627bc1a3832b100e14140c885170abe1a1442e86731346268418181c9070206cc0d28161013a072a0e4cc2902ca018c04f828107a615a40e4416f82f6154c2568365005206340ed83c7125e13643e8851d0182029402c836708ee0dea063c56d068e30a40638c29086a1754154842f00c6098c04c8091084e05bc0b087f503662a244d140c786ce031c30a824a818f0d1c614880106ce119c1b680c7070a087a125c5550fe5087e12587f48433423c1a3821900220bec27c82f8843311440b08099085e0d9c2fd8568839702641e941c9885620020d9c381061a06920cdc0a50349063604c823904b905664fd8c291a0a309439f806f0e1a0a2c611908f019a15b40d889f313de0d1c1d4819b013e02640b2818d00ba016409e83250302058417d892f0226423c1d480cd068e10cc611806f0362281c5028c250ada27ec6148d05025606cc614908f0322062428b868502c204f417d830d00ba05641ec41b3900e080402e820d041204f4192818102c20bec17c83d90a7e14a421384210b1a30d20cdcc290e1a0a2c256418d9846423c0d889f30656201c28b809107b2284c23d4113800a3094386908f019a308c4fd8c291a0a0ea402e805b00b204f419281810f52044c0b0806105f61afc2188af7159e14f20acc0bf06a904ae611856d02da01643428191100d04165028c25020a0cd4474898a820b04ac066806f140e281461289fb1a0a0ea4611908f036215b44bf86750e32068c02e832b040e07240e78209041a191c33680d116a227bc1a38c29132a05641a381051851056647489bb11aa0b3c3ab875b0eba0f2c43b8a8901460014405818d06a904ae84780cd00de27bc61181b1184a15b41a389fb185234141d48195025625fc33a87190346191c02e832b041a08240e781c9132a04144ca88e913760f2c05184ac82572814612833511d2262a082c459101e028421985d50bb61cfc61a823d08ce21dc405886680df309403780f598422d4433e835e80df30845a88a05184a308c84780cd068e27ec61483a905de23a433e851508be01bc3de8c1f131626540e5823d066a04f402e86bb211e0d1c22c843302fa308c2b686150a8e0b4410c821f01ea119c0d98c3481eb00d422580f50de101be6108b51140e2814612867d11d2117c0378c230a2a423c06683471a0a27ec19c861b0c2a151c0828ac911160c9c4c585f5183e129c02d84791372089c01a4105984623a428a8b51211e15b41a383a902c621744cd85f9027a2e745c8859500ba04145a2856302560b4417389b502b2057c4e38219043e08ac3ae82cf0eae1d6c5448a7f0b0e066c61a84670852219c0c681f106b22bda19cc06f18422d445038a05184a19f4474845f211e03341a383a9112216240138595173a0cd442e812b168a04f40af89c7020a08ac167846f10c506ce41585d5036508ae2cc8339045504de6108b51026d03360668c24834327742c140cd9a0a309c4fd8a070752281406681a10e863082223c05d05cd0efe435845e834321e461381a1077e111c43c81cd0f1d111e2238abb103d111e2238ab116ca1ec2223d08f184606c4173805d040e082c61389771852154c24b807f03262d942bc82c10d0604f40b143bf9846068443c8c270a2e25dc6148abb16ca2644113826d103e308c472851511ca047c8478c2712ee2aec5b28b4516a6308c103820b10f216240cf870d183e0efc84785390a6614dc223839908ae24dc290869c877f201c02e85790582064c0bd84dc86cf115c229880080d301d4034829685d3115c229850e85a70c0427141df93320b044cb810e8343423c61181b110f2309c28b897712b2239428a8201040614e429b805d0caa0d9c4ef8588819b27ec6148d05140a033461381df03422ac45b287b08343114c22b8c23184e145c84785dd0aa605ec0d0820b04120b4c42384b7107a0fc41e382e105ba1b3c29389be85a705ec2ee8c2712ee2aec5b28959044e09b408f82d303260a9c04f82c10d9e149c337857f0af214542c4836700ba067c39442d38bba233427284dc834305ec84785530bba308c0d882e902f6154c2ee8c230362159c24b81a104021a7428682d285d32aec5b2874304da076c45582c90a2a0804299855d0ad60efc34e41df8e863082066cc27019a1d0c61041cb9316191c19a40cd9a0a308c613851703be281461182c90a2a423c0d88c2712ee0ea417480cd027a) (q (ReplayFast.packedGroup 6 0xbe01781648b8f0b2418644cd96ca171a247c18b091d09d626682748d8f308408780f50d8e059a3a9c8e3114510b61cd842c860b15f42b3830489a7307c23c84d28e8f07142be8c2303f631fc33846d1984607340c8893a81870c0406183d289cf217434d427589ce09d2269cc1f00b61b420f2c1e50f7112fe25f84d3210904862b581208d2b1a540b743fb983e016c48540a9862602a41fd4695815a136a10ecc23043a1a52371cc230aea063c37182d700b61ed234acc2305ae1a523a0c19f0b2907967ed81e4821f19f40874569854e10342b4473f90c613fa39dc0a110710e7660f8c270292016c48583190a0d00be0178047073904d660f80b113d204d20ffcc23100206c40ff45b3921a22d43cd85b28dc7308c02d85750dc5124e2498b3b069607da39acc2b140e1f622edcc250062308a213c34f1382185a210c42708422002199c5db058e115c199433d80b60cf2398c1b1003e006c00b856713e90e3e1a7838e8e572d745a48b448267307c2398132889b0d2c2264727985627ec3ed471b8f6a07a2387c5d71ee61c722c2c697114909762a9817b04ba028c12540978afa2d940e2832b06de308c1f180970c45122e31982e106ff0dfc1be41f7984e11bc0fb436b9852122c2c2830306d51c2e0e088e918490c6e613847906351c0e6138149068e11e402d809706d90d166138319068a0dba1f2cb4b12660f9229ac6010a6910ce4be843289e71dd454784f28de706c43b6455d86061572376c5e11301131e33e88e9098e1a16461885c8bbf1a14611408f8632023c20045d78bae177c3cd8f948b4709342d146eb80b611e445f46e39846063c39846cd9cee2442242c6970f790b960c082e5090a157c0b08c2102fa103a179cc3516120bca363c67d0fbd127e7648ede828f2d4424f40d3828e108c0694075984e3e1c267891a80cf019c03a83fe8d831b2412546b990ba01120d9c38d03651a4e75482ab0b3d158e4778562822339bc6118c211cb60442168c3470ca900ce01982d08d1f15f42b68b408d130e341d4871b18511a1e300853c8d0b060c10380708c4b1a2c312458d8b1a30aa18dcc2706362092321c1890c850ef63df83bc84c719cc40d402d80da00b413146759116223419a885d132204f42be86928b5f2ce42be81e88b5b16b415585ae80d3308c03880690c4514ee5f6890916c614ea049c093185519c62be87f882231ab40884425884a1662337c46f11b90cc633e83308cdb15f410942eb95060baa1f5cc1f009e223a108c5e1078d020e10883ea80fb020c03e8070856f308c10582b68cbb0bfc469465588de1c922b9cc29071a194217ec2c30b190be617e82f88247308433e89d11272048a187c2fd061d0aa66158abb055106fe01b81be82e705cc2b94609860218221f6cc2507d9194e2fe870e8953308c0dd805509510f463a38c26852f2af41e8407198460804628820280cb0194038829681272ac4049437786ee000c0d4464d9396309231ecc2908b2106a26fc3010a22137a055c0ab1855184e1a880228157184c049cbc1078d023604980ab011918c6036883c8c5f067c1cc8473102111a62348453089518964ee82cc881f0bfc20745f781760a7a2eac5e10a79172e613847f064220922dccc23035e0b5c02a84fc8b432d94136459995762d9459c459398520e3403b4295920a0a522c7cabb16ca2ce22c6cbe7055233ac29a45838f720eac7fc456981662502169c16507e60b4a2aec67f134d15460df869a8a9f21e447286348a9717f442b40c38152030c26c400996e600220adc55302b511c630d847080132a5c00445299846159c376452383e22564200451d833e1c34442844a88e311c4090402183ae00841954177984205dc103892c8a2f30ac192846a8a2b06c42a5425f8bba097a289c70d0db62a0c3b7867d11d21d02116c22d1d02036c38f8e5b1cb2321474143eb87d6308a091c123184112ee4e68c22897312e425d450f81a2278a282c99f11d5138e25c8a0281ef03dc61344e19336309206ac0d50d0d066e11c819a80ef01dc61444b597ce164a254c9b918450f761ee8c2288f727cc611447791ca1b32236c3470dc5119e474868888672ab423644318aea276a217c995184910ae4dd8c24885325ac61243d78b7216821e8c9f911810f2e4fd8752878f30ac29e8d050a310e165d78c2a87030d2c4db437b8c5e30821afc1cd0e4d0d565ad854e82d3128c0b44247848e307a19cc7a118490c9e1a48630861b262c61242fb93fe263a178cbbd11e506a60d48fee85531f8461542818032005435842718bfa0fea130cc2510f223944c5425596ba194a125c73b059218f210fc8af183d04ae60f82d7025508665b287b083f32d944c941c98bf6179c40041b385c610020cdc0b903f105be27082f103b505661bc802f06dd04ae60f80bb0ffd044e644825c820b189461040cd8aa230aa063cc25004e0cd44cd408193ee0b82016c201005a020204ecc2705ea31441bc408b931a30aa043c5dd05fe24ba037d083217620d201ac3470f7900a655d908f184601bc0d880cd0ada0d1c4fd8d05075200a460f82d700b6197423c89f3100e064428b8429029200d425380af0a0e04bc043808b00d6225c1eb84370cbd00a6612802910f223944c5409189f2197a014d08f019a01bc4f78c230362281c5028c250ada) (ReplayFast.packedGroup 6 0x1f42287cc2b0586143c29e47f39ee607923f6c3470461017e60f84790d2e038402f404592ee011202fc05f0259050e61489fb02851fae5a88b3c863b309c1a3831c8fbb067c2c4439f983e15f43a389e107c6060c017435f86be0e7a3eac9670dd107967bd81e48ddf23d437747cb8f96239449547cb80ba239424347b5831e15d432847b38f4a119a3cec78b0f270d1c054478b93be1622243cc1f0176121c2c4436183621662048c347012107963d1836081573b9c34c4025a1763f1c6148fcf1fd2214450687cf20aa0a2401280ab03c91a7e61586ff02d50e3e34f838f0a0d1d8639787b48eab28040b5474b8586142238dcb650f2508666158aab0431121e60f819f08e6247a061c0c318510d6e300835b090d1be66108161036e0f82017c729005d16c675e82ab0b611ba637487b28deb0aac3c546ef9d8a1a66155884c8cf73aa43f045ef9efa3e243728f911f9e1eac7f485ef04a63ff47ff867189ae19b67ed8fe28c4320ec03f4143828630a2202c2e3071a10120bbcc210aa605da2e8c85d0fb916fe613834707a116be7bd875487230b140bd855303620e422c5c16310450d061a08a890f9514d63108c288a3f3df4260451980620c9c610427f8ace09fa14fc8b9053d13be61085530e0d120e7ed85be88cf20cc3ce443d984e0d1c2e544259856281437c442392f20c6c2f243e98e1a18dc61143db8e1a23842c543d5985220041b3842307a90e4e19085fd08fe213a1c5c2a510a50dc61538a0e86c325843d9831b8f363e420d2c1a5193a0dc217ac2c518421a6a12bc0fb0bce095a05cc0b907261d2a157cc2914020f6a12bc2af0a3e1742112c09502c107be06b80e5111a1382008cc270026004434b831a838f23a4610855308cd044e4de89b11351040631181c70602030426c40238176196c64486f4801b3094112811318420e9c1d180230fa200340bd81ee804730ac55d81131842040416b80231116223402d885d02f607bc0c485ae844b040416b8c2b15760e9c1d184c9001a06243e8867109ed07be0898c2102020e3461482d7004608f4615889915760ea43ea864b074e0e8c02d847f0d2e0884283816d10860c9c11283350d3218b4498870d0eee19fc54181f11226076439e82f507160b2405186ee82270e3461482d7004630ac55d888b111a00c42734101871a30a416b8023047a30ac44c8abb111622341d383a300b611fc4cf859d1842109405481010c962aec212811307d20dbc2be8212822713bc3db81ef06e50406264890307d219b41b740a986961a6a011c36118562aec1c68c2900b6008c6128899104218041128903044206bc61088e90619008e6128361022610f46158abb10422fa41d48535071a30a428c8bc312060884011884301760a540c1805b08fe04e411285e108d619ec38681010eee19fc1f681d918420b240bd825702ca0c4c4ae80a90906067426c436198562aec1c68c290746141c612889910421804481411398562aec1c68c2907520e9c02d847f184a22643ea88210a3218042f080bb044a240c09c86970442210c386877710c2040433f83610e7a076461080a3059211dc0bd81128cf70e3461483a90fd5093612688b11cde168a328c71b18450efe33d83be863b307c23c87f4818f1fb4614838d018e151c29b8ca10c2a186c3f9831d018e186c30a85370a8e1fb43f981cd18520e343a18c27014211640418340863b194421b8a89184a23a433e81cd184630a43a18c2701060fec66c830d063a009c44680a30bba28244ce4651984a23a43a18c2708de07343b08c2318520e3428e833907da08f432585dd0ca201dc0b247f5983e309c61184a707a1020e0418c228fe71d0c6118c270856307c4f5839c8fdb031c6128743184e00c461147e1926a0aac426462188b218823efcc1f1bca1bdc2d2458d92221b5c08e40258fde009229ec3250b1910262378019062606ca041c40d0812020a120c24106c614f216dc8ed0dae16aa10ac21503f5031e5a88abb167625fc1b48c2305b6309c3ef83fb184a1c3406347df95762d4459d897f06d2309419a819f07d91cb660f82d70e59105e2be856d168110462ee880e870f082c103866e8707188c208841710010df61be838705c10df61be83828f7f16b438247bd8b4623b21e0cc3510560f023dacc29071a106c328806b02c91e8675e82ab1d8a091208ec11d116239bc4b242e590f60b92121c7a104851ece7d688b28f573eb44a845e59f5a17923d4cfab12a1175e3f685d68f471fb47cb471d8e3a175a3aac71d1f2d08ce76e8232845b08b475a45c3845a3ada005c22d0015036e06d8eb48b5b036c75b45a981b6002a274c4e90b5116ae27485aa8b4f13a4759424d849a169a2bbc24d0b85047608e85a6892715dc24944b9897216b217ec2fd18551bce3aa8c2489e713cc60f46eb8de6308a19ec33d18450eee3758c1e84330eec6154173846e05ca06acaa90431034606880d48d8b1b14615448f835a123a3a9c753184910b6070842c87930f2460f47318e62308a1decaaf0779190e11b86428c27038c309429792fa0a5a3aac7130ea91e8608e85c2893f3af4155849e8a1f21b406b87ab0a1d1e0e19286f88d8b2aec362476d91fe245a3b1c22d1d52002c75a85c88ebb17841c2441d806210723adc1b50ca51d5e30088928163307c05889e9025d))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec83a8ec5109a3dec7c8890d1f9e3f8c7fc87b920ba41c484484cb11b2002c2e485cf0e3a0e542f485f10c0e066411f811921cd07464f7884e82030744080438f87ce162a1c1c74b18550dfe3c18c2a85b314f461540ff8bf603fa007c00f09f5048616c812086671ed46114323877e308218bc37f06f90b8e00f840883df07bc61240b9847202e2166c3db184909fe05484e8831315541994173893a05ca068c98501a102a612685a6806b30ac024887917ce224c01a889b061900d661588790092307c06c82d707962f9c55d8c291042116416684d308f200d44378485089a02a40c4827f16710b360248c2b157621e41e58c2908b22f9c4108c1f184e25dc4b6858e84ff1d1c6104147828e3082121c5530c2e1452120c2431221087e2af8aed08c1080e5b28c1f05ae11e402d839e80eb3dcc03a41f198562fac39341978d7e12ea0bbc3af0da214c20b5c00110a9050600b85b4809f013c101413b86860d243fc413380b21ed2081c4df02c903fe16c847080cb125c2fe83170a2209fa024c0ff185610bc2cc8065185621e407f8049185230840d881770b8e25ec050863c809330ac07f8103026600245e1887912ee2d9455d889317b20c3439588df11ce12641208323151e0b3431286910d3e1a0c02486bd032d04ce615810305f620ec5e1859900ca21e407f85190d7611bc3aa8133033e1c6422582c308ba1a1c23e8bd901fe20140c08c2b0e320b0c66c8599068e11bc0048065184206c40bb887912ee2d9429f872b061a171c214884311be25ec35483230482100c20f883f151e07c42c0874513a904ce2cc806510761aec0818c2b10f203fc31485990c2a186c1a3846f00ca14642b6800910762f0c61081b102ee16244bb8b651576224c3ab853f07ba0b24473872b17b218ac0e18403093209041918a8f14e216043a489d503e220fc35483830312210a081c83b18562f0c2cc8c2100ca06c40bb887901fe309c28c86bb08de0d1c0b589ff11321d5c29f81030b8e20144bd81811086059405980670fe21142081cc2b10f223942c440ff9856019407f863b0e86309a07fc59900ca03fc60f806512de166207fcc291076307c16b80bb01b205040998c21036205dc4b6813b08b6040c07f81c90add049e7b98c271f0e133c4b140759ef601d208dc05d05cd0196032870d185621e4472840a80470b5c01140c5983e013c1c7811a80cb30ac0628c1f00ca16643a1843c80cb30840628599183e30ac2a981b1092e11cc2b382e3033e01946158abb0b32031460f847310f22fa444c881b104230a40ad85970256049a032c5fd031e153c10f812b00ca0fcc13f831713e90b8e615887911ca102a0ffc5771cee1dac2d2880b0ffd031661580c5085e07fa149c38d08de27bc2ef88da83ff0a4c60f82d70176031461588790de607fc61482e30ea61d0c61342e39856031c06241ff8cfa21e44728bc311861a7c16187e90d0e20e2062cc2b10f21bec1f58c29071a166460f847305ae0b8c0908c2b18420e740d88abb16ca0ffc0cf851d13be087c09580c508ae14e40ff43ff985621e4472840a824317ec09043eb9856239436f83eb08c50e762a98c27073a128c3f642e3984230ac43c88e5090e0b8c47286df07d6118a171cc29071a166430a861b1856307c16b8473036221e44728abb0a6e2d94205819f0a3a04ac22981ff817611ec171852307fe18042f38af3032207fa243cc1f184e016c243429398560a4c40a8c290a821d4c3a18c268ea730ac2cc81790ea5150614980c718550a4e3b68c1f08e61664610881518520e3461588610a3a2a242a08599102a30a41c68c2110c214745448c2b183e14fc29b829310c2067c1fd4293984e2d9414945419026277c61385390a822d94149c293120205c2149cc2712ee1c444c08bb710361f2c09e82f11576154c0d8887911ca21945a482d7106609042598323052625540b1858b07721a0c0be889d06161e24466819310a521964bb8b4490c3239419c48138aa6204c25288650fd92056615875f1029215e04387f490a7214c61346119fb618421c1c5df00e2082c1c140678166019c14d43838706100a3d5cab306591846308831b1fcd1ea67ed85ed0bd23f9c1d58fc503c90c6e3d4831b0f5516662cc8c2a89f7307c05d847309f50fae60f847301760b5c09583eb033e19da429c2c110e6059a428c91d20b91da6059840d0ed116662cc887911ca0c3460f805b090d153e16b88110a9d213e1ee857d09ed210e2378313061e215a420c3a90c3920ee1d4816a9073064414a446390f22aec5e186871132239460f82d7017611cc0b583a908c617d409a816503060a522cccc2712ee309c2cc4835827a154208dcc1f009e00ac08d483391be26ca411c0f30b69207e00f801d08cd03ce07580ed104d03c607880f3104d005e00a801708cd024e61588790125206e6158be904311dae3b5824c902f3dcc4af84c10f55120e24187b8852330a47e383ab10f90a3614682910ca120563aa874a902711bc1a383988d3324d434c46a5983e11cc352480f92ee203a2d9c5b31f9d163673b858c901f30ac2c746a5983e0b5c35246ef9d7a1bba08fc95916ca2bf408f82269017169c36b88f4901330ac55d89450a2d08161028164900f23d43d047ff9d8a1a623e5c7cb10f230aa3fccc1f0a0e134c0b047f5885a) (q (ReplayFast.packedGroup 6 0x3f6c241897103fa002a03ccabb16a21a6c5a0879306d225fc09782028067308c6138c1f05ae016c2b6855302d211e41a3870307c601e40bd8c1f05ae00ca03cc043040a1ca41a28506809705ec17082050d9e097c11e8588805f309460f8c2718463084474802f15760bbc5a8817d08f2031c3c9804b0d360da44bf8335001a1e2a025cc1f08f20b5c02d85430a5e10744a3804b185100be6128c211846307c16b8c2700b62aec1778b51082e05f423c879307c62784019869b06d201e44bf802f025f0cd40cf83ec8067309c55d8793018e307c23c805b006230a42ee82bd07da00cc11e812e8067309c23f805b15762d44347879313c20f8c01981e880fb309c611807d07f5025e7c48f731ef63e447378dd109fa09d203ecf73184a220c611824f0d5a379c60f8f89184e37442bb8ea90b92036c0cf8ee703da0fb47378e5b0382168c75880cb0fc224642eb896708120c6c80280e101c622644c08fc70bc201f400a801b0d561e942cb87a71f9e16fc8478553068e13e411884370b2501f660f80e1184e2aec1278c2300fa06c40d6859d09ee1a5c2be8319100501f660f8c2305ae308c60f824f184a220c0cf83ed184e11fc07080e31302178404b8475211e22647e38c29200a37447378f891dce15dc75480db0382032c48c86ad1d62396c2d187e112ce0c6c2e48f7303da175c2048de720d2415403e8c23183e093c6128883033e0fb4613847f01c2038c4c085e1012e11d484788991f8e40146e88e6f1f123b9c2bb8ea901b6070406589190d5a3ac472d85a30fc2259c18d85c91ee607b42eb84091576016c6f3906920aa13f42cb81d11f9e23f40d4842880fb1ea422685a9075617c447e807d002e13d42cb87a71f9e14922dfd0550bd617c483484290b4e208c25545258b6a169a23ac17b0b7e1c0c27c81cd088205ba04bc24f0aa62d4c60f8c2708fe2aec27b8b3b0696025a097c4750f2a04ba217c34b13c1093e6108be9183e309c612888311d22aec41080c708f21e72061c2e1049e030a152c5250549034e7ed906920aa18447e787cf01a610ba2e4c0db073901362ee825f009a1c222e3c17b0c61092e54186db0ede092a2e1c74d074a01b416489828b830b2447481da8b7b0a9c04f87690a4e13122d4d05520fa1fcc22643779f8e30a482a846320fe2c5c29283770bd617c42d3d05512b617143e787bb0c92169682e82778c0e1ad413b40d39fc6192483e907f0c0e149458b823f0e02034c12c45199f9e17144ad82790a310c6e6f38ea91ee63dec7c8881706361e9c2cb890d1bfa37ec0ca8785104d155643a890d0b2e15543d3404d8bba01341e7838a8b33005c4a145979ee63dec7c882748b17120c82e40b981721e022c0c4790a0e0e6213ac27512bd15c6305860f07ce14422b7c2c910b109d648687b304e90ffe7548dd10b6a145407881950fee2312037d0550c92181c7e28c291ba21eec82e90710d6a0664037824920fa41fc08c8b15162e132c0fe81bd07fd15560ca80f103f903be07784ae880741a47e28c2920aa12ac3908fdb1f9e1844201454f9fc606da22ac479064211522a0cbb5116d14f6483844a8a7313143f840ef81de07f228acea90b6a207c00b846705721452298c9610dd2207c00b82b9109905360a68c3489d3374460f8de509d114662f587bb0be20b7228ac7a5000d107e6e887de85033aa42558281083d1026373842284e341a47ed905504e10f16155824485333f6c7e78fe320d241544b485b70c92181c11f8259023216ec84386b520fa41fc82e8525162e1c0413542718c223f3c7f18408826317f405d8473053209c4425813107891316300847c836f41a482a8ea90f9e192422586070502005c2d885b50b6e27f482e86b520e20664037825920fa41fc08c8b1709960cfc0db444ba0d24154324872109561eec843905d20aa41a425584c488073f8c20142a5854a15c216ed05d05b910262f887cf0c92181c204823f20fa41fc1248525162e0464380844a84bf0a9c12f4511a10e01ba27dc6810f9e0a242db860b1fc61eec26f44e98dee001a26fd05f07ce0d5c15f42239556088a20fc8ed055621fa16ec3e7057f0fac20f40af85ba02ba005d05d0756002a0dbc60b07fd034e2258118815f06242a984b7036a021c0bd85dd085a06dc0b08613107a0b84057809f06ca0afc06983f087af181c1eb44d38b861c12262d07100dd12fe02381a480df0f6c037444d9fb60eac22644bb893a15d432286970fa511362f4844c880709e4129840284ef08fc13b44b18232096224ccc27183e00443fc41298c92421c2dd85eb0f7617c482e83eb20e204a2005c4bf0015117622e824c890f423c2dd4485869a197a226c5f1089911c631189af02c9118e1d584298bd6256c1298428883f08fc20f427784ee096222ec6d70d9909067f180f311ad047608e86d70481116e0c781fa889b1a04214444b8f7616ec82e86b4885f0ebc7f185f1073e10a630187cf047e192420fc259210e09da204c5f10f9e100e3018649047e421c12482778b760462128c2511ff609da135cff904d50ffe306908487d71fbc30243e78fde41da1edc77b0c090efe7f48ffe875f3f9c2f6439f9fce3ffa1cec5a90b9108fe85d85bc833342ec2e04119a1761312005c4b1045a1c7c73b85a311623ac4268891910be25847f38ffd0f9e) (ReplayFast.packedGroup 6 0x1c340528f731f1241546e885771d52172406d806d211e2aec737845d1d62032c2e7809701863af43d082ab1d8a1c3c42f8ee7109a3dec20487a901d6396c2d188ed0b6203dc3088253007e3f1414c85b5002e03cc201403f984e029403e809708de05ec61185dd007e023c0368abb184601f4613800b014a309404b80c302f6097c1d585dd20aa3aa46e885771cde117475880db01961e847b985c90b9e1c3c7c4885f1d7a3b141558ee7109a10247bd86ad0e1a03ac72d85a311da03dc30885b1102e2a0c8478fdb20d20b2431f85c3095e16d47e889691fc64014094408f912a06341e1859d011e197201fcc23184e002c0528c2500fa01b404b817b04be0b8c311870d157603ac23782330592170444a821b110207742ac8557079a0f0c1ee803f0af620aa119cc23184e002c0528c2500fa01b404b80c302f6097c1d585dd20aa3aa46e885771cde117475880db01961e847b985c90b9e1c3c7c4885f1d7a3b141558ee7109a10247bd86ad0e1a2aec0758e5b0b4623b407b86110b62205c541908f1fb641a431f85c3095e16d47e889691fc6401409440eb8cfa23a434d80270d09030e386888311fe070a04bcf731ba215dc75485c901b6308c612806d1cde117406585cf1d62423c03e86ad02f602947c48c2718523f1c237838d012e396c2d18079126a1c3c1ca80c31d7a097c05588ed1dce1f5407b900501d5030e612800b0e1a220c47f81c2812f2aec119406d984601f40bd800b184a1c340528fdb1ee641a47c48c2720aa37442bb8ea90b92036c2b682d10aa606c404b80310496396c455824d1d62032c2e7846f068e1fb444c84a309423af43d082ab01fe3b14387885f1dce21347bd84090f523e440408fc5047601b42e985d9097a1f0483e890d0c223f3c1298fe3200a1f3c12886490a2210ec428907080db308c2a981b1184e00c4005846f068e08ec7738f891ee63aa46e88e5b049a3ac42bb80db019622643d0885f1d7a3b1429882ab109a3dec7c8856d01fe05ec455870d0496415480285f104a201b412e843b095e1dc43bb8819121a13243408fcf04ce153a04bcc230362154c61382d10ada05ec3868c290bba11bc1a38189071a025c61485dd02f61c3433e8331105e028c44a89c501860ada04bc09701fe0b8c12f862303ae19fc417837d13ee030a128cc271f123dcc7548dd1049a3ac42bb80db01961e8442f8ebd1d8a14c4155884d1ef63e4400586f718460b2416389830e421a043e7844b1fc63f3c07b890d0b5612bc3e08de50bce1eda11dcc2700a6010c1b64081984e308c2b680ff068e11bc0d8855302f617740c482e304be188c0eb867f105e0df404040978bba06c42a9817b184e01b421d84ef020a076c0b281010626027203ec00b184a1c346138c231842025c018807d07d9025e6158c2918423094613823b184a3084474867d00161c3461382d113060bbc363897f12fa025a11dcabb08de0e3411940eba0aa41a461483ab1fb61a047e38fcf1fc609e432485e904a604a4424874d11fa0f5c07580170c160a0446440a59856002c5f380a5150627ec612870d157614ec14b875d08fa1504414888b111a0cd442e8673056a1cac0bd80c18d921cf42b781d8814b3dcc00590691f12308c82a8dd10aee3aa42e480db18523f1c612870d15764014175817b0d5a097c77381ed057a09d4005870d18523f1c61182bd1d7a37442bb8ea91ee63b9c15586ad02f6177437b90691f12309c82a80db068e05a42a9840f036206242c08de5023a3ac4065891910be08ec611800b0362154c613834702f617744e289ef0bbe059418084d901820294237809c8477396c455826704fe1a642988f7b1f2209447e78dd10aee17240f680db0dee047406589190e1e0e5461383470ada40141d5838d01fe17ac4ad823b0efe17c43e786490a2241c482e87bb1252171213ac49f211e09d448c8e6f1cb60704387885f0b463ac41ca89350d3216c429886e507563f3c2f585bf0be20b52175cc25001630843868abb184e1e4c01381ef10ba195415a42d5802e149215ec88311fe070a15acc2111d21c344c186c684eb1c345a8869b06d225fc19a83ec84a33aa4486895f103e093e35885b0846723a45a887930d360da4463878a80c725f4175401b803a006c00a85dd04be018c0be855a81ef3e2411986af01ed08c67f1801711ad08be61481d1013e10341c683030681074661485dd013e10341c683d283532a0c5448592829b09441178fc5075609aa005c00b1855052e23387c1056a27b2097c8e90671045683e907f092223f4290814b029901f661088e905de2a0c33e8b51022a00dc03e410b93ce07ea04bc10b07d901f642e815280f33aa449a83c4806708f4235402f847a0fb2005cc23183e309c02d802f001606bc0d881ad157613dc2be84790ff204ec18c836e8017308c6138c25005e1ab46e885771d52036c03e849f0b923dcc2e78c1f05ae0aac75e805b1bce41a47c490550066423c73784fd0b1a3ac476287a10e3a217c03c8e5b0b4623b441b84091dce025c18d85b10a2a3f44802800b025e309c60f8479211e0b5c02d906920aa118c0d480150e520a9c16a86cf0956067c33541a9983e0b5c61388fd056e23c2097cfc50b8a17bc1df829909ae169a005cfd120d23e2461390551ba230a47e3846320fa41fc1bb8b15162e))) (q (ReplayFast.packedGroup 6 0x309c61186c3003e027c064817b054e097c367852708a20142064c01f011230943868c2918422d441f6823d0035014631a8132803f308c61485dd0016309c1f9801f02f606ac0b28709062a30a4613850108de0324202805109750326613832108de10c40cd84ba803f002c1f98089184a1c3461485dd184223a401382ef16a2051c0be81ef003e2174384849702a5024627f87770ad1007e00f89e7030d0166613857500b20d240fb40899846307c16b8c27183e11e46128c2b1846016c61485dd001602440608729011203240d581648113309c60f805b08f21ca42ba8c2105de23a40be814701122b043c989e1104a05942818214819330a42ee8c270aea007c18a830105a6069425d80bf0736072a060cc1f0022309c02d8575033e03842838181031612740608c2111d22d4409783ed03f6051c1b4874103de252419a832310d2057c115813c818316744874091984e307c23c801100b6177424b83470122038407187d081231ca41cc852b0c41022660f805b0aea129c1ef870881030fcc285816480db309c394808902c900fe6e8857708ba39ba005cc2b007e3dcc00590691f12308c82a8dd10aee3aa42e480db00da031c6108e5b02f61ab41268eb10196173c1558c2511323af43d08ec50e1e217c0528ee7109a3dec20487a90182002c0368abb184600fc0638c21184a020411e8c89059a11f45ec8be1018605ec0528ea91ba2396c1268eb10aee036c06588990f42309c7b985c90b9e1c3c7c4885f1d7a3b141558ee7109a10243d4823704721a5c262846f1fb61c3435690550a56151c11d8e6f0122401439085a31f8a17c447687d501ee1a047e7854e8183423c73785a311da16c407b88170c22094c0648abb184230947c48c270bba0e342de9005018103267e2900501a5030e3868a830cf2260c33088ef014607ac23b8913142222b2048cc21184a309c04888d105250206005806d007e031c610817b184630940528f891ee63aa46e88e5b049a3ac42bb80db019622643d0885f0b92173c3878ebd1d8a0aac356906920aa40140619005184e002c036803f018e30840bd8c23184a02942378fdb1f123dcc7548dd11cb60934758857701b6032c44c87a110be17242e7870f1d7a3b1438682ab150641a482a852b0a8a151c30d8615010222ac11d824b1dce3f144268531072a3dec3d48f910be209441bd81db1032083434083c10f9e1e7c324890d1f9e3f8c3dd844b20ba198483880a30a2213b415388fc8187423c73785a311da20dc7bd84090f5217c40618f7305563af43568ea911da20dc7bd817b1f12097c77385b101ee205c30880c081873f143ea80d31dce03da060c44d0f9e23f4324801704ee16d42c540a58e1a2aec5418be713f60a5c29d846b00661504414875d1116223419a885d0ce61cac060406d807e3dcc00590691f12308c6e885771d52172406d8fc700da1ab461280c71cb6093475880cb0b9e02948478e6f0b4601e449a870f10be0e5477380ab0a6202e42d886e51f9e030c00a86ab200a16fa061cfc71f9e3dec42f8c2920aa030c6149055200a118c83e88fd02820dda061cfdb0f5218441d58fe304a609e4324860704ee08fc82e825904d604642db85bb0b3216d205cc88311fe1e3a053c2a313d902967e38f731ba215dc75485c901b600fc0638e5b049a032c2e78ee712321c3c1ca8f8910be30a4295806d02f6177429f84db0602308c2a388ab0c3606242a28eb10016309438686ad20d2309c82a83ab08de0e3411d82b9012e3af40488ec5059214c442685eb1ef63e4480285f1014a279403e40a59fb61a043e7864901321444838905d109203dc48688ed07121f0413380fb01921de204cc4ab11fa06a44c1407d8c36309c03e806e812f30a40bd85dd09b60c04386861f07de076c0b7809f07aa0aec367407798520e342ee80770ae60592048c1690bba05ec20781b10aa6309c2b6818d03b607541b287d1069a0404053408f818e308203ec169185212942ee805900a61f4405c8099086e0e2c20d406f984e0d1c237856d10ce1e1c1fb83f5062e0a6a036c03f018e308201fcc2b1f123dcc611803f00fa3b9c6e885771d52036c0058c250e1a08f403683ed1cb60934065891910be17240f6870f1d622aec356808f1f8a0e5404b8ebd05563b1423e884d17ce3dec3d49005014a415401f823d1846309c03e8c2500da002c3868abb08de025c23e8be71dce37442bb8ea901b60fb472d824d019624642e48f7303da1c3c0478fc5072a0aac7588ebd1d8a21343d49069047240142f88fdb1f12217c29882370d2e1ab42b681b1090a0244250805913c20cac73786230b461aac476868101ee1f3c7e78fe3036e03cc0378de5001a07ca052d08f04e239bc3de80f6812f309444c408f984e3094237823d0bba0e3411b823919121a5c22783cd08ee0c3203ec00b184a1c347e38c29184601b4356803f047a3dcc8348f8920aa37442bb8ea90b92036c1d58ee707da07b472d824d1d62032c48c870f10be0e5411b8239200a39bc2d189350fc214c42f585f1057a16c43728fcf012e30a41d58fc71f12309c4f7807d011e16fa04bd08f05aa16fa047c02908d501f661482e3071a11bc2ee856d0aa606c40c481210f0200841c386230bce027c1ea406d984200fc0058c250e1a00ba01fcc2b184601f4356800b184a) (q (ReplayFast.packedGroup 6 0x11c6f2811d0196173c758800b000630940088c210d5a396c13380790e3a05ec38681b10aa6092c13f900500120bec83490551576173419a850908fa3af45f38bd9055616ac41b8ee7059a21fc7bd892910ea1e8c21184830c221ea482e82530f9e0f9c8388511074a1d3415380c280332d4c2a981228023002417d8a830cfa23a4323851306aa13fc01b83350586058c3ba87730d1a0b04030894f12720d644e8859116aa26b2001cc2b0016003c612800918523f1c7b98dd10aee3aa42e480db18461bdc0238de5023a032c2e78eb120aa0eac4bb87431842396c356826700f21c741ca8ee70fc23dec0f285eb0006003c612870d0579000e75e85b1055621d47e7895b04a6012c6108553036205ec61485dd20fa41fc49e80111626000c16488e1038e1c1c2c3801880973b9c0284003a0fa41fc58b8b1500c22c4c49e870d01321ce433b80030096161a028cfc71f9e1d0c72d8c2118520eac6f286f720d23dcc6e890050f9e1924288907120ba1eec2e28928809f222c2c4404b91f60f2408683a4808f003c7b9800b184637442bb8ea90b92036c615804f1d7a127c15585cf008e012c0078c23184a1c3402781691ee637442bb8ea90b92036c24f85cf05ae0aac75e8c2b0016133c82a8473071a0e8c1d3800d017608846148fc5133e141c2828f8700aa184c541867f0bc604e480283950eee13fc0ec8c2105921c2c0bd855306f6076c7588ee71032083c3d08ec5024e21342f580750be23f3c4ad87cf00a20294336844a808f423c5b289771576309410980090e1a17345a18c211cb639bc0e082550e361e445a7817b0d5a0d842d18eb1100e24d447690050e3a20dc7bd87a30846011c54186ff0dc2150436986c0808f3dcc61086ad1d520704758893505563af447688371ef630ac4bb836120d241546148fc7008e07947ed87a9075617c477386810b621f3c43a864910921692028c68b0341012e0078c23184a1c340058c2b00123dcc6e885771d52172406d804f093e173c16b82ab1d7a415423980511dce00fc48c8eb10e3a3b144268f7b0f46108c55d85cd0e86023c29585470a7e14dc72d817b0d5a018c0bd8c2505ae177442b830b09b6015430980ad0095018e6148fc505f602940f28335200a3f6c3d48e6f08f612cc166847d0be2168c40c84b517b216c434082e110ea1f3c061853c80a71c3432383350ec9014602780bb184605a46128f731ba215dc75485c901b6127c2e782ab1d7a30ac007800b20aa2d944bb8abb0b9a1d0c6108e5b02f61ab41268ee71d622464762871d109a3dec3d1842300a2308c2398169084e021c283844480a330a47e282fb014a0cd48028fdb0f52131473785f1103a168c2d888751f9e18447f180511f0e15fc4ee81b680a30d1c3f881f2809f013c1d486c51849013e615804f1576002c4bb8b651671013e615800f0016308c612870d11fe220c2e68743113218dc6108c2902f6154c0c4844109de076c1bd807708a6013c30d853f012d013e4048473185202ec09081c9080d003e615800b001e25dc2c740478bba05ec16b8abb17ce089c2d08325032200cc12f804709ba082c027404782f6081c1524019895623f44ee855d03a1003e60f800b1846309400c82fb05ae05a40288c2102f606740d88473001e0884023823d11060cd43258b65157604f402e86a50e5a233c283872f0c2e13e4187835b053e05940c880730a462bca023cc2302d2014c0078221183e02ec23982d700323094031819f0e261c441c182c3098a011c14a40639576308c00c80511842002c0ce805300c605a40078221183e02ec23981b102f60b5c23e84c5096a0a5414581db00da1d9a023c135008d01b60f180b080c7006444c8c2480a7307c6118c25001600644fd8be700a230840ce82d705f62a0c0298c2501ae033c446851680a7014c44583350dba05b4339892710ae2aec113811f01a204f40c881670562017432886db0a660daa029c9fb08d501460058742808f060c26a4027866a1ada00ccc1f184630a400c808702d2003c3fa401980161d0c61040118cfe19f433c894b0ac1002e61580191846309c0058575004e0044190846f00b2063c0d5802b0bfa08842a5883f09360d0c0ac808080230064611800b004e0044612817b014900ae0d681728023308c613800b0032009c2ba8c1f00b6004401580470a0e0c844e484bf0f3100ae611800b003200ac0134047835a05ca015c02b035e06b424c402b983e0044015817305ae309c60f847900b615d4253812d08e2278405b86968057141c0d68172804f30945418c210cfa23a446180f516a2018c015870d004e0b3a015cc25184223a433e8c2700622d4422f8575183e016c16b801108f203040fa805300a205740158089008d014e0c2810a80a31ca40368165085e19f4331401f9d5237441268eb11d8a3dcc61380f7121a16ac07880ee803330ac6118c27003e014c61485dd00161b0c6128019184a002c6148c270d86308c00f80530aea19f44748b5102ba014404480470856073422d4019984205ec00c859d01921c340c682c90b2a073419940c9835a06bc24c4019984e15d4029801500323084311832a813f23fc0b84047984e014c60f84790a0e1124023813b05ed02260c0818b03720da42fc888703f5014602985750655007e6158089184a1c3461485dd0016) (ReplayFast.packedGroup 6 0x1ab47378fdb068e27bc77384e909061cdc843819904920464265801520be197c0bd84c3007e206430585b71f8a0b8c03e4093984e3e1c3ac84cf09061cdc843819904920464265801520be3b9c334407d84be059201fc183007d0046612809318563094008807d009e30845f588830c2a186c65080a7155617540618c2b11062aac1e387d913f60ea45f580c1184e2b445b2826c8187220c60f88ff0f1d029e612807d184630ac05381f9087902be61185670362063c0da84a9015e10b439987d702c20c4417040a79106307c47f878e812317740bd80a704be0e242338257029501f60088c25012230ac5f382190c2a308c0fc807c815f02ec2fe82a08023013c0088c21012230a405481f9184d02a61c68c2300120b5c0d880bb08e60d1c4f5833d0fca160431383670632179c3f34011983e3094008806f9856027a008cc25012637440278e5b049a15dc2d68de5183e1bdc05484d104ce308461186ad100e3dcc75e8e6f0972309406180911f8e079461490691ef61e8c1ce85cf0e3a108c004900518563aa434982ab0312257c7738fcf000e012c057802903f20224235806f00220cd2061c0c3184e07e2061c04f183e30940618c2118460d1c19089ef08de063c004870d185606240fc809d0916022433a862a8187024461440b7836a10b430b40a5985630a454189fb014a24fc5df82af016d0306611805b08f215b461481b113de0b5c1b8832b051a1bac1e88205041208340c88273135610841da83d908a60bca05bcb4b0c3a1f244458a3510ba098c08440b198562fac01480cc812330ac5f38aab177e27ec1c2404f984a30ac61180b1184e00c4614804f0122220c05ac0c702f20fb200dcc25185603d4063801a8123309c61181490632016c0188c2908de15b41a382d7085a27ac264864b133e141c1b9831d060e0242027c0b11846309461380311852307c386838d08de0d1c474867d1856031c1f6804f03de08d4168873f10ba0f943a4864e81631d0c61540af808601043e7828906ae025a056cc2b11062ac4212801991d2006417740a598522efc27540998f9e0a2404bc737057d02265028432810330a404086df1506041a043cc2703be2c7c5918578810330a4541814280ff2aec08f4077827a1f2a039c70d124101b64bb84cc80c704ec101406192ee211202acc1f016a02340f0807e80a71f740b58506808f0cb402340518226261a026c97f1675012e2e28582808f3094474817709c1010e1d5895a80830eac2f5403f82ea139201bc489185100be196869b118e0fb2011cf731ef63e447548dd10aa9007660f86f71bca3744758811d1845006e55888e916b219f43c984791122218c2c481ef021e1ce41f2833510ba03f409f4015a0d20d5c359400f802a003a00cc7ad0c99003e00e864118f222ea005cdd11bca107c16d40098ad603fa001cc2b00060cec7b9800b184641546e885771d52172406d8c25001e4014155802f0d5a010c75e849f0b9e0064847801b1cb6093475887a11d8a1c74773884d1cde3dec2d187a3084616c443a8023184a003c017800902f60292011c7a90c22008c2f887cf09d2120c16e402d8082075a00cc043184a308c0058009000600bc2e6818f001e1c342b381b100960cd41668019169e2c845a4847d0c56180408d81e9052a02f409284f306c50066004800b184a308c001802f0b9a003c02583351ee637442bb8ea90b92036c021849f0b9e3b9c48c871d05563af401f8eb11d8a21347bd87a3084605ec38681b10032092c35690050dee0cec82a837501da011c0d8849702f62a0c38685dd096e211c01b802d06060cdc33f8561041601344f240479f8a011c541867d05da014a023ce5b00a21734541870d13f6254c19a878f05160b341868909020a23bc33f83b1176a011a028cfdb0f52008c2f88de504ce16c443a86110f9e102c49482c9090616dc277905d0e4215c2025c9550c59011e5ed851a80873094004809e806f211c1e784ac805f002c6128009001e30845a88122801f3f1c7548dd11846002c0018009184a30a4021800f005e396c1268eb10aee036c06580470f423dcc75e8ec505561bdc0118de50b5620dc0f28f7b04ce0eac2e485cf0e3a0e54802908f0d5a0cec82a8ee70b6224a401b404791fe220c3c7402f8b9a25dc0f78550801f309461180090006010c0bd8c290bba125c2b381b10aa6062434e815b096e00b445580ff07e21194007402d8362159c38689c50a52063c01781cf0059010e6108743001500de43a851880130024615401b950619f44748443003606fa004c009001625dc2c7401b92ee1fac5a8835c801300246128c1f0006308c01188988023017409e40099852000c00480af183d003e2868c290bba22ac17480fb07e21d8403b8043092900266128c2111d230a42ee8003092e307c0058c2312ee0bbc5a8817d028e002400881bb0a5e15240dc8547051e136c1a9800e8023307c0018c230046308c0018c1f184a30a46108b5105de05f4474814700120b5c00589770bba125c09780110a8a14ac26d830308e60c1c3e64011800630a45a8800b12ee177424b8c25184618bc062822f0a5a1882007c3030f99002661088e90bba159c24b80e30fba08f40c787f5003608741f98150800730ac005800312ee163a001cc2b1ee637442bb8ea90b92036c611800f0dee)))) (q (q (ReplayFast.packedGroup 6 0x2443568dd10aee3aa406d8e6f08ba032c75887a105563af47628de5083e1bdc16d88371ee617242e7871d1ef61e8c21187a90e1a11bc7ed9005211e0eac77383ed0b62396c40b8875000e1a042418357013201b4834832100561b0c042405198523f14541893f098a210402880671f1218ac3258467121a18447e787cf1fc60a2477383ed1cb606f40a684de81231c341f68c20811b00146158003156230945a5804d066a1eaa042c0590a95015661180051856000c5588c251696013402a8085033e1c34388807d08c211b410140859ee637442bb8ea90b92036c6118e6f08ba032c2e78eb10f421c740018c2b184a00145588055078e2efc7e38395014a3af476282ab200a2d2c0268ee707da21346108e5b1ef6079435685a3008216c443a8fcf00861f3c144807b009601b428b8f89077a0a2c2da843512e101f661088a112fa006203dcc2b15620f1c847835715ae088c04b8a07064a087c83440759ee63e442608f890b3e110c72d406b98562ac45a5804d18420bbc3d6851680ab3094001800518562ac45a5804d11160cd41928432804b2ac43d8400f898a0eca002c07b184e133c7c38dd10aee308c737845d0b5a0e747b98091184a027c77381ed0bc6003c0018049000a07c47e3839518521ab438887130a1e396c2d188f509a22464093804118560b0c1bf87c7060a067c03e8beb10f2208423483c7176e2ef410880930e1a379c0d8900505ae12cc02a861b0c2a009461181b105ae11ec259849709520b4c04682e4804b41a41dc822902ae2dcc08b84e300ea00943bf88fd08e6051202acc231856012461382c306fe07c4614818110f208445f5882100aa2022002c07b184e133c7c38dd10aee308c737845d0b5a0e747b98091184a027c77381ed0bc61c4c388870d033e1ab40078003009201f46158879200a134c48c885f12f22f9c16186b705fa20846148fc7005211a4093804100d6186c30a80051846196c03e4005a0d2029c61384cf1f0e37442bb845d0b5a0e747b981ed0bc6134c48c885f12f2000c61280490e2630ac43c87110d6e3f1c09382c305b20b5c75e870d1bce067c34687e90322021403a81ff09ea07f400285f6810b41a435b8c29008230ac17e802905ae00943bf8957010a18ca053ce5b0b461bbc03a802520fa41fc3bf847302560514466406b80f6309c2678f871ba215dc6118e6f08ba16b41ce8f730122309404f8ee703da178c269891910be25e4007800300921c4c61588790e22401403e86b718523f1c093804105860b640c083c70bc20bf40148be710421c340cf86ad00aa41a4035807b184e1d0c615406b9cb6168c3778075004a0024317851d12ae1df422b806b0229015661182d70aa61cc424b824308e6015204fc00f00063094615887911ca1622049cc2b0e2a02c2048c07b184e30843a18c2a80fb307c615800f0006309443c88e5061901ee612800f000601ec6158c23009227ec5f387da80f701ec6148c2b184a003c00180539846016c16b856d009227ac1a3887911ca02d461086e30ca21f2c5f381911576053c09e8af304c2014c101407b801e000c027cc2b183e0982007c04f1852309444c800e809f30ac612800f009e2f044c0404f809e309c06a404f801e30944c4807b009e3094610834700fa0624615800f17d22aac1c686ed0152186c060407d983e309461580b9001d01ee0278c2100f60e3405b80ae80f7307c612800f11fe30ac441878e806f30ac04f401197722d5c2b1400f8022309400780491845003e0078c2701a900b61d58f730f523dec7548fdb1f8e079434087cf0512025c0bd884904be093c4af400f805a186c6128c2b009e3084008800f15560d1c61189ef13d606c42b682d7001a01ec23d833d0bce00dc006847303660d9c18c88a4806f30a45418bbf127e13141d082af111627fc0b186730ba100b6615804f184200440078473068e1c940168aab184627bc4f580a90ada0b5c006805b18522d2c03d81f30dd62efc49f860106320d140c88401066e0ed401b8638805b1c8c1c981b506420ea427882211852184c5df893f0261003e7b98dd10aee013c72d824d0b5a0e743df85cf1d523ac43d0871d1d7a3b1415580111fb6401460f8de50dee16ac41b8f7b0f46108c3d4807d1dce21fc43a86110f9e0a240488c271f0e308c3ac84cf0906308435681b105563aa475e8e5b1cde19a482f83e706ae0fac84381990a5614dc12c8119099600542fe818f001e01940d58623005a0592048cf7305563af46e8804f1cb609347548eb11d8a379460f86f70b5620dc7bd80110aee1efc3d087a300fa3b9c43f88750c2216b41ce85cf0e3a108c3d490050f9e0a2430a861b1fb630846118e6f125206c43568483012227bc61185fd0642063c007853f07e620c2048d06906ae180c39b90870a56066412c81190996005482f817b115607e47c486690712024420a88bc80fb00446e8804f1cb609342bb87bf1d523ac43d082ab1d7a3b146f28c1f0dee16ac41b8f731ef61e8c2d6839d0b9e1c7421187a91fb630848028c231cde1ab42cf88750c221f3c144807d0126013c6108c23068e1bf2049cc2703f101f683483570c06024c1ab82ab1d7a37441268ea91d623b146f28c1f0dee16ac41b8f7b0aee1efc3d087a30c2216b41ce85cf0e3a108c3d490050f9e0a2483486031846) (q (ReplayFast.packedGroup 6 0x3b9c00c884d072a14c435687a90d02026442480f7001623b402d85a3008e396a008c003184a006c4c48003003a0d5c8348f73003e3e246e885771d52036c6118e6f08ba032c7588c25184e006c0188c210d5a396c2d1807910be001c77386991ef624d475e88ed01ee18442e485cf0e3a10243d490050f9e0a2430182ab10fe10742b683dd000a2efc0088fdb047a224c3ab8be117b21e3c0e6847b052620647e28fcf1fc61eec39b90870332096408c84cb002a417c30585b707fe16d46f382cd0be5002e7378c23183e1bdc005401b9852007c6118c27184a001411e80b5184206c400d856d0042016c32c4021984a02e460f401b800600741ab9069000e30a41d58fdb1ee6007c7c48dd10aee3aa406d8c231cde11740658c27184a3b9c48c885f1f8e3ac475e8ec50a621a042e485cf0e3a0e542f490050f9e0a2430182ab109a001411b82390ada08f405a8c211cb61ab40d8818913de168c2d886e510921cdc843819904b20464265801520be006c2a987810b6a13a42dc80210f3e0724337401f8006035200ec00700060014014801d0046007c6154023984e08f44208722803f00a40018c2500460074002823d183e1c340038c27064211bc5a58ab1177e2104026847d0bfe0fe405e843f15d6118200ec029184e30a400383931856001c614838d0052309c190846f000a00b40038c2907563f6c7738dd10aee3aa406d8005047a000c61280230032007426889191ee63f1c60f870d156200bc6f286f71cb604440f285c903da1c740148f8910be3dec21183af1f22309c84790051d7a0aac4a6801f1f9e13ec494402980061fec011c007000a008c61383210aca0d1c0148057046e1152014c0070052008c6138c1f0bb63084612846f0aca0d1c1908379000a308c02c841d006e308c2378239046e17f40c7875b04421b2c13d80bf00d100a60118007184e30a41c980071852008c60f8c23184e0014612805918460e342b2832108de08f411c8237080200a407f86530c2a09ec1f48082805b17f414283f8805317f41a3832108de0e3436c87e3089e09ec1db81968047000c06a401b9fb60a42006cc21001a131a00ccc21001a1eac27040078006001c0fc8c26800f001c6128003000a08f46118019003611e402d80291846008c00d805b000e00142b681b10cb100a66158aab17d62d2c04488930e6a013435c838f16761f1c20b8acf07022bda011cc25000e3084056800280373094003806f183d00666118c2b0006006c02d80231846006421e801a80472ac45a584928037001c6128005047a307c47f878e8033000c0fc4007800e309c00181f8800f001c002823704723094001823d0d2e308c02d82d718562ac45a580a5078e00641998be70f1e105c368814f15a22bda00ccc21016a1eac00c4007800e309c00181f8800f3dcc77382ab1d7a3aa46118dd10aee39bc22e8eb11d8a21347bd80db093e24643d18de5183e1bdc20f82db10fe205c43a8c250e1a17240f6871d084630ac8028003000a08f4003806b15622d2c1f680a5078e013472d8041177e24a47e38fd10096010c3e7828900f5001e7b98ee705563af47548c231ba215dc737845d1d623b144268f7b01b6127c48c87a31bca307c37b841f05b621fc40b8875184a1c342e481ed0e3a108c61590050006001411e8ab107da02941e38c211cb601045df89291f8e3f440258043000e30ac11e8ab1078e27bc2f08c2313ca06ac0bd83650919001e834846b0052003a002c007184a00140248c22800b001400d880f184d006e6118c2b000a001c1788c2510f22394011847900b60b5c00d87cb17ce2aec09e889309ee0b643ee8bb70e8e2d745b181810322157c44e807300c5008e0038005184a30ac1788879183e2aec1e38bb708d614ec51e8a4509ee2d743e586c9048d006e43c88e5184204dc5a883690fba17e400d8217140e0d7a00dcc21026e21743e58834800f001400180070ff6309a007c3570131001e0018c2b1562309400380511846011402d8003000a3094003800f0d123f6c61588831ee637442bb8ea90b92036c737845d0196173c7589005211e0eac00d86ad1dce011c48c8e5b0e3a168c33d8f7b0f46108c2f48023001e0e4c0224023a0d201b41ab89891f123f1c374868101322124011802d1bcd01462848c2880373094610800d003501166128007183e00b6615888311fe1e3a007cc2b184a001c4418c23000a000c5588b4b009a109439a837f078e118459d857d008a11b4007847900b60b5c1c0800d0ca206442af8acf0b960eb2007c7af183d003661087ad05dd001e61180051856000c5588b4b009a0154237808d000e016c16b80bb001a192c036805118563094002800318460234003807d1ee637442bb8ea901b639bc22e80cb1d621e8402a865b00da3e2442f835720d2003405d805b08de17242e7871d1d7a3b1415590051562423c171842d1dce213420480471cb6168c01684c5001e240c3f8858480a330a45418bbf127e1314157806712061fc423084c90afa11b41b9404798462d2c558868f008d001e046805508de3f6c7b98dd10aee3aa42e480db184639bc22e80cb0b9e3ac43d0871d1d7a3b141559005000a30ac0018ab1184a2d2c8478c1f1bca107c37b870d05b620dc7bd87a308461ea404886ad00ea01446118c25000a000c02a808d183e) (ReplayFast.packedGroup 6 0x2ce475e8c271f120aac20886651f8a0914387885f200a006403a801b0d5e00342f8809508de001c03b8c23004e000c3e280330566010c47e8467002e0072003cfdb001601cc3e78013003a001c04d88fc800f018c6138077000e025400140078d2e05840018c23004e05ec2088fc51f12217c00d87c3167240142be82c50022017400a80070e32068a00acf89184e1f0c611802700ee002c11083190f9e100404e801d017e41fc00a88888033000c6118027058a307c06c82d7038a11e43a383bb03ea03e4137401791ae00a200acadd047a11f2008cc2702c21a5c18c836e801f24942be885d030225dc7c48c27200a2c9c4bf834b1846009c754806f00da39bc03b80031132013c02580071d7a127c6108e5b038211f47ed82ab012a199435683270c022bac110846f02c209143f8906902f60c64134870f016602ec2088159080237947b98fc50032259442f819511da02ac773887f002e00bc008800f0f9e3f8c14480150f761ff441187208077000c5a98b510075010603b804b0c39008e0418c21004e000c1628065047a010403f80230b8e1f142f082a88083000c04a80830006009c6128c2100ca015411e848f00a621740d5887100821f141548153055a1784040816d0c8901062fe809500d2309c0208575064211bc365869700310196041808500461f1423540239842154c00182c502f606c40ed820d11560f84165802b00ca25d4004822113a60c7c01140858f8613dc575847c810730840138003058a30a405084ac8103000c5a986a300760fca016cc21036200b203fc391000501f60138c2280f73af437a407780f6309c03b8c2116a225dc0a9407b800601fc03b8c2100fa01ec614845900ce199a03fc38d185101f6001803598520e5c01a407b80ee000c6108c250cae060447485f500aa01dc61087c309cd01e60018b5303a501de0018c2901420b142568027184501d6773884c80e7009c01d8c2102f610447e2859d02c2114421c802b10e2119c40c906911fa235c0d3801c80e30a9c12d4025804a30aa022c045184101be7378c23004e1d8a036ce6f1846009c754822c80d730ac446859a809f013c6154033806630aa034c58f185501860308c2a80cf031c61540638b1e30aa02fc2fb1855016e5008c2a80b32eec615405797c230aa02ac88d1855014e4458c2a80a330ac4468a010115013e0278743184e00c4611404f9576013c446888b09cd013e02788e90619013e55d804f09ed00ce55d800317ce27ec019875d05bd013e0018b65184e18ec611404d8006217417a403b984200ec0e9402d80063084162802c80970cd4615404987460c3a021c2a70136010a023c17b0821011616281b10876248a021c4ed04b6178411e851a80830164110401783ca258400b8836804f009c0014037871a1aea00cc09d02b21e3200ac7370c0e005400c8258806b30a417f8534804f00d4612401b8faa1e6c4b0400b8016006a010c8a90041006e3578fdb006d00467b980108033046400c8027003500de01780ed1fb63f146148681073e08c4390402f9f8a07943578fc518521a041cf8241067d00b62a9817b0d2a1a72014c7cf12b619c41df40278d4e0d5c82a401f8faa1abc00788d71fc60efc13c801e802f207c00b82b88047104c1fe40218d0217c43e7801c803f1eec14487370c0e005412c811900321e5c00d40118a3e16ca006c00d0d42004200ec64907b6005400c84b0803742242434019a10e121a00ad08f047d00462f283ae801f0e541d7400d8bca17aa003c027185500164ab8c1e800730940018005047a001c6138015001e308c615880f17ce23944bb868301ea01fc28b8361001a111c09e400f985600540018c2511ca001c6138be7001e30a4040875f05f61c44161854c801f001c613880f0022023c0038c2712ee30940018c23000a08f400388e5002a309c4078be700220864006800f0f96154c61181b1184e2d9455d83290b4214dc29f85790422064430482c10ea20802007cc230362309c0c782e700ba25dc132800f183d0046008834f000a0d442284011984a000c3e58007184e005461289590006239455d8b650612079c0cf8977010e2d12007c4971846159c613815b0aa62d94328801100ba003c4534015800630940248c228023308c105829c801f064c0814007800e003c615800307963092007c003184a01246114007800e000c002823d184a003c610813716a20fb42fc897d02a5003e6118005184a000c003800f00b608f4472800d009201dc6158517157606042fa826109ee017c101400f984a307c002800311ca08f4186400d85ae204431a400b9fb60eac340400798523094615800300a6013a001cc2b1ee637442bb8ea90b92036c6118e6f08ba032c2e78eb1003e3e24613801d20d2309480280070006001411e8aab0022423c5a5804d001600344c4847d0d5a3af43d082ab1d8a1c7442f8ee70c3a21342048a010dfe3dec3d48461077a2ba43c7882d039a396c2d188ed0b6203dc308800f090613a42da8747030625c2005cc250022001c00f8c2700060014614800b184608f411c828704fa0a141418019070e1fc42ce80708017001c61483ab1f8e3094008908f1ee637442bb8ea90b92036c6118e6f08ba032c2e78eb1003e3e246138003003a0d5c83490051fb6001411e8ebd0f420aac762871d10be))) (q (ReplayFast.packedGroup 4 0x9c0098c29064e00340058003068e30940098c290062154c0b48327002a001a005c00b10e21f140598010802b25d411084a105f1004e013800e802308f429c8450801f011c00140058006009c61080050059002e001817b058a21c4005823d1159003655d8c2a800f30843118044800b026c00640019846009c754806f00da01dc001800501ce03940008abd052e25f47ed8899009e017c75e849f184207040268c271f120aac007802b0cca05ec0038245046e190c834873b0de23dcc134870f200a3f14008802705be12f401f40119032119c00f8ee700f5003e00183270449001e611803b02a5001661180270556001c067817f1d5201bc036807700061f0c44c804f00b6014402a8ebd093e30840e080410bc2016423e846b0cca0b140bd8f7320aa008c42d860100ae3f6c12285cf20d23f1438e800b001a028c0078c23004e000c7b98ea90382199402a82ab00ee2d2401d807911fa03a407c80050e2e01d480285af0036008424088fb0385003e0308c271f120c9c31d885f00d61864802874d095e02f44b087f1004205842ce845108321d3c354400d82f60b1440686d48017026c03840079846009c754806f00da01dc001800f02a62d4c5a58b5120aa008c61081c100f200ec83482c502f6032c01e80391ee6173c3e1889900c6) (q (ReplayFast.packedGroup 2 0x24b41708005041a174c00182090c462004059841302aa2764001400b80fa30a4005800f00ce3082005c00300ee02540058c2908b20cbc30b81691845002e611800301be037403b800b0fa1001e61380071845002e01a8002800f002c0018007184230940188c2900ce00da005c0011849001e61280010006) (ReplayFast.packedGroup 1 0x2001c5b2802480033094000800b184a013c0018095184605a430b80090596308437c817b036201fc2a984a10092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040020000000440020000000000400200880100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040020000000440020000000000400200880100004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040020000000440020000000000400200880100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 91, 101, 114, 157, 170, 174, 205, 218, 231, 235, 250] 0x4000880040020000000440020000000000400200880100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)
