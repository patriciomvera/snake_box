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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xade3d680f485673fbc2078ff0856341f483f8b15162e03e209bcc1f05ae04da157c3910b650a5e1c885b48263307c62d813085231124653844485133f047eb4287a06e042c81c427da1a609f2142c5cb0b650a0e1d2844484ff127c2d841118222437213ec11121b5094e1298c2884f72a642408c2684eb16e464585ae81a330844748c21102a0344409426f88de309a134c5c90b6509662e78257847616d2129c3d5192a0f5a128cc230ada0842127d07d0a2a41fa126c23b0b75044686b811121b108d65a889770469092e5a8897716790926446888b01e90906474870d0e6d08d655d8b428407080c611422d847608b2119cc27139633ec4e4423195062a24614822f871a1132116c5cb0b6d08a64bb8b3c844b309c10f8c9906e5087e1bb8c26843704443084217984223a410b42199262268210bcc210cfa2d444094213881a102407b421183fa308a0fbc9cd19ee27420fac9dd13ae03e20f7ca5703dd07ce1d783b101e507be52d80f883d704ec09e80f683d317cc05c829483cf17cc2d741e593f227f407a41e3875a0eac07941e1939e309a0efd0f9221105860b08f3483af058479941d182c23cc20e6c1611e5d072e0b08f2c8243048472441c98242391a0e3c1211c8907060908e42837f0484720412b825638ea0dec12b1c7106ee0958e36836f04ac71a41b5825638ca0a0c1411c3906ce0a08e1a8353050470c41a78282385a0d2c1411c29068e0058e0c834305546db419f82aa36d20cec1551b65066e0aa8db0833304fc6ca4147828e36120cbc1471b05052e0a58d7682b7052c6ba41299ace056c0948d58832b056c6aa419398321eda0c8cc1d0d4106064ac8af282ff307c05d847f025905b61d380f282d70c841b741678262307a0b2cf491e96058e4ad8323184d058679480011e55057e0fc8c2282af307c0968027026505465b28c2300b6309a0a2cd8d1b1e028e37080a31851050670881031c2504ae7178e31024b064461141239c3e31d471041219c7a042471f411f8e2a309208ecdfd1bf631b46e840c19bca04746f3400b801637dc6f28de7022a002c0a981551bee03046d38db71b92002c0aa813f1bee03046fc8ddd1bbe37446e28db502be369208acdbb18d636f2060cde71bca367462f8d9e8017058406081551b72054c6d581511b36051c6c58121023e048c092812b022a002c88391051a35002e0058d28822b045469b412b82823502092c12b1a9d048e0928d5e823f047c6b74121828a35f2060c15502a604fc0a3814b1b9a373c6dd8dbd1b6e369c6d48d9d1b3e365c6c28d77024204a40918d571ab2354c6a380c11a8904866b38d611ac604840ab416182aa054c09f8de11bc637440ae8dc91b6e36a40afcd951b1a315c6c7415d9ba236ec6338dbc82b7056c6a180fb1a89056e0918d4682af1d5460f41559b5a041c6d74153827e05446cc413f82a6055409f8129024635a46b58d631aae35646a98d47017e35120aac14b1af1054e0a38d8682a305440a581451af505460a38d88829735c40018d72828f35fc07f8d80828b047c09f8d6c823f049408f8d5c824b04ac0928d4c825705040958d3e828305040a29105220634620a2c00b1a4d050608a8d34827f047c0948d5a823f049408f8d4a824b04ac0928d3c825704ac09f91032202345a09fc00b1a4904ae08a8d328253047c0918d48823f049408f8d3a824b0494094910121fe3452094c00b1a45049608a8d308247047c69c8123024a43f487d8d10824b002c68f4123822a34b208fc11f024643fc87e8d128247002c690411f9a5e045660d8d2a8017305c68e4009801233040054113801232fc0054111801232f4005410d801232ec005410b801232c400540078012324c0054005800a311c0034109800a31140034107800a310c0034003800a31040034001800230fc0014103800230f400140ff800230ec00140fb800230e400140f9983a306461940f79836305c61840f59832307461740f3982e306c61640f19812002a077cc07001503b6600800a81d72dfc00540e992d2001a073c92b0005039648c800a81af245c00540d18fb2001a067c7d7000d03363cc800281971bfc00340c98df6001a063c6c900050316362800281871b0400140c18cc6000a05fc661000502b6003865f000902ae003865d000902a6003865b0009029e00386570009029600386550009027600186510001024e001864f00010246001864d0001023e001864b0001022e00186490001022600486410015021e004863d0015021600486390015020e314800880ff1634004407d8922002203dc48f001101e619d800480ef0ce40024075866e0012039c331000901c6197800480df0bdc000406d85de0002035c2eb000101a60d0800480cf066c002406583320012031c0d10009017e0668004809b032c002404b81920012024c0c70009011e0628004808b030c002404381820012020c0bf000900fe0448000807b021400040378106000201ac07f000900ce03e8004805f01ec002402d80f20012015c075000900a60398004804f01bc002402580da0012011c02d000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd040df81b51c4637fc0d243419c9a393a197cde903fb36fc6e940bd9aa602f20efcd51017906860ef81a103fa43ba0d0c1a121ed077e0ef832f03fa43b2197c1a121e90aee15d90af0682429215dc2bb21710c5e18b90ad0682428a18bc2bb216d075e0eb90ab068242820ebc2bb216907460e88345206907461439042839b07341a29032839b0a1c82041c7838e0d1481741c7850e40f20e0c1c1038e05947aa41c7800a3d8a0e0c3551ee106ee0dd81c102ca3d4a0e0c0051ec106ee1aa8f6e836f06dc0dd81651ea106ee0028f5e836f0d547b641a7834e06dc0b28f4e836f00147ae41a786aa3daa0b0c161034e0b8478c41a7800e3c9a0cdc1d703360b8478b419b800e3c920cbc1d1032e0b8478a4197800e3c8a0cac1cd032a0b847894195800e3c820adc15b038e036c71381ba82b739347294145828a07040db81a71c4905167268e50817b066c05e8145032e056c0ca835684f709ec2428c1e861f03fc05a830e833f3fbc7f8832f033d0c4607f86cf0d95044e0898c0281ab2d44114408d81fe035405a808c82eb0a940ba831706210f9607f80b901190bce07f830e85e32c0458182f305e1025e07f809707260232173c71105cd0f8e30e8b3c87c3050448743df8e72334439f41ab8212144c0c2820702ee06aa1eec5b7195a16ca098c13102690f6e46a8c2481a7041c06943d187a230a21ecc00112590f5e4e48c2687ab044c31743d391ae30921e5c8d318490f260838706878f049460e87cc85f3000417c410b82162a9a0fbc1f7184d0f164e68c2682d3040c0b443bd87aa30a21ddc3d918510ee60858494876b03fc046403181f600c21d9c10903550436086859083f707ec61141dd83ba3082040c0030101074e0e98c2083b3076461041db83b630821d5c1030f450dc61b88c268743204c610439f8226300a1bcc379184d0dbe1b78c2680130024606439d91b23092097c12f183d04b60968c1e86cf1d9c60f41a981fe1b2a0cec8d51849052e4688c24822b002431b40db8352036c702811d1bf637f470387771bce37ac6ea814b1b76047c6de40db86ce06746f38de5022a06746f2836701b6052c6eb8dbf033602f40a2819702b60d5c0ca8d511896354a08acdd11baa04540a540db9b76036c6de4395984a234a172cc2511d20b920eac1d518410e3e07180e101e50dee47286df0e750dde6118183040e080a1bacc1f05ae015409641338266307a1b9ca6f14ee30da1b6cc2706de0dcc189803301ed0dae5a08cfd16710d5e1ab8d64833b06746f7433f867e43321b4c33f21950d9e0ce8df0828b05146c840bd817a36821b2cb5d16810d8e05d82d705290d7e8538b69215107e607f839b03f10d7608386dd14f61c1a1adced111723b4a1accfef14ba3fc2170cf0f02823c32100cedf1dc23b447698ec519223af20d1cf9d13be3e7a0cfca71186d06662228c65089d017602e869b183d05761008c2282ab114c233844e82a715b40d8854a828330940a082e1184505064858c1e827f05f4174412b80720752091c375184d048607d86688237102c2038c3481833e741c58f9e8017048c1ac81210256051c7168141033e0664005813f02a605547068dfb1c1e36ec0ae80c11b7a37f438d8d8e818336546d480c11b7a36ec6fe8dfb1b3a367c08d8743183d03066db8da51b6a372c6ee80c11be506660cc8dc5034604746ec419f834604740cf8ddd1bea002c70743599c9a395a091ce6b1cd20d6472c81231cb50d660a38e29037a07240d9ce4d1ca9051e0d98359033a37d40a3819f1bbd0d66705819d1bde37946f38e091bfa31bc6fd419d828e376c6ec815d029704a46e04147825206646e34129833a0d641ad814702960d5c094435b828a364a1acc0bd1b450d5e1ac8357183e358434d8d6286b3309c6118d6300c235821abcd6100ba358a003cf1b000e3c72002cf57000a3d621aacf6506aa3d941a58f6686ab309c4bd8f66868b0d1460f902b090a40a21a2d02904f640aa1a0d09d16a6427a19fd0c90b9a431a0fed0e9022643aa0d0d0f1001243ca0cfc1991b96068405e81531b4d06660cf81fd028a06620fecda5017b367405e8d9e83f302640464065984607e403281fc867b041c07b433b968233fc59d4339a0fa146c83f43378e121c2c07a433598520cd46818a26866b287c614433380ce0cc605980f6865f3fbc7f882b314f230a20b6c3a302d90cb6020804504bd0cae031804d04bd01ce1fc807307fd0ca65598ab501e90c9e40a8c208193307c3b280c9064b1dc407c4323846e08e4079431d91da0b24610431798b2098a188c2a502ea0992187c23901190c2e4c1898501e9017602e8c228613144428980f6860f12dc25a80f2860b27b44fb80f88193307c3b280c90ec10bee5108c2885ef172424f85ba80cf0a5414d806705eb0a9c07b42f38f0e1e2461b42f1960e2c0c5808b0501f21e043c18c3685df41f4584907e85db29d453d80f885d72d2c4be8b3a85d3097c629826284d30e44134424d8be60932173c6d30e6d0b96612888b11a50b8e867860121a10b7647488d285b725f45638b3a83ff31e40ff423596ca08d216acabf157a03d2169c373184d0b3e7438e9c859b3b441558ed2826b04d460f40c38186033407a422d893e08b2165c5d304c50b0e2908c348583308c1018c7b04210aee858810d2165)) (q (ReplayFast.packedGroup 6 0x2a0c5448c29071a113a192c47f01760fe213fc76f064901a612e806904c1025e05c809680c3172413f405d80c2017461345038b96140a274c5cf07a1118e53f8a87186d051e0ef8e6f1846308472d820f028e39dc745435f8a36118a0e3c4e90a36071a0ebc35f03ad0a1e28d82868853077c214416589ce05920dbc4e7036d06ee27381ba887f139c21f415b83be056a2a6c1df028d069605e81df0349036e0ef80da832b02f427381df032a3f7a002c1df09ce02f400243ef83be02f41f7435783be02f41ab41a7817a139c0ef81a6800f02f40ef84e7000e3ee21f3c0bd03be0f9a0dfc1df017a06fa0dac1df017a06d208ec1df017a04721a0c1df017a0d04763442f801610ba23dc1df09ce02f423d434586be0d1215dc35f057510961af8424862f0d7c18b446989d211a2232c4e908c9073628d81cc83a3146c80b81d08a9713a4827454989d24142181c7110e2603d20c6c941060630a20b4c18d02d1151e079816d063e0fe22a2c0f706120c0426e453f859a3b7a29ec9ff140203d220dcc1f01b204ca209c413083630d212bc5f304ad14ee6fe87771bf504a66148fc7056604a229cc8f1074114de05e81df037e39ba29ac09b054e0992299cf891f5a14c67c8852f9ee63dea117c459045d14b67d48f73080d14ae1af907709fe11d421283170a430444211827d0a31147e5b28b3912ea25e407a451792ee2cfa216cb4b1685002e0ef842d0a3e39b428e85170015147e0ad800a8a3b083c72c44e9a08a2b0482341df9c3e05f471040bd817a19fc0ef44e789ce13a4614451ba0362a2480c4519a1ce068228bc14701b507560bd81d48a2b3e247c84511864211bc201450f999e1ce2064cc1f01f21a2c06444ef969613ba089cb4f0225143617f850881d3268c07489a08a130c6c17c4507868e066623781988a0b0e0407b45038be216ea27fd0872112093c8349070828b3a0410e8e8282533f3c7f18ff8823b04a408e814489fb3dec7c844fb9d02219c741420f9d02083c741441f9fde107c7f844f9983e02ec09644ef96a22d4c2778c2089ef06cc0e444f59d523ac2279c17b04b913c62e585ba85db3fbc1768ff089df05ec27044ed96a22cea275c349068603ca1e2cc27078a33d40f044e99e6e0c0c79c44e79e6e250479c44e5927e2b6226fc1eb027113667e984d79fce3ff226ac0590061134e23c819889a32d444d18cf11349133e36a81a8824319bc09044cd8cf21dc439e4367983e1dbc377836682a7154c0a944cb8cfa2d644d044c98bfa063c1b140dd81ba037c0794299853231e414d434f848e09141a744c796922d0a204cc29060210241dd44bf8ce6048214ec2a503060a7225ec2f1094619dc1ef44b9893a126c07944af81e60c8c256448982de062c0b443a7874e037424444ad82de06b40b444ab854e02cc14c44a58db61dbc39d44a3960a2c1c07c429f82820f4a14ec29d18c20a7a0ffcc2303fe0842018c03901be06bc01844a1848e091407944958282052a249c2070416084a248c18902d1123e25984b101e512360e98c7f03a9122e103820b01ed122605c809505e50d4638b81a8869f0d3c1a880f2890b3ff47ff82b31fc63f147e74483a0b241b20e3d04b203e071a240cff5201111ee0ca8fe488ef3f2c7f2442b9f963f7a205cfa31f71101e7bb8f8c83973ddc7c94165839605921f9ced71dd50fc676b8ef087df0d0476043ed9d5a3b021f5cead1d8d06fe0df8e9c834b069473c43e99cbe39e21f3c1a51ce50d5672f8e7285c3069c2058ff6834f06542038fe0832b06541f98fcc832b001c1f88fba800f00141aa8fa4800b00141708f8e800b00140ca81a7000e3cfa002c0051ef106561f3819507de3c0a1f3c3e707da3bb21f3c35707d63b621abc34107d23b0a1a0c34107ce3aba1a0c1bf06ae3a7a0dfc1bf06823a220dfc1a5037e39d20d2c1b5034a398219fcb7d0fa10cbe5be86aa83fb2ffc4884129825210aa0a2c1291bd605141978e02836b04a40da81fd1bd90aee15d833e884b0aec2124345868a109223ad07b211911c683c908c88db41ec845446ba0f2422a234d05320cd1196829906488c740540e844619fda400a22fcfeb200511767f6900088ab3fac80044519f823f62225cf991f5d11267cd8fae88833e6c7d8443f83823e0a0b0cef702c110f677c816088773b3c77144399d9a3b8a218cecf1dc910be7528eb88017002c74a442d80163a4a215cdeb036904a621581291b8510ae6df8dd6834343840d041c9a1be06820ded0e121c906ce86f90e481b7036c73e415b81b639ea005c0db001639fa0a3c15b1cc5036e21581b3039206f406d81471c5510ae0ad8e668853056c73241a1a1c60682088d0d502210cfe862833e884b430c19f4369a1820da2211d0bf06d10aee84d82ba868b426415d4317a12a0c5a0ebd09103ad074681381d0839b40940e64287a0460a1c1a29030850f0a1c81f440b9fba101e7e483f39f6e0fc67d083559f160b860028f7483833d1c0e041bb9e8a06ea0dbcf41036d059679e81a6800b001c17080051e7605947a64005800a3d6a170c3551ed10586785816083373c240cd41979e0a065a0e5cf010329001e1f781cb000e3bfc1708f10800f001c78f43ef9dd20fb676a83eb9d7e0fa675583e79d360d5e74283419ce206fe0d28e5c836b38040a241a5865e) (ReplayFast.packedGroup 6 0x3e247be8f910a59002654a800885db3fbc7f8841f0aba0bb22eac93f05f50ae676882b91da517465f881808767041c07c4187830e0eca28ccfef082a3fc227bcb0d162630da273c691097d02f624080bd09070acc7e24423a0d241c424142e3884609f2170c2c90795077e1718518838f0b8c2e884f6817b174431586430baa071c27380bd03be0b84804452b85c614aa29bc6430c5614da205c5d1081511462e884508513174414441a58c5606920cac5d10c56190c2ea819487df18ac32183ee86af18ac3218356834f1744321862b0baa069a1f3c62b07cd06fe3158643037d0476315811c859f190c16743418c8618ac1a0442f8c8610ba005c64300163a9475d447b8ba2190c31585d508f50446171811084fb0b8c13e464d8ba23ef2325c6431d4519263218ea08c8f17447df4521950619fc39b444f984e2a4c34883d6888f111c634844e86cf05ec2e584da819311cc1414007983e1c3454983670191001632185d10c5600142058491000d109617184250a4100ae016802b077119165a68b3a82431a0c09043f187e2065a302cb5316750b060c2850a805f2d2c5588b3a804f009c01782c088fb11f408a458982f61812248cf870b123e22100cecb04010af639d8cc50e7d0ae615e82b901ed05c60b884908c873a5c11e8e988a7f3af4764853e8c830e942f985ae8b6b0e9c2ca45af8b6a16ba31fc14f025d18f67fc860e8c4717cc311463b8282067231cc56b20e909a62f9826884cb05d4132463787e60592132c2f501ee027c13244018802318420145739d520b3475885728c6b172c131463382f614d616285348c6311e406c844c8c5f17cc1b1462d984e15b41a3836e836b06d4315cdbb023e36f2300ceb31d8a180214bc5f3052d16e62868f9480c3172424f8061191a16e2314c97d12fe03d212cc5f30722173c2d98cb704b1189e079862581720fe2311c49f0c3a0e9427845b5996a16d2310c87510ee03d20dac1b5023a14ec6f3461f95f233e457d461b864217f41924617984a21e41ca4611832e3b6c777460f850e41721fdc3f9194a0fea306c129050d01361e8804d0775065e2ea819682cb17540b2419b8baa066a21ec5d5087905862ea8160800b175400240078baa001a2e2c5c507a9182e0c7850a808f100c02383f88c132a0c33e87368a333f3c7f4846106be11ac1a281110a3209f42118317210e41d42b5859b0c0f3ff424283591fb513d676f820106b613d2302c5dd04b9180e740886b1d0518061668eda89ef175483483eb1db63bbc0cb8f7b1f223e9c7de8fcf1fc63fe414381c120ea11d41f683f302ca101c205842b0902417c8389089062e0aec08884f704fa0da40eb8483a106421417790550905173683e907f162e17322ffcf9d1f3e0304282454f977e153a2fdc2a504c517e6131825f0592028c39b45f785520a8c61a45f581861cda188c6eb062117a66138379189e048a182cf9d060a3e7a2f3cc270aea178e02d836e8a4f133c2938b408bbf02ec23983f88baf1e043c382b08bab3bf41648efa81b7036c7378e768ba33ed41d48fb28b9b41f42ad907e899f133c2e3cb65184d170638984be804b00940ee45bf984e016c23c836e835308341048c3481a71b4c0d4404981ee0bd404f80418092017c02080d282af307c2398156852311e427582908b7b3fe47fd83591fb610aa2dbc15102bd16b6050825c8a931b6c3b7873c8877098c62c8264886310ec2188ed11da63b246488ebc81971ce4065873688d3004400a816d063211bc1fc44659f3a27d47cf41d183a211a20dbc1d108c9065e0cb81b682b7056c74740db81b63a42234c54908d107062a49062837706ec27381c11f0915f60dd8f808a1b06ec7bf41cda0260732267c57d18450b2616488f518410ede04984ce872f0d0c1cb850c80db01b403583b708050d4643b86d506a112260d684888ab714942ad43e988520fa22d2cb5101d1168649f8b4b1341167602c836e84b7096c0bd8c208b3740440e64595894e12a407944cb894e03ca09ac93f099504ce60f8133189a04d21afc35f08c9164e1c283891869017602e8c228083010402282608a973fe4143c54b201a0a1a2c8c01f002e0bd4057829880bf013403182608093012402f82608b1f220443f80f4829337f46fd81490a76307a2c1c0490b050c76612831d0b1b067467683ca87133e741c48f9e870b3e7c7ce83850b17068c61345899f3a328c7cf438993be0e2461344818902071a2c3cc1f08fe016c09a458593163e7a2c1c05f04bd160655f8b388aff25dc5a98b428af330940a58cd7073906065b28180899f0794267434b869625ec6134577984219f447a83a08097097402582628ae73b1476d4539984219f429c4571a10e0c5a17ac2a505e915be2f8823b07b90bde1c885f305ed0b0e6138123192e0b4a115d07d20fe0ce41614227844e08ac61a455b8a4603dc58a855a8ad715248304117822e043c12e45698146097a2b3c12d18c604ba1fec3ff192e0ff22b2cc2505b9094605d83fe806b309c61180530ada0b4c01a825080fb0a8c03e456391ca1b7c39b455f90f22f0c5d8455d8006106407b455b800603e21ecc95707b1154e162825c80ff2d445a2407d80fa01fc61a455185ae057a2a7caab17ce2ec2021c167008604b209dc13b02ae01cc07b413b983e04ec05881328a37))) (q (q (ReplayFast.packedGroup 6 0x23a438683da83db091c0f681f103d11226092815e8543060c150423f847e1222269cc1f00b60b5c3854205830a081204dc34709a5010604d80408e2f01d417a471582b202022f5c23b0be616ca23ec5eb08f90a562f8818f05291c3e471862107951c2615287088e17307c23f86568d831b0483e4469983e016c2f9817f017611a41c7470982f20ba2383c87911c60e7209dcc1f01b2307c16b80bb08e604ea1cec3cb19b20e72382cedb03351c0e4bf86aa8e030e2434546ff95822ce237ec11d0a8e379a36bc50d0dad13662b58f9509b11bee5a58977168519e633c87710e71158e38985628d271c34349412b835e04aa0e3c64b1fce3ff40e346f9973e2ce237bcb9f06d506567d58450817b065405e46f5893217bc2d946f3927e0d9a32ec3430cb91bc66138f870346102a376c5ff020e0c12307c4830c1d07be36d81ee875f0d0c1d741d5858a07520d0c0030571044608881a08b7717cc0f185ba8dd70e9437545df82c625642ef46eb88e60912373cff903991b9624181cc838f166c0e346e38afa3e5226ccfab09b11aa635483048d07173c1c8824c880f0b8412e42519efa3dcc20342458be609420e4c5f3048a1a0a0d9c1b3039118ae16b80bb08e618aa1d6c5f307591b8636982fa8ac72a0c33985628dbb04741aa46d79f2a1ace7d5864a8d37417c8389089062e0aec08881a10cce075c12790828c9b3dcc20346478722046c1ff45159d523ac41f5869a8a133fa47fe4375871e0dd2273c5150d15101e0e5868b0c9a068c7c48406879341c4359427da10609f2057c4990b9615ba033c01f015e019a069c71101a50a0e2378282875f0ebc28441ef81f207bc1e4443d92f21c2c27341bb887a06ea0b0c161037510fe21e843e837b058421f4111822206f20d9c1110365114632384508dab191c7ea464b8c8e3f4a0adc15b0c95036e06d864a83373bd40cd46499d1a192232dc23b0cb51b463478c2482df08dc0b745d58baa30a232cc659183d1a4e3498c2480ff2d9403f46238476188a1dbc08b076d151e2a38c2482e312a40b842d18c260b42293cb530a4d0e5e24d8396832705f40c9419180ba0642241c48302510fbe01d813d0416013c040416587de059235bc2d50d6d1b3e3148b3c8d9b000c340408d812a0232365c38f025913de27b907e8d932a0c2b186730c411af61c782918d7a0a422d8c23b076216c217cc30d05f10c3e04c830e8d8f1a0484346c5835e06b407946c39f2a3eaa340c68120f91b06586907e87630ec40f9859502e11afe2fb82608c033b6c1f8435b86b6180235ec0b503f115a635d82c918e215a439b454f8492153a2d8c5cb0b2a16c2197c32f1225113e6138959089d1aee0ba85cf00911ae637783c889e7172c27946b78c520f6407a46b58b2a0d9a1f9c2cf07d50fbe1f782cd07e51ace84186b1862e09f226cc64709b2166a0a3c1470c911abe1ce8cd9079519367d4864c8a8f1c3447f869289c705041ce431f8bde0e9460f85df063e11cc05d862f048a091c1c783750a8d0d6e1ad8eda829f37f40a78dfa86d33ffc2cd427d8576075c0888369037a09f40d044dd89c631cc26e445b983e02ec32b805d08b5178647d83d28b8717842e482fa88b7309c1fc813b02c604240fa81e085a315642e1845b05a20f52018c4a90b2a13ac01846ad91ca0c0c1e546ab85aa0daa137c977069609ba2d7c3a50b5d1aa608485fe82ff05fc60f435b86b63af2350c6a102c90cf683e907f05621494291833c829b41f483f822b0a4614940a680f68acf159c60f46578cae307a0e3c1d1038d1a9e582894f15f905c60d681708d4b0b5c096456781760b5c2b3465f850e070423ad0750a5611d482e905505de197a351c1c120e91a8633683f28c7b077c7e7848520fa41fc7f1859b0a4a2c5c2b582ed0c7a14aa1fdc16307f51a7e6118e6f041e0d5a343ce5b1842308c737820f0d0d1a767c8868a8bb305ec2ac85d909b51a6e1668eda8d33133c558836a882b3fbc7f88415083a30d234bc38f01911a56779819a84df09bc141469390da23941e9468f8b1e23fc2bc463582f618d2346c3291681189e74586488c4b05b4313416f82de05a2157c5cf055d0eb61d686248d173e9c326417f85ae05fa344c23b0be60a12343c355059d090e11f824301e506661d2819888333fbc7f88419083a1054113442d92ee10b2342c2370d0706241b146818b7a41fa33bc8830af1098612f8c7104c119d61678eb28ce30a6403982f48cdf058c579466d859e0fb2335c38d04260cc2232cf9d1f3e11944f88c368cd3075c333c36904f9196e2f9865a8cc30fb431b43819f3a0e047cf452d8a5a19322eacbbf0ba9100e2b590bd0cc10cc620183ff06260cc2332cbbf1761065e77781968cc7374460f8de50a760fba330d0750cbf421c18b8424850b2b0455d82848cbb0c6417c465b8b2a13c232cc0e1016e04b22dec5230a4a03da216caa916ca10b2241cfd11fc616f42418ff880ff2aec03f4171848a05c232bc0bb0acd1956205842a8ca72f3c5e48c3686a31bcc1a8465192fe09222afcabb17ce157a205c40708150f6649883d8889f0c2c227406187320182327c29d066501fe4bb807e83cf0e940f340d39102034a321cbdf186d18ae039806681a71bd4069455d950624fc4d04419883e03dc7f784191fe1153e4fd854e8a5b) (ReplayFast.packedGroup 6 0x309c23c85e68967005c00f8048826b19f4474813508fb1c2c31444498af611f2200c0b3008a0a6a037c31900de10021a0c3411fdd08fe259823e8883110422484911f29154606986b683c711fc05d831903c50d560da835489bf184c30c8c3486ef308c0c7855080ab308c02a837705ae02ec26f477d9cee189a3afc61d03cd171e18985c684a3007c010801b0b921d7a10dc61904a1022604485f704351a7657b8d0d15e9169633e85a48c073b2476f450596a21412031cc271f0e068c34e4045808a018c1ff402f8c5200ba1d9c60307650c1e18386828ec30e343b0477b984e308c39b834700f203da3bcc6df0e810b3e7378c231842396c167477784fe187a204c34708111a9e23186788c7f2d345a0461f91ca18fa2f3cc270636179a17ec2fd1841181655586a6895b062425644a38946187a294cac10a52181235cc6db0d7104562bd81148d87309c7c485ff089517ee6138f890bfe1b0a004cbed12122d8c00445b7899e16da1a0c3411fe10b3e10782ce82f305e42fd407980f201a2335c46f0cd5090633e82408edf19fc24642199506086231fc6d90579146e60f804f0c7d0e8e17f83a2881311bc28d43a198520e3420442fd8cfa0e8217cc2fd05f11ae63b78a5b0d7105ce4bf86730b4105a60b981688eeb133c5b282c285bb309416e4773831218ba37ec6fd0d0d1a9683a846d0d490d5e343835689f70e44109840487b32af41ec415d98460574628820285d308ec17443b389f60ecc0a24771812e03ca1bbcc23035e0b5c02a83768b67172424c85b28edb2aec5b28b388ed72aec5b28b388ed31a2c7e783f88ecf0a1c1598ff88ccb27ec55886648ebf126426ec0f706121372379c5d709ed0e7e5418bcb16ae23bc1cf418d831a1bca3aac5fd0c490cc62f983308e8717743aa473b8e1a1b6c541876f0e3719f4474874083df02ac05280a903dd056e0ad8e8101b6153472d8e59190a3a0a012c025184101460288c268a071c6c6114407819a101a186c23b0a0506fe0df830c8183030461347198e323092227c2390ebd022e045844e8e0f1d0c61445158a2a308a089ca870225182e2ba860a8d631c1c61241f183e2309234dc69b0d610f664fc83d88abf27ec2af41d583aa30922c6c34b0e7513562c68c2489630d2426a439d873a3092046c23901190ebe25883ae81a727f4069435193fa0d423b2c01b002e05123b1cc2510f223941ce44c796ba131a0abcc1f05ae055a3b0c21308011d7e05c81f886f30de4014836e82af307c05d8156807f00dc01f8260891b1234610470f984a1c3a3accc2505ca092438c475796c60f8203ac4cf168101060208c2880d3309c10f8c5106f101062e7823b185202841e883bd00d201d4020432f8c3a054e24f815284bb026411c825c81a330845a8867d01a106461f0832f032114e66108b510a711ce6435832689bb0c0426e4337933207d44cb80ca83570a940d540e981ea18a419b867301d209fc39c46778cee309229cc7ab0a71185660f847900b6010a1eac61507a91d5604f825e804b122c07b802504210876105821c8b8325fc2e0444f984e2d9422746938d263092131c23b0bee098a3a5cc2511ca18841ce44e388f2138a38dc1ff02ba014c38d41d5833a33a40a541d398420b140bd81d518fe074a397c72f16791d1e244874598fe07ea3a1c09f081a0ef239fc4590c611916558864487c72d941f1473b82c626dc1b745e9813e09821fccfe908c20d7c235834502220b8c18b908720ea15ac2cd82b31ff9078e00a801103c617cc1fc434194c629ac61b430d8682065a028c5e905a6014402b80f7061a03ca150c2a505410df61be85f6880f05f420345ad858a16b2156c5ff055a164a2f1cc2708fe178a39bcc23036215b428a42bf857e098a358d06920be41c421190890d611cbe6868b3a8cbf192c7f38ffd08aa166c0e88fcf1fc63fe432f44f59d6214fc76584f48163007400b80b104260ffa10ac2151845111608f84448e571b7c5418a2a8e53307c079838f00ae010a0c3c0f705ea061a393cc27064211bc2f380b709d50d6e1908046829f05240a780f6868306d42148e770c4e3acc1a0835b059d1c962e681de8d4b421c212c31708491366843850d09b241d227bc4f720f902d660f80b50d49025604a85528e172a0c17346f19ee61bc2086c38702190ed604c83b4828b3a047418c23028a1c2a12dc8e50bba027c16488e904b50d8e0c183628cc308f443c826087e3309c4bb8b6507e1174e60f805b0261087610e832683ab075461045158416014c0ff411391de2ee408943f1984e256454983d686af3aa475e82cd0cc10b3e0da84291cee189c1aa82cf0a2a3aa41ab82cd07e10e2e1c5831506e116ce2f885b28437174c10d47238e1201022a9c17b0aa5141633e83268137187404d438b8716141235bc1e50d6d1c86169807106dd1c7e18a850a89130504244465d80b203ca1d1c3a30cb90a5605c82948e3b08ec14c45e584761794154829a879315ac7fc9075050e421c82e83c88e37060c07b438185ea0e0c2fb425185b211f2060c68b04a20e0406082b90c6d04d65418134827311bc02d80bb05ae0e3c09c404185ea010407b460b8bfa182a140c2710502098a305c3210c151c66474871882b30bd40ac85f68e330c0c1e5470b842a03da271c38f0899091e271812c83e3)) (q (ReplayFast.packedGroup 6 0x10a2076ceb71d660802075cebd059a180a041c00b1d6e10c203ecc2500f323fc3494057883208841118414805b188c01689770ed500d6164848c805b00d40168c1f01f21bdc26781510886308c0c48c23183e11cc32c8c2709d6178c18c8729071e0d5c0b340359746050461282f3029500a601480f6805b30941cd80f9173e2e8c500802d0a7a1d8c01a4037835a0624101403581f60bcc314843d184e00dc31482f305c20ddc0178b3b16a6308c2e581d3001a00ec2ca86b509de01dc01a4037897e2a0c33982e10476052c3a4873d014613ca01ac23b0e4500b60818c2505e60e6c72d854d01b603e45cc8b9f174627ec7ed83a907763aa41708eb5006a17cc11d80570296050447f88fb12123af401b8c23028e06c414e84f50ae63b9c1ce908f0ed62cec37c819b184e3e245a980eb01da133c237819f080217fc03e85a70b3200b42f9823b028211bc2008b53184613ac1f283ad089e07b414a84ef031a028c0b1842f0d3a2a0c58b855b06e60cd2016c07900a60b0c016817b091901f672d854d01b63ad40a384f5001610c40dd8eb118463af411d82cd200a0a0c2758f73074e113c14a8dd11f8a06d434381c6806f08ec4fd85f3006a040c0478c2501f22e8c50083a9006e28040478448806f309c237803709d602e41d68c230ce20d8428a4037984e0bcc141861d0296050401b405786960eec11d89fb006a2e8c6128a0101f20bcc17083a904de166430e86190c26052c0a088ff1846015c237807d011e112203ec6f7099e01e402982c3070e0e0c0bd826280af023c2248c26806f11bc3558c230476133c28a8078806b2e8c61282f31402308c1dd823b01f20b84081808f07362e7c4fd83a9092a1124613846f00ae23fc01a86f7099e086c03e84eb006e13ca03ec4cf184e015c24a85f305c2040c03c851500a60de401182c3085e0c64079802d075605ec01e8037091a0ff42f2829b080e020c03e4079853a309c2f983330662171c03c4035853a17cc613846f08020d1c0d8803506660cc4189877a88932d9431186aa877727fc047874a87372e8c61282f30ac903e66108ba3184a0bcc2b240cb9842032c06885a501f10c3e1cd830e812b307c23c809483bf30a424583010f02077c21a83ba888705442678c2303f631fc2db442f984605040928746884f05c427541c78a1a110414484551f2a3eac0e34421972a15e21eac1070d010b7e11d8708822b0b7c2438114816b18a42764095983e016c05a400d80260034121809486ff0d2c4bb873f184d0dde1d2861d0a0d0d5e613836f06da0c6403281af01e50bde1b68138826f160c1968132809f013c09b416b804205aa179c11f0e1a0bcc6138c2302ff307c02d817e85e725dc311876a82770e9409d422f847613c204bc46f045e025c27541e795822aec0f34227984615d40c7822705ae016c3a242d9823e0f6a12ccfdb0251032e33e80ca8263187417b4029805200cc098425585b21122113cc2300b615d41bb41df884e10840d4415f8bb60b1c22b83d4821b143c39e4057823e052a020c74502bd000e61288e504760b2400182a50c69000e0208dd1036a309447288e91d7a1dfc2b9842901b63adc29f819b001610c40dd9005085e015c12c8fc518520b24001823b06fd000e6e881b5000617cc11d85cb07b9017e2208f730a19000e1798ac1211e3f6c613847f0be602ec11d90bd0b2e168c1fe861b00e6017c83480f70d86000c1448ee7032e09542be83571fe214642fd86d5083a29ec15881df20aa18d426184c505460dac30c861309be133c113810c85e708ec3204259984e3f6c2f980bb047642f416483910b9e05d4259825907fa186c36190691dce0acc0ba81970afa17ec22882551f8e0f0c2c44255a11e065c2be83570bf6197a0b5c01b062613ea02bc041184a40142178f890be637440da842901b6002c3bf8eb7086214fc75e88e50ae6066c0dd823b11d20b2425a8ee7032e15f42208f950a66114425b86130c3208ec1bf908f074a3e2461385f30176165c253805702d60d2c2218c2315060b5c14e87730b220a6427585ff055607e417986b91f8a09542a985290edd05ae61183a5184e11fc2f980bb04760b5c14e87730b220a6402d81390bca138c151807b02d60db202bc4a718520e94613847f00ad12de2e583dc896b08ec3204057847618d40bd84a904ba0e3c27580f3089a015c22985f7184608342b081af03fd0d5e2968356885f08ec1bf83a50be608ec1428b6506d50dfe30e875f096a12dc2a0869685d315ac352416b8ac2137a038c5cb0bd501562678b6502a207fc1b78c2305a601c424540418b42036411d8cad011a01541bf8c25195a23941668ebd1d5210bc21c877f11d2396c2a680db1d6e14fc7738695037615cc0cb857d08820104046823b0b9605ec08b816b0c6101067c38f9503463eac22885cb12ee068c472823b02f616b47e285351f0e401430e908f01b2239416480410e621ccc17482ab0d72154a02ac473017617cc03985cb184601542f587730995168611d86408aa7192c85e8f730b423dec82a8f91015e1a2c834872486ff0e9461288e50b9608ec613808d02d618c4087855282d70d242e585950bd5010661484590732010209ec37f06f90466613846f02d501066148041014204f401d81188f0316fc03882d28eff051c4748c248bcf) (q (ReplayFast.packedGroup 6 0x6422041f383461aca0e5cf730c9a072c18741e988920a1a06ec0dd0ee1017602e84cf0081054e0f981c6821b14543b0400b801610e421f844b051211541af8dd10cf20d54158867508d63b14212870509b1042e83e907f02160ac207cc05d021a047c38680f8821f0fcc25a410d812e23940ce40f9983e11cc07c410b962a2c5c3bb40ef81de307a07ecc27183e11e416b8427005103ee055877681f3307c16b84f881df0b5c28740e79d7a12da067c95916ca2bf40678180812f025c2988879047a187432040bf868e18740a940b581de190a04bc53110f221b4465887710ea08f40a0805d012e063c2648c1f0e920e9431480b518521b7c54184870e3602fc6108621008224c426786f51672039c2e140978a6221dc43a8879047a0174314809716ca12cc59c86911582307c1348c290ac611cc2b340978a623b9c29980f91cde39dc1d4886d06ae1a540cd887510ee18a43978b511842083c72d86dd1d7a19d476284b5052a05c44658097074a17cc11e814100ba309c7c486e308de03ec200890911f61d243ad810b1506121c1bd80bf0cfe12c4310800101ba189407983e5062607a408780fd0306113407b83530921042e436823d10f221d443b8629074a17cc613846f08023e243978b5118422d2c0b89055169e41a47ed908f217a30a47e382b304d214641bb828906223dcc22a8ac11fce3dec1b58ffd1f22133c0db8541008208440c181af0d8a110405c868b07fe043412c840f13320734085856b09ee1a9207dcc1f0ee611a204bc53110f202bc04b40b5873216ca04bc531119621dc43a8879047a050402e809706162d9459c82d5157a1a4405a84ad0d9102d656082691851025e29888cb10ee21d40a0805d184e025c35b808f0d9202fc2438749183e11e406c8542812f14c443c823d1852154c2988ee70a6603e47378e77075221b41ab86951f1221d443b86290e5e2d4472d86dd1d7a02d410786751d8a13ec3718fc70622066c02f828910f230a45a5817120aa2d3c84790bd1196050402e80f10ab623ec3a48f731ef63e442a080fb01f239dc1d4886d06ae1a547c486e3184e3f1c188819b00be0a2443c8c2902e2083c834908f217a3af443a823d0c420fe400080dd012d156e0b88c27183e156c27580e1084d156e6138c1f08f2133c0b885bf00520c641c7455386d62b0413445438286059a07dc0fb017e04322a0d06914fe265c80284f71f3e1da2086cc290b920e6411e88e5021a1d0422c80a307a20bfc07980dd07c9025660f838f012a03ca05ac0b5074a1a2205acc210a6221dc43a80b48a7b1ab455e836a89672d9435543f9a0aa12cc7e38c290a7623946e8861f02ca141c2968fcf200a0fe2213c095084d14de08f83ca86532d2c1948b3a8053307c26784430e420b4c0c180288a6b1b8c18843c79ef610a219fc33f078d12de33a84b68a67379c3ae8de48a6314c447286ae89670d4435b44619f123df4296830d1f220c3c7f384610c0e12ca298c05d11ca07aa294c18f0aea010220bc347082d111622283ca83d7307c05d81eb0795146625383a28a1f307c23981c9071e13e2286c1b10ed910a61418428890f2a0c2434507a0fa41fc36082b116261a9a27dcee7096913c605d85f30e3913a65b28580848f05ac24541eb983e047c239824680cf005c033404f8036006460f81eb01b2013a272cac10a862ce2114cb530451137e0168bb08053010c01444cb9d7a0b3435040618c3a01821f5c3eb184913162e58722897f175c158878909ed0c462988310896f3b1425ac2cd0c2112ce1af859b05d112b660f84730cad101605084e88427084c1c684048923082c0298080890f23943bc4293859218d2146c28d052604b223ac7850db21cd2228ca830ba911267ed848286b717bc1ad44418bfe162a186c19506e20c3221ec70d11c21782217c2a70bd110a6359831106e312447c84123824632741b843b5a0ea1a6a1c9c0b907260ed204ecc2914021b8200ac093013a223438c4013984e005400984eb0bcd10664de89b11351105e1a584ec882308f40a0814a836b06d43248e6f06a90a3e245871501ed01060208c2285170a2c147820287db187431f43eb85e6185a1f4c67b0e710f9e11a862287b30fcc16686108777307c6f2853b07cd0ea6313851d01110e6e0e08474870311bc00d83130ec1086e336851d043508d65a88abb167625fc16d8c23046a309c1c0817f184a1c343ac438195762d4459d897f05b63094124811f05b90df6267856d16810dde10582070cd50dce5ac84e48353122c208841703510abe2f782ae86c30d841c382f486c30df41c04357846e14fa165cc350bee0b2a19acc2505e6220c0a543339d7a0b347628704811302243248e6f0db9066e1118237086214fc0cd41a581f20692188cfad0c950c3e7d686d4861b3eb4228429b9f561b5214ac57d08810a0e2be8f96832f1434220415b9dba065a005c15b0015036e06d8eb4846f036c75b422381b6002a110c53707d5086e29b83ec83db14dc75941b5836a0fa208ec1b50851022608e83e8804b00946114085810a02220b4c23702d1071e24c830c837727f4188419f81c20c3a0b1c2370959023e4be83d88117023c045416190ee21d431440ed96a21cba041ce6f02b6051c0418ee702c21a540b186fd01d9066e34a816082c73adc29f40f9823a) (ReplayFast.packedGroup 6 0x2d944bb8b430476079a03fcc2716ca2d4428b823b03cd01866108c2716a225dc1f1800b009e157c60f80d900ae30846138b5112ee0f8c5b285170476079a02bc0570191013e03f8c290136013c06e8c20809f238c5a886b100c2013a04dc07f18520e6460f80d906fe1cfc04d842701da308203fc10b184e2d944bb8c29073211640058c1f00fe308407c83c513be0fbc6108c290b9208ec1628405014205ec0a1826680ff2d9403f806101a9053e0d2862682870c0417a413391c6013a014cb65183e0b5c23c805b0051018e7b9806282531c441db411586860d2404a410d80b214a2085c00b01f20fc2084c6190bda0452082c6f30f0612fa080d0691fb6120c215828720ba41c427f8317057606cc33381d72106108c83e907f04f61202041cf73184e3e1c0d186d680c73dec0314057869e1902005c00b05e6002c43c88e50729002e00583a5093e01c2027c39d02c21cba005c00b00ae013a03ccc1f039211a202bcb510e5e25f44bf874b0e1e047c0bf404f809e002c0418c2901ba3082027c08318520acc7ed8fc71dce396c2a68dd1036a040403c83570d2a066c610820f1cde0d5407382950512115475e800b03c2020c61483910be607ac07d86a9200a39bc29d88e51ba230841078e5b217a423c28c8105009e1b1407f86af01f221d42e0862909660ca47c490550dc60d7c7b98f7b0211013e6149005072217cc0f582b31f8e423c7ed8057085a3e2437183111fce3ff42cd81d1009e126430585130219013e834846b084a421c83a810b009e3dcc7bd410b8c1a070202bd005072217cc0f582b31fb641541af80570b363ff47f38f73078d03ee38680a901f5041638686cd0215015e82a82e90aea145402b4101810630a461083910016307c23f824509260b5c02d8469031206b410140bb9fb602ea041cc210016020c25881e10165020e0828ebd1dce40140808e5b0a9a3084107800b03c242f48478dd10ac62394386853b0dbe2a0c0da84a5057a1334737808306ae0ac41aa869502e2039c14a81d5073a1d2c3a88877000225f46f284b3065205947c490550dc611bc7ed846120d20c843aa8349026504268028fdb1f221a2c0398fe7090a166c2b5852b08da41742128287210e120c83a840b20d205940848de4820b01e408040b3874a16d403840458166011414c41019842002c0b88468817712140398fe681633f6c22f84551fce0acc7e283c680e70a6c1b8830e80af17242ba83210bde126426e83090581013e21686a909cd002e613800b12ee2d44397400b83c2002c1c882b3184e068c7b98e5b0a9a30841078ee71f0e42f48478fdb085a415402780791d7a39bc0a38083046e14fc22586950b72065422a8057184e078409540579ba20d540738f7b1f221a2c1878fe71ffa06dc039870d184e2d944bb8c21041e396c2f98a8306f6015c082866280e704a40e6856b0a5641748028286809f309c216905512ee13a45b281e100160e4415981a31ee6396c2a682231dce17cc7c390bd211e3f6c60f8de702020c7c05d8473011237448348073046e10c40de844b200a050c61380f916ca25dc2f98391183e02ec23988e50dbe013c05886891685050e7e3828908aa0d7c7e38e5b0a9a022411b80bb184e068c7b98c21041e3b9c2f98f871fb639bc0a786dd1ef619d47c882010d161a540948fcf03e60a1c7f18fe706d20e6a09dcc1f017611cc1ba41058e9a0bb202bcc27085a41540f090bd211e3f6c802859b04b215ac31b852b0de2183a027cc1f08e602ec16b81570a36047c15e400b984e10b482a8b6518522a0c36f88e503c20e947e2897703463dcc72d854d1842083c2f98f87217a423c7ed804f00f21c3475e8e6f028e401411b853f04b202bc038823b050a05ec095906909ca19042bf8521094a186430981d900ae002a027cc2712ee13a4216905516ca07841d28fc503463dcc72d854d04463b9c2f98f87217a423c60f8de7017611cc0448073046e10c40de844b05120c7c834810503c217cc61383a5183e2d944bb8c2109d20c7c8348fc51f0e068c7738f731cb615341118de7011208dc21881bd08960a2405d847300e610b482a8c29041e42f48478e6f0dba19d410086950b721acc0df8c1f0dd611cc2f98c27074a177c05d82d716ca25dc09d80d9009e106c22d8143003a05dc18541bf9ba2053c7bd8f910d1640140fb41058a7e1a542dc86b3020237440828f7b1f221a2c80281f6820b02ec2f9814e8203307c23980bb05ae30842f9813b083604140808177091a08a20a7ce5b1cde0b5c610820f1dce08ec0df82a1029d0c7e0c7831f10da14f2095cb65074a30842f9807104760e9c142817b058a16542bf812a861725dc274842d16ca22d41ae88ad11561ba428f869d158216f411485cb09c10bb661385df0ea60f5a13dcb170a4a0bb20fbcfdb1fce117c1af8fc50c7a30a20f9cf87184e1b8c0f941eb816610341fe41e183ee21e4472839d183e016c0f5410d88de15d4190810c81bb12c428c817109420372099c3210aea0dbc1d6865c821317f419083a5064902c660f8c2703c202c40398997133203dc084833703ea047c23a813283ef309c4bb8c270ed907860fb81e104f60fea174d06905d106a6198841303510c1624081d1038211ac1da42599da60aac76840ad8042007c22040ab815602b41824019802e))))) (q (q (q (ReplayFast.packedGroup 6 0x30480280a482133094012870d110623fc0a54105957607ba065c025184a1c3461080cb0c4601ac16e40cb9852177414b8c29184230946138105184a3084474867d004a1c3461384090cf2085c065897f12fa035a082cabb08de0e340f740a5a0aa41a461482b31fb6135c7e38fcf1fc61b9c31c8455036e055c30685cd0d02075405280190902076432a4005800a1902033c21d0a0500160128005184a308c613808f200a2aec2e580090e1a0d645418f730a7641a47c490551ba20474754815f01b6070c0bd820f017e423c0a28e6f1cb6051c1aa8eb109ea0fcc032843f00be16e40f68ebd059a19b43008ee701823dec10184cb00e604147b980c1184605c461380bf211e05ec802802520d23e2482a82d7021205547e28fcf074a09342f9829d0a1200d403384410b3607ca082cde503c23f44284859b020a222c44682490c5219cc09085490bf20ac4152815708f60a9c220410586b214242cd8ee7059a309c6118025017e423c1078abb17ce3dcc29d90691f1241547548dd109be026c5dd8bb508ca04140f341c38e1a2a0c6108217038619f4474897f01ad07ce20581f282ab05ec1cc829103ee067c35e80e30b2a13ac17f84db088e05542ab83cd0d7d07b644188ff0af1070e61088e90e1a19e406541458e1a2d4427682db12fe092416e40619d521a2c32680ad028a132a002c02518520e647e38f730a7641a47c48c27184641546e8811d1d52057c06d82b308de146455d9005184a1c3416686230d06423c2548e6f0d7a05a46f282051d6213d421f81ef1842396c167820f00c21a7c7bd80651dce0a0c214805f0182080c22e8fcf06be14242cd863903fa3af400284770a96055c0ea81ed038612020fec88311fe052a0aec26d04ee09cc123815c83df23a45a8841709da0b6c3288444806b2a0c611907d044612ec2a484a50cfe00d2082ca8302f6172c08282230dde07bc10684a483ef0b1c2ac84570b89056e4be82188093007c00e80170bba07ac024817d0aed03067c4815b09fa03020e1c019034d00966138c2302fe00942e58c1f074a038407185950bd5066e2208593056a0afa0c9c8e909a901ae61088e9042e2a0c33e8b51019a0b9c0354183842a07ea06bc5f505b901ae314872e80cb3aa41f981f6804b308c60f82d7184e016c2e5823b004a05ec0b8847f00ca2aec06b8193035e0dac26784430306042408a80950b7e0b4c39084a700d603dc1b385d907060e1c0e182628327308c61380250b9608ec06b8abb183e016c0bd82d708fe01940b8811500aa0daa0a6cc1f040e05fa06bc171065e187424f834d0b7500960128c210cfa309417988e91576034410b8b51064e0b940ce80150326035c31487b9168a07f43ab4025984e308c012817e825f415420a819b029a055a012cc1f184e11fc110817b1846016c2e5802505ae08ec0324025984e088461180bf183e038455d8025035a1b141b584eb099e0c642df4025983e038c07085950b963094441811f044205ec61180250d6a138403b848b03b60e52032c32d0b0604ba012cb53184e088461180bf183e309408f847f11060b7455d817b00b608e416b852716760194012824586961c820cdd0550566046c0ab819b0d0108e608f831c809b30a4026809f05fe094c121832a84571dd4337806884433084612888305e60b720afc0db0251041e83490550a6a135c2cd863908e2172c110810b020e0444111815e845308ec13c831d0c69088e2e682b100960b2433c41db859223a40ed419b8456114c0cd4221a0aa14d47bd84d71f22166c09e863920ba11c42a5810b1fc604447e780fd0d160c5c00c86c683431bb42058637034207620f6c3d503d90836155829284131acc18880ad00320ae430841e19ba2307c6f281e0840f0e9407180e10cb508166e883ba829337f46fd81490f0a1aa20eccea9067a1d940ec42038a5e0c320fbc2cd0e0907ce23b815683db41f42e684c103d70a9c3a141e788f6055a0f0c53b0009076633682cd0c6d075e1cc81c683ab11c434d41cd89d611bc22641c18066048a0dfc49d0aea12e4275859c8367309c60f8013012906a61058207041a08240d441438816050a0abc639210e0c5c22e854b06be41740ab907104f90696205847683370e0c1dc416982d206d209ed055027905de245820501ed050e22e8fcf06be142423b846b0b360f2209ec13d09fe0c5c07e8143022105a628e877c829f14240bb413382663f8c1af813b02d10226044851d029d05de1af816988d6166c2014161831e07ea0afc57101f9050e15d84710286093c8344157838211b20a1c56b08d904f62b5907682773fa47ff41339fce117a095c223087104a61118430821742f41a240fda17a0b8a043cb6501f90216043808481db21dc0944011802204ea01bc037184503762948c2281b30fa461040d588a230a2064c13d06c102ce0108380802b005461240a184720e4a04dc43d184901860308220811b15540af407f893a05a2030c1b503d9015e2828c20809f013c02b808d0c3a0184005855f00fe308425880b2811b013c005855f0be608ec2d7408b96ca145a03fcb51026501860058351184e022c5b286aa80af134c005804f00ae1874613897701da157c0954057983e013c005855f01b2015c60f8061009e002c2af807f01362d4c0e98039076202342d8409b984e) (ReplayFast.packedGroup 6 0x3ac34a8e6f00be16e40b48eb11d8a184410180cb054e07ac2fc8fc50cfa082472d83550095032e7c48f73059a00ac0028023004a3b9c611861d195a3094386806b00ba3af47548dd1023a057c0de8e6f02d23ac476286111ef63e4406d80eb0d2a017c2dc8203041e05ec802908f06b208ec54185cb20d241542f585f30d1201a472d803506aa132c03081cb028a11747e8814e80d3309c237817b184a1c3430c86130476172c611867d16a223a420b82410bf20df40ce80a3019205042798069039e0714189850280bb023c612870d047608a4142831d0da20dac31a85c104da09cc02e406b984a308403582dc813311ac372840280cf08ec0a385f30196019c12f809901e6016414581ff0ac2191a011cdd1023a3aa40af8f730056001477381bd004a3094386861d211e30a41cc823b1f8e3e246138c2301b60acc13486891cde05a475884f50d2a017c2dc82890046083c0668ebd1d8a08240808e5b06aa40140254101984e3f1c7c48f73005600147738dd1023a3aa406d8c23004a30a430e8e6f02d213d434a85b91d623af4762820904763094386826907321a24011817b03d6083c0af81bd00be0a242548519056611bc8478b5111d2105c802837d033a012c0a08205053a016c17b40cd847630a4612870d07321a24011817b03d6146423785cb1846032c03386350639032e362831d04b9019e2f9815c80973aa433680c11f9e012a011c46f184a187411d8c290b96308c61082170cfa2d44276819311d20b7420b897f12fa0df4024819d019a03d406b814101fe2a24118829d0b2a0e84080802300cd012e8348f89184e415422e835f0a12166c31c813d08e24174085854b022211dc07e83170196421a015cc23004a00141f38c21184a0b347b98dd1023a3aa40af80db1cb606d427a843f1d62083c0bd853b20d23e2461390550b9616ac30e859f0b52184c30c908f1dce39bc34a835500be16e41ec8f7b04063e440a3802b1fb602c4237804b1d7a01142658061028a072c05d8fd10dca06dc7f1863908e240140f4905d03aa41c427f831705760444334908306721a0420a8019090202f42158de5025e3f12025c8ff066900ae6138f731ba20474754815f01b60014012802b07ce396c0da84f5087e3b9c34a805f1f1216e46118c21041e3ac4612861d1cde0d541ec82031ef6423c30c861302e2169c2d585cb0e1a05ec55d8a830a7641a482a8359011e07b48028ebd09960dac29681cb099e019431a82a905561ae4111804b184e18d406482a90b9605e42798ea9036a3ac41aa83d90a5a05ec0a3811d02be036c27a843f0d2a017c7c485b904060b3482a81eb04ba0ab41e784eb08160d9c7e885570a120b2c2cd846702ae0144084404b80960ab47e281428213379423d40658e1a0b24170819d049219cc2e0874907bd00ae002802b02f630a42ee85ab028e3f1c7b98c250212308c015820f1d52374400283e71cb606d47588e6f06aa0fcc27d8f7b1f123e447738c2902f616ac0f580250c26186409080611f9e132c2cf811d01b613d403285b904120b340af843f00be0a24847853b20d2401475e8f89184e41546e882b308de1174284835f0b3618e40a284770a96055c0ea83390d02120409780191bca069a0a3c2a3057d051675e840b03c20d8c2204121910623fc2bc4109800a1872080cc29071a177438383a101ed032e83e907f0a46149458b81a0814b0f9c610406f984e0d1c237856d0c5a0b0c1fb83f501920a62015c3e71841001611d86410b96032c037802b1f8a41540028ea91846374408e8c250c4639bc0b48eb101b613d401280a502120ccc7b9815f087e017c7c485b91d7a3b141668ee70c22080c0588f7b041e1c3455d81211cb60d5433680c1017606dc265908f02f63f6c834804b02f2110420586e50c7211c4802810080df00ac7e29055000a3aa46118dd1023a30943118e6f02d23ac406d84f5184e009406580a502120ccc7b9815f087e017c7c485b91d7a3b141668ee70c22080c0588f7b041e1c3455d81211cb60d5433680c1017606dc265846f1506423c7ed9069059219e425282b108d60e942f980450d52102c3728639200a0402015cc27000a032c052846f02f6308c2ee802b00de188c55d8c230196309c0128005184a0294084817b03d60acc2ee90551d52374408e8e6f02d23ac406d84f506663dcc0af843f00be3e242dc8ebd1d8a0b34773861104063dec107870d0242396c1aa866d018202ec26581cb1506423c7ed90690592129411186a908163f443728fe3200a055a037c58904ba0f0c362806f074500ae6118c27004a001461280cb0c4602940bd81eb0166122c3868abb024211bc0a282c903b6162421d826503ba15642ab83cd07861454015857b0bed05166118c27004a001461280cb0c460294084817b03d60acc2ee90551d52374408e8e6f02d23ac406d84f506663dcc0af843f00be3e242dc8ebd1d8a0b34773861104063dec107870d1576048472d83550cda030405d84cb03962a0c8478fdb20d2129411186a908163f443728fe3200a055a090c67d11d213b4172847c82131c3444188ff029502967b98dd1023a3aa40af80db184630943118e6f02d213d421f8eb1211e032c107817b000a3e246138c291f8e11bc1c681051cb60d5403283f300be0a240848ebd03d613ec3368ee70a6a)) (q (ReplayFast.packedGroup 6 0x47473781691d623b141028c1f0a76379410d8f7301823f3c15980251d7a3aa40008c251846374408e8e6f02d23ac476282cd040a307c29d8de5043618047b980db01d60ccc1e3850902be10fc0cb8f7b05060c3422e859b03a20954009820f0d0617cc23783990b9e41a4098810502f607dc2618e5b028e078423b854b0d46075424081a7070a0e242c9811b0109009e12a846f07322f9c31781c9033e13c402d812509d6060411580c908ae111a012c641184a015c0a68c2280472a0c00c86a900d21aea010c5cf00a6016418380a1017200fc0b582f4803f30a401680d4802b03840fc40138002308472c8015003e309410b80d1200a1eb409a8c290b9e004c24c856e802700043d681351f8e3dcc6e8811d1d52057c06d81b509ea10fc7738695032e0a24614861d211e23a47588b590cfa41a41778aa901161cbc1b283ed05d6308c7378c271f1225fc3148b630e320c0c1aa85b91102031406380c3033a035c75e82bd01ca2a1c53f898908c60b3476282f11f3e18441048f7b1f22004c7e7802101ca2d8c2678c2302a211e43a8858d00f20f8405a8913067e1a72010cc1f0a7609fc3a7801d0c6e102c23b813b0b3600847ed80b103d20acc2158304804302d44a88a6514a5007e00a8c250002308410b87ad026a30a42e780011842085c3d68135052e30a200bc017003d005661080010c463094322821712fa25fc00a82b6803f007c2558c790c9d004660f82690392004200ecdd11bca081410d40139d521a2c32680ad01560072002c88b079500060008013000a2d944bb86fe800b00141d28070802300442ca4013800a18742f9822c800b000431189770ed5000600280af0042308c61380050aea008c000832108de012c0c781ab006a17f40b68755008e126c1a183790055000661180050042008c0098c250e1a309c2ba80250036014c1058027031e00f40ff81af0932054c00080ff184600140108023184e15d40bd8c2500260094029820b03fe06c4386803d13f62a0c2e58499006602444bf806501ba13cc12e8141092a028c2108ba105f62cec5a9818c806700146118c270042008c6128013004a014c38680dd092a222c35b40018c26186425780010636019409183610c6900960108c23000a008c0098c2702f600cc0d58024807b104406e4035835a01fa019cc2500ad00960c785750b96126411d85f100560a9c19682988027308c61380050042008c2ba8c1f00b6004c0128027071e0c8439381c10b0d00966118005004200940114027835a01fa012c025035e06b40d94025983e004c012807f05ae309c60f847900b615d430a812d02ee1c8405b84ea804b0e3c0d6807e804730945418c210cfa23a438580d116a2056c011870d05ca03a2011cc25184223a433e8c270c462d441938575183e016c16b801308f200d40b38025004608740138049006500960c281828047010c01180f7048a19f42684021984e0084611800518520e5c24c80248043308c613802100a630a42ee8005072e309402e8c25000a30a461383971846008402985750cfa23a45a8821d007a012401981f10282058202ecc2102f60174362805f0e1a097416483db0282037202fc1ad035e06ca02ecc270aea014c00b801b1842122c0ff405791fe19da019cc2700a6307c23c838f0ba600cc08a82248093040c0c581b905b60c0c31d81fa807b014c2ba81fe804330a40028c271846008424c8397004b0abc025824280430094612870d185217740028c2718460e5c010809f009205ec15381eb04b61984191803c809300840128c250e1a30a46108b5105ba08f4024403d853e0432010cc23185217740028c27061200840bd81ab01ee151418a8c29184e14042378057042600f40df4057984e0c84237860b089e06fa010c00506120094612870d1852177461088e905ca085c5a8805702fa005401086290a8a125c3974021804208540c3404b984e15d402c8349023100d660f8013184e016c2ba811f01c20e3c081818b093a00d461088e916a2064c16e81fb00ae0b6c16c80150d9e092406c886901e206442e040358d8a05ba012c025015e0012015c3090e3e03da011cc270086008a012cc23000a30a424c8c1f0bba309c052817b04a2075c2d585a9004a027c19583bd086610dc09b402580b615d426e848b030a0b5c0fd4023871603da00ec3b30995001601280050e1a3092002cc23184e00140158023009617cc7ed823b1506172c7b9802520d23e2482a8dd1023a3aa40af80db1dce06f430e86130c3232b423783dd211e01ac344817b041e39bc0a381691d6213d434a805f0b72017472d803506aa043c7bd820301623e4400e80cb01323e247b98c230046309c01280050056012c30e806b041e3aa46e8811d0b9617cc11d83dd1cde05a47588ee7150632b4344805d1cb60d5408780db09ea1a540af81bd00be16e410180b102f600d40a384a9094e186423786130352423c7ed80671f8a401429a8f7b1f2241a482a835f0266041c7e787010829026634584cb0176102c0db8098803b08ec00b801d06560cc2065ca83070a0e2435482cb00d30b24252405d984e11bc6568c250be608ec6118193008a01a2025c02b04760b340118a830b9600147b980251f12308c6e8811d1d52057c06d83590c3a32b46128ee7211e1c340de900500d605ec107805d1d7a) (ReplayFast.packedGroup 6 0x16641248bbf013a137c051802f0d1a2ba420383aa805300045a58b3a804711bc2f9804503c6016c1b1868509e204e4271807b06da15842fb40199fb63f8c2cd81d108d6172c085811101fa0c5c84386a30a963fbc7f8841f083a008a002c00116960054614893f1506001c30e8003195a2aa4010846f002608fc2ba85ef06420d6c025818f075a13ac24783790612142a001cc25002a30a4000800715521864309861d0052308c00a8c29000e40143868dd1023a3aa40af8f731dce06f40008b4b127e2a0c30e8aa900423e24847801d0c2618641ac8fc501b6004c1078e6f02d23ac427a8695032e16e41448003002a00040098227000a02ba001d06905de023c2a782cd0be6006475e80171d8a18441048f7b08ba3e4459d834b00562a0c02d84f10c5e000c0648125094a19e43ba84a28057081426580611f9e14242cd81d108d6042c08880fd062e421c351854b0b9605ec23b81470196102a014cc23183e2d2c49f8a8300420074237805b005203bc0e484f1022a0c64064821e8053023c60f846f1696034c2a8858f0e5e1a34081834b099e15e41b7814106320fdc365402188321bea00cc68f1849005600080070c3a00846118019183e0054009805b02fe17cc1bb81e305ae038c01b8094804310b46134019800e000430e80291846001c612870d0a7600045a580151552187400e8dd1023a3aa40af8f731dce06f484786130c320acc7ed85cf01b6004c107802120d210b47c48e6f02d23ac427a8695032e16e459d8b4105d61b441a58b631d7a4014166842f00323b1430881951ef602c47c8868b0176166c0e8802b03c600ca015cde5040a132c20581e90d46075424080bd0856396c01a8fc6805310b461340238b360744235810b022203f418b90870d4607a40bd819b08150086003861d00022aa45a5833b002a0e442f78511064215d4009823f08de173c025875506860ebc1bc83c100da0efc010401d92fe2cea00ac001000e187400a842d184d00560008aa9000e18740008b4b002610b46118015183e0b5c59d834b16820df422180290b7e062418c838e802b004c2e7842f059a3dcc00080070c3a3094011842d1f123b9c6e8811d1d52036c5a58c231cde05a427a86950b72057c0de81971d62083c834908f0c26186429d870d001240140158ebd1d8a18447bd82031f222cec1be82eb06ca0d2c4bf80190d1601cc01280150226169c11a854f0492058c72d8fc701360b841aa8fcf068205d426580270816166c01681d10d460754240817b0c6a069c12e80c91bca11bc02840159ba20474754815f1ee6001c77381bd01b600045a5861d184a008c6118e6f02d213d434a8197085a3e242dc82cd1d6200ac75e8ec50c22080c7bd8f9100261864309870d167600643458073004a25fc1a582eb06fa2d0480280090a76173c217820f05de41a4847801506b200d472d83550996102c7e880270b360744235810b022203f418b90870d46152c23d8de50a3200ca00acdd1023a3aa40af8ee7037a036c6118e6f02d213d434a81971f1216e41668eb11d7a3b1430882031ef63e443458073004a14ec107800105de187484786130c323f1c7e780270b360744235810b022203f418b90870d4600b42058637099600741aa847900b6005472d82d3038a032431a4033833e1b140194035984a0e7c541870d0cfa23a439d8609097a035c50e8372806711e402a402d88ee1d9a00acc2302e205ec0f584cf08f2005402a402b805625f44bf86d08057001c0008b4b0c3a2cea00acc2300b611e40bd86130c3232b42e78435069213ac026801503be049c108402785661422011c023015d00662e78f9d1f3e02b400c8585019226242b4402585661172011c025000e00040098c230c3a1a644bf897d004e309438682490b4e17c424a80dd00a6008a013cc1f044d00960008b4b000e187459d4023831e05ec0d581eb0055001e00383a5038d001600f80a3183e1c34002897d12fe092417084f2800b307c3868c29003e1b4c5a5855d0ce61cb400286b6804309841de871707a1001e0008007184e188c21640078c823dcc009802518463b9c1668ebd1d52374408e8e6f02d23ac476286111ef6001c06d80eb0d2a0a0c03c853b184a00045a58aa9004e007431b864d017637940af843f032e0c3405885f308de0e94022820f1fb641a401a8c251ee6004c0128c231dce0b3475e8ea91ba2047473781691d623b143088f7b000e036c0758695050601e429d800116962aa4013801d0c6e193405d8de502be10fc0cb830d01621c342f9846f074a01141078fdb20d20acc05983770042423c2168f89005a3f1c011840b1fa21b947f181d1200a152c019402d8002004c012800708de17cc6118377004210b48478ee716962aa40139005005900d6614801f0db61aa405f908f085a3e2420586e503a240140f480338d46075405e81051cb5008661185f3036215b401081fe804f308c2f983a503c60724315838f0e6e09bc59d40078c823094000800718522a0c04781730a9d001e5f38c25004a0004554801308de17cc6118255004e00cc2f98be7155210b44bb8b650c0a033c0c0850d0ada00842448006806700d47e3866511162234019802e806b004c012800118463b9c5548027200a09542f9846f005a423c019c08d004201ba016cf89004a3af47548c231ba2))) (q (q (ReplayFast.packedGroup 5 0x4c610803b003600441628c230476309c00186130c32003431a85570192056424840038026188c55d8011184e3084611820b00a6000425882c5047600340038635076200c41178b5304d609c400140138c4608d2008c00518450036610803b03a5002e61088e905f9002607984eb05f100160028000800f172c0064005809e3092001c07503f5000611d80030002309447283ea8007190430e908f1dce32b40028c250006309c0d18f871ee6374408e8c231cde05a411b8129037a112c8028009014e02a4068820f000e30a47e38289056216cc834842d16ca41541258e5b06aa19d41008695010600941af846b0216044407e8317210e18e42cd80271f9e018c07387c30d121742003c001184a190430e8c23000e000c6138977000a239454180f912b213a45b2808f0d6e08cc1e281e50c420c0c17380ed15222a2c4ed837b07a6265451980e50ca61caa004c003184e190430e89770016000461286410c3a308c003800500060022005cc2916ca09a437f4009984e25dc07c84e916ca023c35b83c50c420c0c0dd81f4800f239438985c1012e0672002cc250002002c6114003984a000400188e507d5000e0018001184a158c4728a830012000461280030ac6001c472808f0c420e74320861d000a024c3564009984219f41738c210cfa14e45a8815b01e9001629b8004800f002c6114005983e1aac6118151010d000e00181311851000e61280010006002c61140038002000c43c88e505e60f2a001c0010022308c166800111ca423c7e38c291ee6374408e820f00063af40958005183e379429d870d01f602241ab843f1dce1a540cb8289000e03e455485c105d61d2a003d055015e41a407c839d033a00242e08e6f10ea21dc47d820509660b54314850701ce40147c4872f098e13b47bd83c7169e396c7c8834102ca001c7e780270b3617cc00b81570d520692008cc210a72085c5a888910e5e25f435640058002000c0028c29033e0042003cdd10d1619340a48164800b2394386839d033a224c3a882bc8007000c4368c290732239423c805b00fa14dc043828d050a0daa001c547183d000600380010006309c30e842c800730940028c1f0006004c611817f03c605c41c7400598461c346e8811d1d52057c7b980071dce06f430e908f000611bc3098619195a00546148a83000224fc7e28b4b01b6004c1078aa9003a00847c4800520d20bbc73781691d6213d434a81970b720a2400c80070c3a00045a58aa9003a007c4be86d0803f0004003861d16962aa459d40199d7a0b342f98ec5008a18447bd80b11f2200a41a5897d200a008c10284cb00c202ec7e78019003e) (ReplayFast.packedGroup 3 0x133c02c834b058600142e584b10c26186467e823b019204fc0054029804e32b400083a70b2a000a012c005047630841628024804f25dc613834b00020662006c00116a62d440064019800a001c2588018802f08ec00b4015874a0052012c63500120324610801b00a60034105803b0aae0564040402396ca092a010c00116a6074a00fc23b0989004e30e83a50be6127c009400980020014004401d85a20002001c00300e1006600185b0802f000c32040158006095a009c00304e900461ee80038c46000c4bb876c8007004461380011846004c6108003001312c4162823b0b961c8c00381710762165400440038002)) (q (ReplayFast.packedGroup 2 0x309c00484b10032006c029803b0b2a186400880c9050209ac14780410ac2098a005c0ff003a308c2e58001074a005400186890c3216540128039184e074c5b2857e800f002c3978b51184600140008b4b001a172c610802100722d4c00386b50b2a13bc03b82c5003d002e0138001005225dc6138c230e06) (q (ReplayFast.packedGroup 1 0x8c6138c23000a08ec07f8001042e05f408b81cc8007001c65680ff0b2a000a004c001184600142e582df047603fc162817b003a18cc31a800b0046) (ReplayFast.packedGroup 0 0x30940098017000e00242e580030002037c0078cad1842))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040020000000440020000000000800200880100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040020000000440020000000000800200880100004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040020000000440020000000000800200880100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 91, 101, 115, 157, 170, 174, 205, 218, 231, 235, 250] 0x4000880040020000000440020000000000800200880100004a0000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
