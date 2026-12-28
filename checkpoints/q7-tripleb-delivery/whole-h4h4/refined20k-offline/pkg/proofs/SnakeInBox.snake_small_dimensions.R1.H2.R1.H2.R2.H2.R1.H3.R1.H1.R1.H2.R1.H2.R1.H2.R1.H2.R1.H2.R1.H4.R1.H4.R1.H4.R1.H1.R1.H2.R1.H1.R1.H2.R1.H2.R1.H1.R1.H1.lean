import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bb)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c718a7)) (.fork (leaf 0x13224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2984b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11318f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be35c63857)) (.fork (leaf 0x10c16f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x79072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16629c51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023e440879)) (.fork (leaf 0x17a2d44a835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2344580d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f470881)) (.fork (leaf 0x1da2f4568ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b633c658c3)) (.fork (leaf 0xea19431845) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1151dd)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xda19426845)) (.fork (leaf 0x1762d459833) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x10e1c5)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa25449815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021f43d83d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642b855) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b635c69853)) (.fork (leaf 0xda1ac2682d) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762bc5588b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b633c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1d439835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b448831) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16625449883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434831) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c45782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b61742d853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x13e23c4580f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x17a2b45282d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b432825) (leaf 0x124818))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c698b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xc217c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1161ed)) (.fork (leaf 0x16e27c4b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xf61ac3182b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d234464889)) (.fork (leaf 0x1021842f851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b616c2581b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21642a819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c470881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x117195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1181d9)) (.fork (leaf 0xf61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722dc54839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742d81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b617c2d853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10416f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23346284d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762cc5589b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b635469853)) (.fork (leaf 0xe21b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2781f) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644b889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19631c61883)) (.fork (leaf 0x1b616c2981b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c437869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e42c839) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2944a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21642b819) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e2444788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023e470881)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca19431845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea1942a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61bc35863) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5582b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e3346588b)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x114a27)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x131832))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0x12689c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1da2f45688d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2ec5989b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842e851) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c456891) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a228448889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c45782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x108159) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3b47586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x1da2c45688d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219422825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc29833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba1540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc4c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21642b849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xe61ac31843) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d432835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x20230440841)) (.fork (leaf 0x1762d459893) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x15e29c4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x104a07) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d638c5586b)) (.fork (leaf 0x10d18f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c4b857)) (.fork (leaf 0x10716f) (leaf 0x12c828))) (.fork (.fork (leaf 0xde14427847) (leaf 0x6704e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1141df)) (.fork (leaf 0x1021e43b869) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2d452895) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x111197) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15e2b45588b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da39452865)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bd)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644b889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19416825)) (.fork (leaf 0x1822c457831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c631461883)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c43786d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c658c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c62cc51883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434839) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d452895) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21e42c857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023e478881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d633c658c3)) (.fork (leaf 0xca18c22825) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d42a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1151c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d639c718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1722dc5a899) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a31461845)) (.fork (leaf 0xfa1742d855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1b61742d84b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1da2b45282d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19a32c4684d)) (.fork (leaf 0xea19422825) (leaf 0x124898))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e31c61847)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5989b) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1922a444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d236464889)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xae15429813) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16228448889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2fc588af) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2cc53837) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x17a2c45682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc59833) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc217c2d857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61ec39863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45b899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10e1bd)) (.fork (leaf 0x1b21842c857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d4598a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718c3)) (.fork (leaf 0x10317b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045e8b1)) (.fork (leaf 0x1b617c2d84b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d638c6586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3646b857)) (.fork (leaf 0x10616f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x106a0b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2e45a835) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19231c62889)) (.fork (leaf 0xbe15c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0x128820))) (.fork (.fork (leaf 0xb613425843) (leaf 0x112a23)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x63e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d232462889)) (.fork (leaf 0x1021842f859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc48831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c632c61883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c437851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xe21a432849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(finish h)⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642a849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a473869)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1a432825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215429845) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61dc39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc5a839) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc21642b849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10813f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca31461845)) (.fork (leaf 0xba16c2681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16626c49883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439853) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1111a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x118a2f)) (.fork (leaf 0x1b61742d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15e27c4780f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10116f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5602c)) (.fork (leaf 0x1da2f45682d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1ca19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a895) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xbe16c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61cc29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a472865)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5589b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c456891) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a22c448889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc4782f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca29451825) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x134838))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x1da2f4568a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1121ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61ec39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1da1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d63346588b)) (.fork (leaf 0xe61ac31823) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xba15426845)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xc21742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235464859)) (.fork (leaf 0x1e61d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61b43582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10817b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18e31461883)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d632c5586b)) (.fork (leaf 0x11218f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x108a0f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3746684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b634c6589b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc54831) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c678cb)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ae2bc85e9873e0e7419445e791b62cf22f2c39307220ca2238c8f508e1121623b848511ea26322f0c36306d20d1a2e8cff7200d0fb61f68e308b8b0fb471745c387da38b22e0c3ed1c5516fe1f68e288217042c6a445bd8216351a2cfc10b1a8915a60858d428acb042c6a043b7876e34ea2b0c3b71a7115461db8d368a9f0edc69a454d876e34ca1eac3d51a39152e1ea8d1a8a930f5468c454787aa345a2a2c3d51a29150e2228cba8a2f111465c44e7888a32da25ac445196912be11e8c9887fb0ff464444ab87fa321a214c42918f5112e2148c7887c731ac22583e318b912862258c58891f2cbc36a42d996620b620b7cb3102dd0186598806080bf2cc402f448d93122ffc4c6448b95da21dc5044489966a02a423d8112890f2434238c9a9130d11ae3b68bcd0ed511761cc832888b71b743b5444986da19744818658887f045c59a43ef9c8a391c16bc87905ae2cf21f6ce250002389a018cb35022600c408c43e7810e01fa1eec9eb13da0caa035c32f00d60cda1ecc387081e0b4420340ad815a2ce21eacd1106de344a1dbcd2f0dd234c211fcd1f170a3482085cd3d073634fa07fcce501fe339a005c00b19ee3394673823f00160fa42228cf7021632ac65d8ccd001633e466a8cde847f32fc5be8cc08217339c6728ca116ea328a005c45b0216111465e83e9195e10fc64f83fd191e08fc1ea83d907ba0f9c1db800b200a400c60f400b801630b21dbc3b718750f9e1f68c4487bb0f9c62943d987ba318a1eac3d518e508fe1f78c80821711141f4823d07fa10a46688cd3197e330465d8cab195a32846518c9b191231ec08583e307b2316c62e8c57189608fc624410b98d63194633810b0891116e66a8ce28897112c62383611891112e1ec8c4a88931a8c59a444599620dcc65943e9847a10fc64e423d888a11241f483e307b231b46378c6718b6317462b8c4b047a3122224c42918f911161fe8c8a887f10fc21483ef18fd10fe1fe8c8c885331d40018c7687fb320c1b68c8487df0f541f48c7087ab0f741ea8c6087bb0f9c1ee8c5087cf0fb41f38c4287db0fb41f79003200230721f7c00b18550fb61db8c3887d30f541f18c5e87ab0f741ea8c4e87bb0f9c1ee8c4087cf0f9c1f490011ffe306a1f4c00b18510f9e1db8c3687c70f541ec8c4c87ab0f741ea8c3e87bb0f741f18fff1ffa30621f1c00b184d0f761db8c3487b30f5461e83d907ba3fec7fc8c1487bb002c61143d9876e30c21eac3d507b23ff47fd8c1687b3002c61243d598660ede5988c2e80172cb4610400980122f1400543b380122f0c00543b180122f0400543ab80122efc00543a980122edc005400780122e740054005800a2d74003439b800a2d6c0034373800a2d640034003800a2d5c003400180022d54001436f80022d4c001436d80022d44001436180022d3c001435396662cbc5a4434796622cb45a3432b965e2ccc5a24329965a2cc45a1432780162cac004432380162ca4004431f80162c9c004431b80162c94004431980162c8c00443179636002a188cb1900150bbe58b800a85db2c5400542eb9622002a174cb0f00150b9e586800a85cb2c2c00542e39602002a170caff00150b7e57e800a85bb2a7400542cf9536002a165ca9900150b064e4800a856f271c00542b59386002a158c9c100150abe4408006855b210c00142ab9082000a154c83d00150a9641d800a854720e400542a18de6001a14fc6ef000d0a76375800685371a3400342978d12001a14ac687000d0a46340800685131954001426f8c96001a135c647000d097e32280068483185c001423f8c1e000a11ec60d000508ee003860b000908de00386090009088600386070009087600386030009086600386010009085600185ff0001083e00185fd0001082e00185fb0001081e00185f9000107f600185f7000107c600185f5000107ae00485f3001507862f6800883ab179400441cd8b8a00220e2c5c30011070e2e08008837f16f400441bb8aa200220dac54f001106a62a68008834b152400441918a8e00220c3c543001106162478008830712340044181891600220bfc489001105f6243800882f70bbc002417985da00120bbc2eb000905d6174800482e70b9c002416d85ca00120b2c2e30009052e170800482930b7c002414785ba00120a2c2b10001050e157800082830aa4000413d854a002209bc2a3001104d6150800882670a7c004412d85360022088c1870009043e0c280048213060c00241018302001206fc17f000903660be800481a705ec00240d182f20012060c177000902fe0ba8004817b052c00040bb8292000205cc147000102de0a18000816b050400040b381820012058c0bf000902be05e8004815702ec002409581720012044c0b7000901f605a800480f302cc00240778162001203ac0af000901ce03e800080e301e4002406f80ee0012036c075000901ae039800480d301c4002406780de0012025c06d000901260358004806301a4002402f80ce0012016c031000100ae0178000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5b419847f9915e0c2c4c447f58f0e07bc1a98005068d1fce705861b1c111fbe6ef8dc31b751fb674c88eb1d351fae4ae8b4c8fd303c45bc80ee8fcf20a43fd47e58d2e1fea297c52f15222cf23f1c3370fc32d8419947df94b21eca233c45508ce189424647dd959a2b245a6471d8c02263238bc2c90b4a12ea385c94d12922d32332c6650e0703e45b080f48d9f0b242c984ba8d432ce4127824a8ce31c0c385832a8c3720b459d45178ce22d02257ca830c2111160b186ea887f1b2c3678b3704f200dc0d6440d8c6a18dc1adc35b16790fa638d871d06550f5624983b78a1212ea11fc3610c3508f638b870f0655042e48188ff065503fe59a843f16e6047207ec411081a2d2a06ac98b1806261a005c23f0fba042c1db83fd1a5a0f5428b84af001608f41f484451a1a33ec6878cbf19aa03f465f8cfb01aa324207ecc99195a03fc6608cbf19fa33ec6508ca301fa1a8459a40ff997632a465c8ccf19be03fc67944af895e332466a8cdc8a2f335428b8cdf19ea002c68747dd8e3e355a11fcd6b1ad21f746ac823f1ab51f761fe8d290ac216f42a5c71f1aa90ff62a587dd09ce33d41fe851719c11f7668584e719de33946738d0919fa2dfc67d44e787fa335466e442987c633121fec3e3095e332a1f1c4e70fba1f7c1fe84290fb60f8a3efc7cf192d1f763e48ca68fb71f6c59a8c670c6e31923edcc6500ba319a3ecce17000e38623ebce53000a39523eace61115e398a3e9c7d3166a3c9c2408f248fa73c9423e8f268ca73e6c28f8f9c8b2f194c7e385971f89194e3298b408fa33f9c1d98fe88a873fbc0048ff08a2f12bc66785430f920fa465544af8a2e1f443e784ae8fa31f2465447cf9922024c649471f9a962cec38f8d4c8f9b094c04582288487090c59c47cb8c4a0cac450898684e3373c1388dd08f9332840568ca28f8f3a4c7538ea91d323a6c7468bad1d051eee1a987b986e60d1a3dbc2d506120aca3c9cb4112021e4a3dac6dd0ed11ece5248c0114851ec67bc84cb1ef51ebe308832a8f5b2cfc3d58c0512651eae4958b3e853b1d8c14e87668f530e0c1bc83468f4f2ce439687a581420d1a3d1ceeb1dda10544b18b3e8f432d0455c8c05157d11761ca845c849b093459c457f8afe2d023cfcb350d2e20a4356479d96822bb44ef8ab88f370ffc0a584048f33275c4ec832a8e131c2459d4755849e094412a834706ea1d545a5479783ee07e4194478f866e01ac26184bb02f21e3a3cac5f5007e03ca3c9cacf139e2b023c7c101068d1e3640a827d166d1dbe0a483468a07140c2868b4a8edb20344088b37008603ca3b0cb37031e1d7e59b815b03ae06ca3aec25102b608b23abc5f5068e00fc07d47558a060ddc19b475183f201fa3a7c8a311520caa160c50b092a12ea154c2c105520bac5a6474d893e1274194474b8a0a143c5a54749967a0d6c1af8b6708fa2cd23a3cb3f10b626644808acf0e751d0e00281cd038a0bc239fcb3f12622fc44994291966a1abc14886ac8e7b1784198473b925a2cfa39cc5930926161239ac25104951cb6121824901a21c8e12983468e43297c53082c9065d1bf640a84610df3024407846f785021ff237acf79143e3dea379c5fd08021bc64af896506a51bbe4f28a408ddb257c4ae896506a61e045a646eb844e2dac11546e782ba18fa335c3890cd518e64d289af1699017602e86391679193e2da864e8dcb246434d89868acf2ce42bb856704851b8606083468c4b246431246df96761c043fe46db912e0caa36acfcd0b723f3a329cfc51f8e194c56a8b3e8da321ac3378a21144a2d32361c9e313c20caa1acc35916791b066c28d9a8d7f373c12b8dd08237046c59a46bd96761bec40246bb926a2cfa35ac4930c611ac643b8a8f0c791a9e2688b4a8d4b28345fa8a108d471c0434ac6cb0d891a367d783ab1f611a2e2498582882b3bac20a8eec8d133de47bd8a2914560d4a343c11d1669045e59a8b71022d1a1637f8a468d073af476946819e660ea479a467f9512293233dcfd10cf519f62ca857c855b21c41568a0e85b714fc16d464d8c9a3f6a33dc64d1fb1199e3338b3e8cf3286450b8b4c88fb26e423e8b3c8cef1be437186148ceb2bac5728b4c8ce3160c5ca85788cdf282c6098a0e8cdb1c1c524466b8b2615f2334c59903f615fa333c3c917460f2a32fca891489195e37d881f0ee61daa32ac7730eee2d32329cfc50b4e3f1a328c8df179a2372327c1fb0b0919367ea83b11fad192e52f88930e0e2912322c9150c8919263838a488c8f1bfc526464592260caa321c76317ba1d92320c8e511ce2d3231fc4bf17461302318cb4103f618c231ecb3d11ae2fe446a463b96761c1c40146318b2a1602245c607091518b648689a91321189e41487fe8c4b245c195462394be1bfc310ca89112629121aec35d1679171e1d885c68c3b15f45a0461985f20bcc19445fb860617ea30bcb370c461dd43a0461586de1b24362461395a62aea308c6e30ec5183e1b786c90e061b12306c413081e0d1a305c00915162bac58e460991b22fd446e460793ce27a4195460591d2238c1a9460395da2d022fec94b0bf918064cd8995169917fe1d183a5065117f64a783528bf70bf419445f98dc627a436245f78eda2f643b345f58242048c1a345f397321f1a2f8cae315a616022f6c5b50af1) (ReplayFast.packedGroup 6 0xde43dd45d98efe079c3fa45bb96761c4441486930ff514fe38689d306de1b8c36686c48a7b0dbc4ee86a285332bec36b40658532019229cc53f0a79018e29f806282e316ec0b844a18bba14e20fac5d903e90f8e1f18ceb09421f44681454d87c615343468cec8b2f194c2cb48e58ca62392470c8e111c925667bb8f8a92af3dd47c549559eee3e224a9cf751f11253e7a78f6292973d3c7b049479e221dba49acee91dfd24ce7738efe92633ba477e492f9dce3bf2496cebd1da924ae74a8eaa92533a5c75549279d2e3ab2490c5c11cfd0fb66fa83ec923b37dc1f6491b9b96378248acdcd1bc5244e6d18db48017002c6c94911801636421f1c91107c6331a488ccc319b5150e7ef85428b7b3f742a145619fbe3f8a2a5cfdd1fc50ff61fe8d7a89570ff46bc400b87fa002c6be44298956358a1fec9110a9616f42b0842907fa34aa488c4ab1acd239e2558d648a873f842a1464d9fa619322cbcfc30b2d23967e0859690733efc41c48e39f7a20e2329cf990ca523867cb86528f9f3e543e748df9f261f3a3e4cf910f9123767a987d391b63d123b7cf230edd171679085c48d033c7c34087d31e591a063408f3a91b7236446d8f190fa63ca246dc6811e6d236678188d79dde235676c88d39d8a234675988cf9d3a1fce74387d787de39c22e0ce410b81167e71f859e8ad338f42b447d59c7215421f7c5bf0faa1f5c71b83ef1c911f5e3eb8e568fab1f5473243ed9c0e0fb22a7ce050a9d151e70185468fb337fc25a45bf919a16fc3ec8dfd0fe638323ecc7d91c3523366f388c99ba623166de88c19b4e21266cc87db9b061c7e6b785658a8a35722a6cd01094115163e8871f0aca15346918cff0a891c7e38f8d4e8fa333a4346ccc319ad112e62b844a8ba3315422545438ba2150c3e88fec8a87150c7fa45d18ba21a343e88fea8d1b150c7f946538d1a3eb43298fa28d1b1a347db47cf8f9e3eac3298fa08f9f1a347da47c98f923ea43298f9e8f931a347d9476f8ede1f4c798476f8d023cfa2e2c5c50fa63cba2e2c6811e79170e2e187d31e55170e3408f388b8317042e183ef1ca1170e3eb8e5e8b831f54736459f8b3e17041f78e4e8b831f5c72e459f8faa39aa2b4c5690b3e0fbc726459f8fae396a2b4c7d51cd115462a8856907de392a2b4c7d71cb115463ea8e6687db0fb42a887f31c2915463ec8e228a9f17142a787f31c25153e3ec8e208a8f170c2a387f31c21151e3ec8e1e896b170425a87f31c1d12d63ec8e1c895712ac2cf84291a4e1542255c71f1aa5128625085690a9e151c69244a18e3e3542225c4b50f921f3c255844b09421f6a240cf171e2a120478a84631e2d12064ce8b3e88fb11f42408b348eab094c3aa42b380020cdc035876f0565067e0cf81a102121cf2376c9630dd91cb63968b388bd72d042da85ea829b0dbc0cb816b02991fae7758eed0f461faa330c001114221c4424465986da198432c47b58ee21ed203fc36d010a01fa3f2cb3b10521f923dbc0010f6d178e1b680c5014601fa1d9c7e516750a0e1d982830bc51a2e5a085930d1519ae3358b408d2b0dbc34a475186da1d4239acb3902d21cd202bc05300aa015c59e8a890ec51ac63588b3c860b0bfc17b8305090e2cf21d0cb41074217b22fcc36f0bf122f634d8448823b2cd40368049023922de2048b73080516064c48bd5132106c60b68179097d06be59b81af170206c22becb410b022ed42be4117822e046a33bc9e90ced19463288b3c8fff1ffc59d40c386e6030a459c581168115e62bc8b408b07160c5a047418e822cda1e2c3c5167d22c6000884891530eac55048a391aa2cf244ac3b30bc520064008b3a8ffb1ff459d488d92662cfa445c92f167d182e4d7860a82df1ba40b7488980020aca443c931167d18263048b3c910b237c59e488391ae2cf2440c36f02990f0e1e18b3e878f0f1c59f43c987922cfa1e6c3cd167d12461d4849087970f2c59f487f86da01fa43ec36100650bc600282f083130e6c0c445538756154a43dc1af166d01ee001807a835706ac59b487983622cda0d9c1b3166d21b61b786c4848f091c59c424984922ce2122c24516710a9e00382a68497092c59c435786ae2cf2435c3b316250d7e1af8b3c86ab0d5459e4869957e2d02004c0091639218e55c8b409007200c59d486195822d0242fcabd1681217655d8b40822b045459a411382262cd22bdc57b168120de1b686588d671acc59a46ad8d5a2cd2357c6af166917be3ff8b3a8a931fec59d44e7801217ba214c54909ce34146838cfd19f633540948b3519ca33ac66c8429197e1a6466044e789ce339441b8cd519b210a465f80cb1981215e59d87fd17c620020d6c1ad166d0c26184830f0651214e4c38bfb1319212e6bf87791b01211e284851f150619b2422c4970651046608c8b3488b71dc422d48438bee0a743ba83529083256c4b08b4c907f01bc1a3483d950620ee5248bfd14811f6e3ed8c6889cf139c67745978b2e3f2a41cc5971f9120de2738cf08f9f1f3c64a47c98f92329241ac193032a1172419ca73149120c60208071066120be1298251068e0b143aa8336905b2ce4054828f0485209e1148b87045920967d28a851f4d208e0af811104550dae74c836b1d35207677589511dd9206e30d848110331aac08a42ab93120aac39d4805865e))) (q (q (ReplayFast.packedGroup 6 0x2a7c49044ab962e12aa214cb17085115162258b170a890ff658b83fc8b7f112c54f8b170b7e3b6a25acb17153e112c25a48c988962c5c54f88c88d1b2c5c225868c8d472c5c22586a28aa3112c58b8a9f0aa23ad25c6c44b162e1f6a36bcb1708961b5a5c4c44b162e1b146f44b85962e112c3294565962e112c2b2454d962e112c2a643e3962e112c1f149138016244a470c82511c1165e412859691cb209447247cf904a1f3a46fc82511bd253e58c894e92972c644a545c5890217123b7c4811e261dba5bfcb191e952df658c8f4c96eb048c01e80f88d231a4448c898680d306b403481b288a32cfc1648451070a0f123f3c7e71675242659f832b1212213c39d4b738d7e37725aec8290e26201a5adc0f716be03d2555c87115552d664458bef110d2426483890906552d5e59a80c902312d560b9834693432cdc021827913412d4e74c83831d352d4622b803901e12d3e01c8a1c96932cf431a8a8f11452d1e20c842116952d161b4803f06692d0e5418a4896672cfc04885a50785199e59f84550ccd174659f8ec3082a1742598c44b162e159442586c0965f0cc4596c36506ce2d2a595c9a913252ca604880930e752c9e44e8b2593322622591c0f316d603da590c08b04a608b258fc161163d1be602184610df12bd62d28af4963f010c28e81b6963b2cf41b58ea6962b0dac7514af7904a3dcc57b895911ca237c589c64d11c619ec58a491194ae292a005cb1712222c746b68b1b1626002a58ec4ab00152c6e0ef8d5896333d044f28f42962f347c0b18d20962b3f942a14b1388520ff2588c84b1ab52c3e59b80370a1629f60b081ac91d32cf44748a7c949f2b8c5278346961b2cf42f3829d0c0904a667e812919f50abe1578a10961711542264b0981da03941e24b0780aa2c02582c9d515852c0e54488a2960300dc43e4ad594ae2b5257fca5f0c8d0abe1578a0895fb043c1a34afb8132020257cc50116951dc63b8835295ef3e1c7b28f6c909b21344584af581222ae2578cf6d1f01166e2cd85c68ba33b2c76f8ef487c733541f1444b8ba201142254aef9d462ba673b8e8c8f1735fc3c58d8095cf03d403380f095c72cfc04684130ccd077e6bf81df1b012b7677584251dd92a1e5438b3c85431b7450882a10ed52b667ac8f6c95af2cd4054811295ab297c28f8aaf166d2afe0458265104d2af62a585bc957305841124ab78b2a161255ac11b0f3617d2558c12316691bc677586f11dd92abe0b084c0852f1aec14b873a9557213c4584aa5813a030a550c00106512a7e71982cd1c692a7642d89fe953717d40794a9984d61daa54bc635166904fe67e8cfb027204fc1a34a9590da0caa549cee31df10206040887e952301644df4a8b94a629745a64a8790ee2a044424a8594be1bfc5418a4494ff36b46e14a7d967a18ac54485e694f3297c5224a718a4613fa536c1bb169523be47888ef16991af640686bc819b0334067832894cf1444021832e94c3091c5c4824894ab203437d88068b4f164c2d34a4f967e0b1c20783cc948f2d042da8516947b1c542a44a39968216d43344a338a922f7c4004a31966e14440b08a31032a06b2518cb370a22058415e8a2d035928be388870d065528b60c98328944b11d4064844c94431c14380832a8c3f187c11f4751873203343a84a1f8e262a245204a1d86622e8419a4a1b9672094c0508246942b2cfc32e8ae113b5284e374824693f31c0434a49db967e216c4ae49d393a2274c195485190a222c24ecc84f0cc1270e4e889c2939716d42dc88629393286c50e8352938f2cdc0ed8041035d093659c824b16ee09322d3c5a710b927163838a591499270e42a8660908b125442246f984f21be24e0c82110161ffa4dfc037019e063443e49bd96821664100857e8cd319a45a049bb968216d42bc89b9840a080c194403b807626024dbc2bf11110a1e143880093670af419481570936080c4d3c16b1101268659b851d02c206ac5c581ac933f075c0ed8346931f02441e24981859214741974751814e02143a847df8e0e1f7a4bbcb3704f205540d6497396822b3c4ea885c92e300e40cc887c92db1a3c41b496993b62774195496790de22c2231c99d08c62cfa4b1c99d13321444021833092c33be477d84151dbe3b04765495d967e266439d495b96761bec406880291bb2cec388869d0a91236e07c8b6d01e523667be87c891af3d547b748d59eaa3da22e1cf471e36170a469cef11e0923467638ee0919f3b1c76d48cd9d3e3ad2464c3ef1d1123167398e888fb339cc74747d58fb21f52460cdd51bd121266ea8dee8d1b1a346df47fb9b5236fa3facda91b89194e3298d9a8a8b15146bb47f39abe35da3edc5451ae11f5e6af8d708fa71f4c7bf88dd1ecd1f4e3e888dd1ed51f463e987d111b63d223e9c7d31ead1f463dd85c311b23c723ddc71f11ae3c1a38fc71f11aa3bca38fc5bf11a63b722dfc5bf11a23b222dfc551119e3ada2a8c4b50fe63a8225ac3ef0fae3a2a1f7c3ef096a15442df8e3a87df0fbc73a44b58dae12d44668e008daf1b144648dea8d8b1a8c4628dd68d471a344608dc08d1b1a344248daa8d1b194c3ed8d9c8ca7159438f8d868acb15142b28d7287cf0db400985e507cd15162a685451ac1177600e801b01921e52019c00f001a0d8402a861900650e0e1c188ed11e6) (ReplayFast.packedGroup 6 0x22043848bfa986f132c1d48b4a986b2cec5618a33159e2b1c415881f0982288c5a64c33901a28843fe4c2d931a12343a4469f95a62b0a274c1810baa02dc59f85590ad615c434f88ab09d130ae59c85590ae230ba5fdcb3b14661f9c5fd4c2997f22cda536c96513921cf6001841f068d13a642a8207041e25a44808987131222c423189990e7a064c27b84e9166e2fe416b8661167a1d2459c8c2f0bc11cf639e899908c62154103820f12d224043308b3d05ee30a239ec207041e25a428488810cc22cf417b8c1514da1cf2614c4b1096e054c2f0833697b7010c0d64a6d82ce2ce234fc55914da279c45581810baa02dc59f89010ab215ac2b88987131222c423189990a121a7c28480b507aa13040b980d3068e00fc1db866116791a7e3308b3d05ee30543c78bdb167a0bdc2568881032613a459b8bf90dd60b5c088869e97b713040a9873c94db0564618473d97b60eda34fc5e10e910ede17b873c830302dc59d85590ad6158c2b7818116721ba434e869b0c0e0dbc19586970d3e2cfc1db887515da2a0c50441818ab202dc59f890116761a741b7869b0656181c2b785710ac615ac34f8697185630b459e8b350b92173c0c08acf166a191459c80a9048e0944614418182b21bac44084df098205ec08883470bea013c088817b068e073401f85e1164601ec0c08a6c98630b341ea4c2f82a209443754a6d827a29b2616c9c30cc20b340ac83d498572cd41b78ad30c8a2ce405483b70486186c4ad8b370326055c44043b7966a02a448080b502ce30a459e89c30cc20b341db4c29966a305c23d814b068e17d4613c04f0235309637d8b36984700fc5914c2188c61cea60fc88d059a056425d4c1d81522ce260dc159044930660018352982f2ec459c4c1582e605dc3f14c0f85921e3a5f9c87511612f9624389a90f97229c3e54bcb8dca1f2a09dc48d167902de09d80910baa17242e785590ad6158c2b880b7115e13dc5e58b3717ca183417b8b3d16762ac41b7846117e62cec0918b35085e16ec3124bf397d61bec3fe4b71901a05645ea46b193521ac2558c69f15622fba125cb3904962dc4123481b809e206a5f2cbe502a22204068822697cb2cec5eb8bed12b52f2e6048bcb167600f45f98bc3181e00f459d80b510f22f9459a812317f21a7c5f74c0f82ae22025e5cbcb0c1a22045eb4c0982aa301613c8224980311845334bfd82b212ea5f7c03f08c203da096c461175502de59d812d17de2ff40c980b7166e1c545fc8225102a2f945fd85ee97fb04b45f7815911012fee0f58b3497f32cec406885697e707a40f680fc97e32a0c2804bef96762fcc5f7880d17e12fce05a8b3b044a1e345f88279166d2fbe59d8bef1022215a5f8cb3b0e0e1ff2280c89b15fd04b65fc8b3b0d3a0dbc34d832b115627ac05a8bfb016a02e45f88bf317fa2cec34e836f0d360cac45589eb0d2e2cd4207870717ae18342fa812d0a022a0c5fa4bfd966e2d7c13b887901fa03040f6860c97e72cec5f88697166a1a7c2078bef17ae18ec30685f50c362fcc5e84bfb844e089413c827501a22cdc07e860d0e0e140452f8a8314992fe659d8697166a2fe40c980b7166e1c540f5895b100620541124bf982b222025faca5f14992fce01780fe97df02e405a8bee97e302e405a8b3b17aa20344088bef80d206cc060860c97ab0a04112450186fe118401f833083d7186c5ea413b81222cec2e485cf0ab215ac2b1857109be142c59b813b1102104428081eb17da28cc34f8697166a2e8c5f7828b16712fbe59d80ff0df6200c40a815117de236a280c50101f92fbe017860c97db186c4148b3517ab2f5459c4beb902a00fc07741a9830a06a45a54be99676186c519413b816a2fa42858b3717ae183459d880d0a0204ea5f4c227044a04d428080fc97cf2cec31287050ff92f9659d8bdf8df60b62403c04f100d2f7607b8bdb807e0d1a5eccb3b101a215a5ebc16716712f56054824297a31a7c55880f8979b02d40a68b38900f052c1a3413b81fa04ec42b812d96761a7c34b80fd179a2cec01788db026a04b437d8b39040616d412480a9166a20a434b8806979b03fc30d895a9797053c3064bc9939e2f1e5768ac295631a5c5584bc582c621e25e1c80d102221ea5e0c69d0c491a665dc80310f360d1a065c0cb0d322cd2322caed0c8a2b0a5dfce83167a3a8c75287ed1cde23125dccb350242027c08c4bb781e202240794a718a0229c20f7cd7f1b02079c0f78346976311ec05483fe97570b24284832e81b306b406c887a9753089406f82288d5f18d43574ba3824a049c5a54b9d82f60d1a52ac82914a92e6e452842e8e2f142438b49bd96822e6c24f89bd0e992e6e5a085991166160c0ff85e4937b17944de4217842e084c25d454d87c615340948ce49733186c12547db865a2ea419a43c3967e1f6c1e14b33967e024459985a50fb72ebc1e246278b320f12217c9b10d2e261a16dc46308fa10bc4c842d98d2e189a031c39b06a5017e03182db00be004416c4653962e35b42258cd50fb61b0458886528fa3120458c8b1708962a7c3e88f68928f12044a345c3963212042e148d9904a23625cacb17163212042258a9f0fa23dba340c4810d01239e58b88e68fab2a7c3ea43ef962e2a7c22583ef1d1d15a654f85688d8b2c5c22586c51bdd167e54f859e9243)) (q (ReplayFast.packedGroup 6 0x9f41b785d502fa189405b85c90b9e15642b585630ae215bc0ac8beb17f21bac188815106e2220459c82398472101432243718172137c27b837108c62d8424683330a5f178459e431196760dbc31284e917d62fe44298999091a2b0c51983110a5e137c38484bb0ffa216c2dd452f967a2bb4403852e8b772ca45ea452f88120b4c1a344e9967e0f345b683c687530dbc2ea817d0c4a17242e785590ae211f44298987131a22bc23182ef02b2299c59b8bf90dd62ce412a824f075200fc03587db02fe140a1d4c7550a120cda1b8c88109be0cdc03587551671054659d85590ad615c45eb8311101a05443fe870911010bbe2ac856b0ae20bbc1888b3902ce054c440819318510bbe2ea836f02fa1894429898d08c6261c45783710baa0dbc0be862504fa2b0c429898d08c6261c45785590ae2142416282c9068e2cfc01f833106fe0dec0ac83a90baa2cec4c68a33130e22bc2e485cf05de093c59c42ef96960ec41778b3b103e137459c43a997f21baa1b8cb370326010c2888805068e20c40ab8878862330bc59c427d86de17540be8625016e2cec2e485cf0ab215ac2b185710ade2a8c13e8ad3159e0564375852f062211f44298987131a22bc2318beb0a120b1451984c10c3607140888347007e0cc41d481b506f602e45a586a0862309f45698acf02b21bac2748b3b04fa0b341b7862506222b4c0ac809117aa215a188cad302b21bac5638acb1466215c37d87e71056207c5b88b351672024c6178255049e0dc445784f71312220430086e906210dc626e898d091a1eb459e82b5169a0eac5d18b4b06e2117c24844e9966e064c28582791102130403480d109d114be2b885590ade15ac05b827d159e05641ea44e982ea0d1a1b8c16d06e20d1a26ec24f04aa118c4cc8601075614245a5882f06f630fa188ca7b142109f659f831116da0f1c13e8ad1058e2fe40c04311967e02441e4427d9676302459b8b7110ad060659b81930a16055c31f888101a60d1c034827d10ad05f605b85590ade135c0be8aa3155217542e485cf0ab215ac2b1857115a62b3c5658ac702b20f541628b3b164e056428484c1040e07c43758111068e00fc26e8111068e00fc0e2850902b22cec0c98279163e22044bb81bb027a1ba45198b4b14220c4440f8a7b0301137659b8a3314420ea405c87e703d62cd226bcb3f08c202441e443a991021ba43528a0d14222cf416b852f05ee17841db8463185906061d48b4c82fb081c0f880b70baa2cec2b185710ade15642b58181166e28843fe81a9120205f20e6c20703e230cc59d41a9967e02445b841818326055444086e902fa24345568a0d05ae22dc2dd8b3482fb0dbc59d8ac315da1c443f38b35167202a40be840508f62cf20bec1f117ca229c4c3842f08fa2cd406fc0a9080902de26b84e90302175405b8b3f12020dbc59d85590ad6158c2b880df10a62c9c4cc832b091a196c519861b02fa201c05c87090ffa2fe4121865917a905f659c8b3f1332240442b817d15a62fe450a865d0e76310c59b417d985e2f541a3809302e605ec3a384bc81bf135c0c085d5016e2cfc48085590ae213740d480df08c62634246847d02fa2cf459d8a331672215c5fc882917aa2cd406d80e7082d05f61a38bf91855037e0d485d5030215c42b1856b0ab202dc26b84dd01be17242e7856f02fa2cec0c085710ac6137451980b90e121f9c0f58b3482fb2fe459f890111022f5c1a3803f0a121bac0e686e9167208e412783b7167a2a3c337887705ae0ffc23e817d130e2d2c457837f066119660568658900f2cf459d888117f220a459c86eb166a08e4091881a8cb72cfc4808b370326220432d86eb01a2302413c8b5501262b3c4ed465b967e26644808ad31889105e02781168353175459d81810ae2158c2ac80b709ae1374519861b167e24042e7856f03522f6437581cd1672093c20b41a9982a06a44578305130e2f6423e86eb0f3608e459c4417882e140a26ecb370326010c288897689af06042b1857109ae2cec51980b517d9135e0aa8b368353305445782f7130e2cf459c8243136206160548b3481bf02dc0c084e901be15c42b1856b0ab22a9c0ac8b3b030a28cc0d480b90e121f9c0f58b348353061459f8901167622046058509167e12ec2608173059a034c5158a29068e000c1a989651116198c049865b044a288437b4185966e064c5ed827d10ad037e5f581810baa02dc59f8901167615642b585630ae215bc0c284dd115e261c4c4847d0562118c4cd830505ee2cf421789af166a06a405a80de8353240459d8a33186a207c33a8679187906160c080b7167e17242e785590ae230e405a81a908c626645eb8bf90dd6135c0e68177030a0d1c1bf8b4b049e2ce226bcc41167106a62ea8b3b030202dc59f8901091a2cf44c6847d0ae215ac61c80b50b92173c2ac8bf90df6215c3f38815166a2ce4112822b02ce07341278a6d09ae06a44038c2c94db024c59f8a6d1676215c4098aa3159e30d461b84c094db2ca444382cd14da12ea5aacb370a1601a45aa84ba988b285432e873b1887142c16684ba97b72cdc2888bda97d72cdc0c980430a2225da06fcb3b1672092c05480df0f361bec0f583470bea17bc1098bea9883142461fca1d007e20ba61eca230981201e40383589877013c1a34c39830215ac2b1857102b2) (ReplayFast.packedGroup 6 0x2aaa35ac46100861fa21f3c13d07cd1a4e35a8b408d1f1a3c349832a83bb07740ec8b4a98bf02245d68bfb01852f865258be11481317659a84750061077e6ad87f3166e36246c581df1ada1f5a62dcb3f133a221a62cc84f021622c262bcbd90c8f3bd477b881d1dae233a321ca890c8d18de541864280bb18dc02e8b3498ab02441124c53871a240459f4b6f9f021f3a1e5cb3f07962dbc1e64c51968216545524915922a371c6dd4c4f933224044c94b2f8022005c22e82d508e60ffa4a7c0cb0ff9252e2818b2e8edf1dbc4a745698ede252a2a3c5470ad112ae2558d8c96fb0ff46c7494f96fa253a618cb7d1ebd1eee3408ef11e1517062e18a9f08962c5c3dd459f8b3e2a7c2e08e8096ff167c73e47eb8b3e39ea340c68116fd171678785c48f03105459f86f10f0a1e043f54b71841e2dc2439c02110e503de091813d01ed2bfe54189df15fd1f2e1848329108a1f2a5e6c9010d3d21d61078874931f2cfc2d2898e963f215461840bb81762f32583c279163d043608680250206236a555c0c7160d223e4478aaa8d7b1af459d49c193822cea55dcb41159e273c55d49d991fe27624b8c30312e10f9e00683e6831b014c0c64c4d91da1ea44798062900f13544034c4b892a0e1c15f87b696b32d6459f4a3394662cea624c6c90e0221b24e1c8ff13851fce47387f2988f2cd404e8118988b22b4455832a98872b4c42f4c4183222d2a61fcb410e9a15ea61ecf0d0b8930e62908894986f00e407b4c3587ba218a619c9df16810abe157835290eb081c47b887516e12b7e3ba876890d72b7c4354c2f8932126c1944b65966a04645b2811a928f251c4a54c2b8dd21c8c125418d818e06345804c298aca2e1436081df1ad9307e2888b2d0995306659a811916ce1a1a5fdc07500f208a25f6c08b0e052fae4e68a8113892f9e77a8bd996fe3c243404a618042006459c8723013a29825ebc3f51dad2f1e5308b38975b02ac05982288113022405782288ee31dd43b84ba580aa0d725cfc021003e00643918872827f008400f813e95f32c74246899915f11e3659d878d0ff90e0674c83811d352dc63cc885511610df674d837d1d312db674c8bad1d35234e46985c296ab0fac76b4b1d920a2c72592c0d5163b0e2459f4af987122cfa36dc89d0db52aa637a8f6d1ea23d62552cb410af62ecc4594a6d8d3a1a6c3614a29966a26c43564a158e36278c520470f8e1e2a0c4f18a48941b05dc1a349db844a025411549b79b8637624aec5a5012208ba2a6ccd50a991f1e3e38b1c83b700f40ed81b692170f7445588b090e717d4552472384a21c8a36ec6dd151e1d945f187689063242c487832a905f00e4197482196760cac34d85488fc31a5c3f0481b8a0e2be240ac0e901da20142fa4811871216d439c47e1921a26b44294359967a0d6c5d283588f970b541c389b68e23240459246cf88fa26c401846a785020b6616c8b3a8ad73de47bd87b10d4d135e3e5898689970ccc5cf833085c7181c5e342398a120eda0f4c509187d06060f481ed16950546052887e827b03140638328816f05642b785710ac615ac2ac85cf0b922cec05b815109ae0604388823905c61a5c59a869b06de1a74195850907aa130436782c509aa132c2688b3f068e17d401f860704fa2cf43f085e1009e0edc569807b08be04f4375480789a60d1c5148c188e3b117c5a547118302142459d815907aa130436782c509aa2cfc1a380031452288c5158a2706a6215c3888bd501262dac2dd8a331026202c41588410c02307a0c0c36f16762f040c044d78ade15c42b185590baa02dc0a884d70e391916402881089af302c4038b3b0c8a135c1b7869d0d3608e440a44d7891a302c26b8ac314062bac50284631432285c41080b50c02206c0aa8b3690432cfc04883c88c8b208459e8c0b09ae20bc1b78b3b150627144568644905f055459b482196762cd434b80b502aa2cdc37d8bfa90372cec5198657104220b459a48158cc20caa408c831068d201e4808b3f08c202441e4473f96fa3d7238ec56f0ab202dc26b836f1676158c38e8bc10d2e1a7434d8239166a25a4195827d0fc11c760a885d50ab215c459d88570e222f543c6809101262cfc48085bb1466202c409882b142e286433c871d0c020ad439f47e1967a0dbc322c64516721d56054817c8e23203440885bb966e064c5ed418186de2cec4808b3f0cb206045f3809116e10b8e59d869b06de1a7419588970d2e2cd42b785630ab202dc11c8bc105c616ec59d42e385c622c2384c0910e8d135e56784d68d432e7c1e4465b8d3a1a6c1954659967e0b1c27445bb8d3a1a6c30344dd8122024c4ae43a982262de408a437188c626641e441cd96761a740e6415193be0542177c7790bed04f609e8b4a82a315bc2b18559167602dc1b7815117821a5c59a869d0d3608e41b7832b05c622ac45842e390ea0b5c45b427d914222c44378873116d08e634e836f0d360cac16684e910aa056461841a98a120bdc2f087e10f1d05f62028ba5080505460ac815105de0ea413e817d016e0dc41b78625167617242e785590ad6158c2b8856f047213dc3848bf90dd62b0c51987fd05da207c0d48bd516720b3404880931652222c17184dc84730dbc4408b3917f208e437544df836601a43704371966e064c13c8bda8623228421741518752)))) (q (q (q (ReplayFast.packedGroup 6 0x2cf473c8e8d1629350631c899296df3dc47ac8f851eda2dbc589473d9dd63bb456e873d0de1053e0b3814e9a6305dc20046dd8efe1b7265fcc81049909be3bf878706a5097e12f826f0ecd32461b98352988305843404c298bc20cf46514b7d806a34c2598c8c91199288e5118a27169923b647683529633234c2258abd882a3b02471c7cf11ca238c326867b15792c5e2f487b695ef3d947b68c9095c3238c33d4183865e0ccc0c18c40953f14a459648259682161c2d688b28fa7161c2c68b4a8e3f16a457084ba8d0316a456784ba8b87365c65f8c28871b0e346cb8cbf0d0117061c68cbf1b2e1702225c38d197e365c5be85c3153e112c58b871f1e091b5636a8af68ca732fc6cb86528fa3365c65f8b308f930e3465f8d9716fa1f42240c38d1b2e32fc5be8825162e2c642408a9f08961f4c3e44b95871a365c65f8b7d172923361c688cc87df365c65f8b7d07dd1b1665f8d970d8924b61c6892c8d070e343414545997e15122dfc38d197e365c5be85be919332fc6cb88c88d1b32fc6cb868c8d4732fc6cb86a2971b32fc5c646d7997e365c36b4b89997e365c5c44b85997e365c5c243e3997e0f8a360cd970d81244e6cb89128017365c0058da31b6d193636a864c8cf71b5433d4d3f871a3ae269ecd971b4134ee6cb8d9e9a730e3475d4133965a0d8c09981e30f4d34de2d4859510b934d619b806b02f21c8a5e2c71314ae2754449867e826f1b240b18137178918be59e89b50c5e228a09bc137035934ce5a085870b56160a698c04710f92e5e5a08583172e15ea697c345022d34b60ab88809a5705842ca84ba82570a2c0958c469a53059c440455188ae299a0dfcb410b0e160c0df84c2896b365c1c68cbf096a2334685855096271b544728b129a4f1afc6dc4d25821208aa691c1fb167134865678091167d25ce5a0890112e5347e452898a84cf099c5a548499092151a68ec6e90ec5346e4d88c929a332cdc0218d149a2f2d04568885c9a2b2cdc0ab8d138a3a06b2357cb3513621aba506c0b100de2832688c47909cd343e42d8ccc829f053c4404d0d8a3a0cb2621cb411202310a64dc1611935342e7418b6d1d091b5636a8b388fdf37243f74d058b262d042d485a71826217a4d3c157134d2dce59c8dbb1b8e2dca67acb3b0bde33d46824b8789862e1c25f4d0980da0d1a683c5b5199d34164148b349a071cfc7b84d019142229c1954cf999f22d0267fcb410b2a187426081590bd133e62498cf7968216d43354cf583d617ba679c461105d33c6389883c99cb11846724cef85920f52516c195145933b646087d484730d1c01f823899d70b242c984c299d30bdc5968b4b0a460d7a672c03f0671338e46788d296ef101c5bb840899c318341c483ce99bf369435f8dad136d33762ca822a998305846604cdb892616545574cc184f22c82599c4611665159665f8b3519ce04a42b2414d82b205322a6c54d197f32fc0658cc099b336bc6e18c9699af1fac7484aaf8a162aba44fc899113e0caa669c16118d119a62da83890b3218745de866899a3029c1ff4ccf892617541cb8ab69807124c62842658bc2099459647ab967e1eac601888a999b2cfc4cc86ba99971fa459a4bf78e3621b2508ca0f17ee2842664c195032617fa663c04b005e0cca599cb3f05922cca031c41f12be018a662cb37007a01240d54ca78246329a3d4ce990f523a6a661c5471bb237b2626ce99189a3a6a65eca1f167532ee0368049022910de0658463086e123265cc38706512ebe1ff8baf080132de59180f908c62ca265ac157097532ce02e80550bcd32c61e280ab07991a065be8681162e2a7c225871f1e15151e5be85468b832df42e047d596fa1f522a7cb7d0a9d24765be891c87db2df41f644b596fa12d2464cb7d119115465be85509537036454d473b967e2b4c39d406380c60d1a657c71310521d9a656c2d11111163e2c7889499572204654c5e90c39329e01e88da994b2cec38687e49947102403e83fe8f8f3a4c3e34bc58d922f12309cb411202184a650cb41121a218a64fc201073e029403f4c9d903a3b5a64dc5a5044927be28f89ef13ca12ea64cc46308ae11844c48901167d2b7e3158ade8f2335fc3c88d8091e73a644798e9a992f1afc6ec4c958b222252605c8a70c66228a505ca091816282a649c99911222642648cf811f061bd47a888d4900f3de47bd8a2b100d323e5678bc8991b202c4098b4c89171b8c2454c8b8c561dd43b34bed88c626645334be583fa07c434e8be4811302245f64c89811603ea076cb2d0fc503a607480ed065d321e1ea8509190b040426146ad8ce61ab25cfc08b173d02be05782489907048404580ee990309541278b4a98ff027460c4c7d8dd2091a5b3c28110050d6e59e835f16ce0d6a63dc809103e200a63cca5114ee2932578cf5915e131de0908bec8e3b11a438e4c7591361c42639c8a50c5931c6452847098df093412887a698db02a423a83fe96fb37ec1408df887fb2df41fe8b911ae90ff61fe8d8c972335fc6c08b911ad90e367588eaf071a241459f48079ef2201c7bd46b98b522b3c1e446b78d6e1ae41a94c6b844a04d411345558b5215544344c69812209e41128c679726088a227c44d08b2113c5a543719332118c1b881730789319628482bd065d318e44d89cd1506295c5264c61832a) (ReplayFast.packedGroup 6 0x16ac65142af8dae1f52150c2a1055d14ae4f289cd0a4b147469545179482291437789cd09cb147c695443793e61aea1fcc4d309aa0d1a146c9cd150224420d4c61b03d62ce45c980a9048903a67668edf0c8e2af477a400789ca136427684eb000e2cec074852d167a10dc3b080e90a5a2cf421b8999114a2cec2958525000e139426c84ed09d62a0c36c85371a9a29b45e8844f072e11f44d88b35019206a4146812516ae03fc05280530a5e145c19483f911111d8659b86c7133222945418d2b139a351438d865b089e26244d88d53166910de59c84d909da1f8c074852d167a229459d800709ca13ac54181fb0b6a10dc0fd8d06886f10bc59a80a9051e20245fe8d4d166e299c5f68279086e26443b08b509013014c06389708db3277c29b46c793c2223a29bc70717e90ec636386d917ed07d610189a681d32cec00384e509b213ac0fa80e8842f2c5c19441f58e26318c44d8d2b0b2a2cdc57f8aa503f62ce2074c0e9167107ce000865a806700e401940e989b213b43f18b3b0e26001c2778a830b6a2704615855114ce2fb4021846917a2085c5bd8b3d114a2e6c21b82db1322293459a80a903e6200c30d811901d22d420f9cb35167a1f8c0c882811012203c5e180d900e22d440f0828b0a66060c29b83b103ea18e416781f296f7085c615804309da13643f18b3b09de0d041b1834516f60d141a087131a821c4c3f34d41966a02a466383a89a6b02a41d44b7b81961a5c08b8b7b1669331e30d85489857085c59b4b51966a11f44d481190bea283466342179382001c2da8b3b0e26139426c84ed09d62a0c0fd821709b2270427687e306820d145a88b3b1382203438982d896a32cd405483a90c36256a10bcb3d114a35345c38bfd1a0e165401c842f190e12ec1978217166a087c21b8d629383001c2da84d909da1f8c59d84e509de2a0c615855114ce2fb4695804304f234d46158279000e07ec2da84d909da1f8c59d836906c60d144e0861b105212245a887a693832cec2768c2b14ce136400381fb0fc61c4c6a08b351382152269acb3d114a2e6c21b8a9f1a9a0b6c59a81af01b202a463b8071068e3054663c149080130ae00381fb0b6a136427687e3167613942758a83166e30ac30d8829166a02a4124825304a2178459e88a51a9a2e1c5fe81791a6a031c2fa8d6498572cdc00381fb0b6a136427687e316761c4c27284ef09d62a0c6b380cb0d2e2cd461584eb166a136446481fb09da1f8c0c8852906820da41b183450e46045c2fa8ba30b16057c3754c2b967a22946a68b8717fa05e401c887d198e015c6154d6796761c4c2a44d6585b604626a0cb3b0e261f9264ac03910f92ff629785e9156d2f4651d8a6d13112dee2fa80e981d203625a8cd610eb9270613c80cb0d2e31dc4e04a9f935222944c849c184f20d041a285e1022e039c3ae48c984fe11a464a48278dc63122297c59517f9113e4cc889b13250fde464836b11990b4622c8894841b277c576869e8413231446641bf909e2fca0d4c39708ea06fc227407788ae0cba003c007166e09e4277816117b5001e5a089df09ca13642768a830f3a2cec3838b3916c2001c42e87a113962aec2d48ac715961a045758b870412057c10681a916721c1c4ef8a8300ee1c1c06580c90a9220a459a407780ee297c44d8a4c80ef13642728b8703ee1c1c2768a830fc6115c3818b5102f21e3c50680770bea1e5c22e8b2f080a100c59a8b3d08fa0b5c34b89c1114a2f420d4c1a901961a5c59a8a9f1ac506a638384e509b213b45418c750ffa15243f1880b0c3635044528b3d068206a41a280a10fca357a003cb4113be2ce438384e509b213b4541885d0f42272c55d85a90d022e1c0af8159042e001c59c8b4113be272c38383f70e0e139426c84ed1506032c0668b7b072a15243db88890c362cf416887a717ea01aa1fbc4d909ca2d044ef84ed09de13ac54183f714be226c5264007904e2a7c26c84ed0fc6001c044852e9ac71f8c38181790be9357e1d48b349a8329344c4899515152f46477888496c32d04569885c953f297c44d8a4c8a5f22942974827819631d43f18d61104e094c69a85e1086e2cf210bcb3905021bdc10888030c362f4c0c28248800f136427687e309ca2a0c6a68b8702f21c1c4ef8a4d14ba294c59c8aeb15ca16e410b817916720da4391882701160d1c41180d3099e16841258007153d085e59e8b9b166a31dc0548d4108c62d8464c89910c72357c391821717a1357e1258bc70dd2195a6a0cb3900d634d41a380d30495001e59a80070c021602430c6011a810fde22b832f00722e1c59c8d3500d61d443f18179104e357c04585a9068e218406985b910ca091c22e8329089a0fdc4444d6181b6035c1974d5f88ae02243c7462f8e9e18ba307c6e30c1d002641580089abb2cec38387fc91c73d947ad8af71eda238a6abcae510c11f263e4867b11b220e2432c15911012136432884c9aab3a644778e9a90cf219c4264d53872e115c5124bf591262fd2471cf8711c517b61cb85ec9aa3115c4174d4f96761c1c3fe4d4d939a27126a1cd6d1a8534c60a48d309a971e6c3964aef9d0a2cf4737836b15dd350e5c68d42847f18cc11f496790aa259a5b7c73f16dd352656e83471a8f3bac20f8eec9a8b295c4498a4c991f23e46474d438d822c442e14b159d0a)) (q (ReplayFast.packedGroup 6 0xce0638032817b031464f40bb817a02ea247c163091d17463628b3881d303a42e847d599b22ce20e0c09b15062cec0e0889f138d1a3634687d49573133426785f4913f226c536869d0d36285444f4937998e044a45ac8b515b624da511c9991655271e4e389e513be2d042ca81c10bb62ce40fd85b50af9284659a8ba316ad105e59a8123082d27de04285e2938f2cec67881c0928b288c7bd457b8b2a15ea295c2810ff9020e04b808287532e243ea434597023de20f0c8a51481002657980088383026c0e08b4115da277c3d041c19676026c0e08a6d01962cdc389851d00862a0c5208b43115e22941998b3d0d2e22ac1b18341068a2cd432d86e314222ce408b85f513ee271a0e0cb37167614ac59b8b3b0a3a010c0f08457013626744c68989115e0ccc1a28363157a2a0c59c81c1135a2cd40fd87230b6a02a463e89448383115c4ce898d135a2cd423e87130a921ff430d82810752029c0fd87230a6e05842ca80c7038114ae59e88a50a56287a095c12b16691b166dd8cd88393072439145478d8a151a317cb3d10ee18ba505cba311b527c62ca8ab8913f227c0df832a91831b043fa468d8d1a1afc460443793e210da43ac8ab10e925164a28941141530360238346977f06cc5af887883bf077c69d4b839d4a34fa52bc69b188918a631486b290b321644af8ccc9497130c5c184bc93e726544d28990830306041a3451b966a02a40fa805d0a351ee6331896516b1146e59e83ff0d320b5c1cd86050bcd116628d858d08b20a1444a422f845e2cd2344ca57139a29222a0ca4b0fa9134e7bc8f7b0d12135426987b882e305c459a41f59a6a2cd20c5c18b03e914ee23a80de80cb01942a0417181520a3c1d4416f8a7605c40b74959992e2ce236acbd918623dc436a89591eb23d4437a89f2977722941a54b6d8f7a1efc4434b6398623dc2525cd1d1181271e0ae84d5097312fc5dd84b891e739bc59e8e8506d60822476ce991d3623cc47649bf9a7e2db45df47619d1a08023afcb390d7e37622efc0cb0a91176e4cc889b131117667758eed0baf106c2118b4a8a732cdc0218d128a5b147c5c345179be2153a031c42500c512860b08cdc87af079c0d5434d9b1234ea0f0c1e1065d0d2e5228c0d14810cf61eb82468677027c2128400866b17646c0424d873e3342100cea31a7d026e100809b1682277c4d3420181362d044ef8b3b19e20802117c28f0911080604d8b3d15062cdc0218b4113be2ce45b082790a3a080438c8a41115e0ccc55e836312e6217439185a902c212e411181ab021e022c2f04201966e09e40b081ac83c30cec19641dd83f616d433e41d99332196c246409b81362cec59b852b143e229404d41c986ea32020d2c7d70d81068e0ff82010651026e04d8b3b166e2a0c44d87130a2d060e03c80b302f904ce23e843d1321026e59b8a830a56069438c8183166e069438c809b0a562cec5418a49167a2cdc021851f06660d0413c8133166e010c28f8279034600ac38c819b167207ec0ec41a382c206aa099c1a3167a010c28f833306c6232455e871904f2066c59c81fb0b6a1c8c0e481e103b204cc6b0858b045d068e0d581550bd2068c2da8b3883b32cf4021851f06660d8c55e827916721c8c1978341068a23240ec8bb30382162c09981e10391076659e851f06660cf459c85b517622cd434b87e6839331bc06087a6838308bc07387e5022d069659d8b370a562a0c38981830e262cdc2958043167a09e45418a490a3e036419985e1067a06943898b3d15562cd43f241a592ee0d042f48ca30b6a2ce20c1c8af1481026e59b852b00862a0c0ea809b0e32290452488af0a3e01dc197833308d206442eb85df0a72072429a409b83aa2cdc2958043167a2cec13c8a83034a149c0c181dd115e0d2c19d834d1496147c3af8977035e271c19685e90c320764234845f1696026c0e08761083a2d8a0eecb3d03aa2cec0d2818303ba147c59d8a83166e14ac3898a4883bb2cdc0218977035e0cbc19985e908d2117c19e8363068207064cf852d03b9060e6918b3d05f22cec0d28b69166e26fc58080cb066a2f440ea80430942147c0d7832f038206f40ec899f08d2060c136824c89432cec59b852b15061c4c52441a583aa2cdc295804315061c4c5a18a410a3e22bc0d78077065e069423485350942176c2eb433588fa0d044c6846306690bc61b182f0851b224c1464d67972609126b2cb3903ee05ac4164b8187f23dea114c227170208a26a0c6c11b5d27be4f78a449a3b1b043fd47a58c1a1e9265ec0d3048d20e67758eed15ba018a33dc8390cf5191e2da8646919b231462688cc8f5f39e4746406392ca018a11ec23d0f5d30ae16b8882985334741234bfd9d1a3b7c5fbcea31a7e3b2a119c233046a0ffa58acb151a7d10ae4b2842a941b0d74506840097a32cf4169836306b92e766bf8d8103de0dcc13747a58812101416987a496f737b42a34b63868e17841784b178d8236bc6e14083810621fa589c40919462e7257fc2d507fd2bbe391822e8347068c0ad8c2906652af60208369066527ce7c288df1625270628f8a488cfb27944ef867c934f229465e49718b422d2a030c05d00c1244616a888881372d1c04d84068ec316ac0e184088daf2bbc69f4335866e2d8c19a4647985e2ada29bc59502c2147461784ba8a5b) (ReplayFast.packedGroup 6 0x5841604df385863382627c891189d37c606c828110ad369e4808da716811ad6140880d0d6a2cda6f7c5b5176130466088a428f6f12743db4ded9506292236acb811dc63be44978c3d0ede3b2c76f8ef50da901d6055807508091a864f28a8317c10f1e59f86a1078d37ae37482429bd3007c00c809f0c1a10126f3cb3d1352229443b88a29bc7104c04f81210185267e59b850b02c2267c0c78bbe9bc30b241e74ddf8a3e297c0d945d18a9a239c6ba834d0ba137665a0890110b91e7e05680a90f3d375e10289f69bab024c0438b5881332ce43cb872301310ea66dd83a8928b25147bc4bbf977e2cda6e9c0851809373659a8ce702522e326c5c8451b151d0659b86fb0caa1d02428c87110a107be0f7884b166d372e08880d30489372659c8169105937162dc8b3901521e6a3cecb41121a1e72650cb4115da32826e0cc53081e13a26dfc60d09d104260608109048929f653e8b3691c7254c39f88e2961f2cdc13c8b0e954f2a8c55386a49b7b024413c86b49b6f12344c88d259142196a351ccd5166a339c09486a28f77056c69281b68ebf07ec59c46c19cde15344738d75069a1f5c360875f16f61a8c73b87ba9b6b28b428884fe9b572d044808d929b532ce46d48b351b562fa402d8d3c9b57032c6d48b3500b608bc59c4da98e0e1f92511c8911445141e69a8c5e85a3141c2e6827f05a130160b08c049b1f2d043038d8e9b4f24144808d709b470564375458193321b6c2c04da191e6233a6cfc36f0bd1238e7b888e29b3b034c05f84b8990b321425d4d9b824a049c2fa815f097612f4267881a8107020c1944d8d91ea31ba213c427079d070e26781c5038613342fa8d8d068d020e0d1813d010521f6063887c860f0e541834d9786c6365a286c5c90a19366659c81fb0b5a0954124426386c60da41314b6f8b32024423085e5079d1eee3b088f31d96233c76f8ef50b8a1eec5b7409981322f1a134cc610651098e13482629b2f0b4c1af44838b66120c2734d878502361a3a0cc8d0e8115ee0d1857a9b2b2cb428183369a9b31146a64d118b6e34426c9cb411b232b4c42f4c5f8e46317c1a34d8f95da1e820a6c1f70299363604580c29b170ca43cb814c9b13094412982389b0f319c5ea4b678c362d9a6c2ca531499060e0c1834684b3096459647c3911a1f0c35d4d39833234e24fcc86d13f2058c2604d83901a2f52136c31d06422c8a134c26d04d20d1a6bec999113626426bdc69d0d36196c0858c45116135e659a805b051e34f2248c1270921099e1c0826681f3022c07c4c5f8116317a6bbc8a517d516c62d88b4a9ae701741ac4d7183f616d430e4d6f87a20f4c1aa40f1850203c24dbc80d0ff905b60a3816d0e9123266d689b716f5143628688c89ad71fcc425834c9ad307ec2ca814d195316d46544d6193321b6c0994d3f82be1bac08884c098ff2cd40908c7e9a6b094469a4073827a0ca403f8073175217d43814d3d966a11ec0fa405180a234ee1b483589a73065c1944d3582be1baa5e9c80d17a534be4f3888e90bf217c609885c9a4f2cd40908c469a472cd40648b35051e02a423a869897a71ff45e988029a2737642a74d0793ca290231ec05d0c79159666a856496333a9c49645bf8b7e2c623f6c7ed1cdd33f642d8d2a89cb0d2c5208a4513ca13924f7c9ef148118163028b3c99f72cdc13c8bda99d3260c2a44307860e244266ec2ff1aa52a5e10c86f08ec32cf4742836b0ec11e162fe87850e1529f613c8a7c94532a5c5144bfd9cee2ff2168c5a105a115862b0854299b3226c5224cd1813e046a343c5f50d0d327e2da85e90b09216642c87b906a518163028c9e969316a45698b9684cf099c676441f872e107a4dacb3d10ee26d45a445479b76151a666c63505211ab6414870d145e1a3c356441f88ea037a0c0c41f0301331e77a85c4997b2dfc7484cab88be32022f1c2050bc5327e31585e68b1f0a142c74a958bd20542523c74d042d001e00381c08b2328bc54a441b8b22106a4e9c5990712193a06fc5b501bd259e4d48be50dca25a44b3832a8efb1a7434d865b13a621545f9455185fe15423bdc0cb0d2e31dc59a45bd948e2ce22a5c54b0b7909362da824c8d6f33f435b8cfa8c531dec3be8b4c84bf2cd412f8628992f01743b4458b87c61f5a299cea71701106e2c58ba28303109420d818086830d04697416f82de14ca62bc8d118ad31f659c8c7d0e4632f41a34c7d82f60b4c2004c0b8a7e302a637c9a919253166027807a8ebf36946d687f50ebd302e4e1865a979f3b9477c4b6588ea02a45b246a39b4a1a8c6768d2707510a9e4cc8ccd179e2232138c9ad0d2e2632132c1e3054d0726640837b0391098e13282631659099e6e78dd104e2099a19ac3351afd017e02e82d700bd0f9e009801507cd247644b821518b1242e103820f12150ec64f183b08b3f24742cf43ed87da167a490c91d12412f261f689208ac319342b0454b8c9a152a496cd3912592e2669c8ed0970334e476744ab895634f21fec3fd1a79153e6f9854e96e3362c69d45b98b722ce25a8c9b116a12d0e6748b3c95e732ac5a0464783f6191a52ac90d17911ee63dc8b3e90b3216459f46d995021b624b3c8f712cd19a63348b40938f07ec683489f98162cf2439c69714a91b161038b708b97007c439418b8936062a22cc5cb08b1))) (q (q (ReplayFast.packedGroup 6 0x1a640e283c681030ca404084fb177e2f6c0878281068e200c30d811c878f11bc5a543bb859201d2190c69d0d360b8e303832b0c4a1982155c147116d09a60468b5a8303175404b8b3d1352243459d81810baa025c59e890d1676010c2888be500ea0b3411482c505922cfc56982e306da1a6c51680a483032cd43f283110c6a1ab204bcb3b0302025c59f82290ade15642b88df9012a003c05b8505011a0f1a0c0cb350e261f92069c09d0485029642b828117f22b4c68c8273027a17d43328c211535025e04b890d0419025e0c085630ade01d404b80a501a62b4c2b88c17183a051c0be826901962ce415582f713322404166896306420cfc23d82290ade15c42e485cf1abe046c13e828b024e02dc04a81510126039c445842312950aae04b890115a6158c03a82cd014a15bc0698c1d02fa2ce411486bb0e76109404980b70bc60252134cb3b0e2611ec2a482aa83032cec38987e481a72cec59a87130fc9029e2118180814b025c59d85d50ade158c03a83b502fa02b445e83bb120208a460e8b39166a029c34b8873194a28b42c08511008605f40508df1076d025e114856f0ac615c459f80a508f637e46f48096814b2cec59a87130fc9025e05b8095861209a203ac075167a02540528097167d029604a846300ea2cf42b78559012e0f3420980b7012a118c03a8b3d167608a42b78559078a021c184832918c22cd438987e4812f0bdc5f6409580ea2cf42b785590ac615c404a8901121a245c59f8097166a11ec6f480b709d237e418480d2812f025448b891916e9025604a8b35167620a405285d51312025459a8a3f0765025605285d5131a262404a86ab147e0eca04ac4110baa01d459e80a50ff2318404b8989131a08a409e836f15a211f403a8b3d167608a404a889b160a3114600894307cd104603a8b3d014a1fe46308b3b045215bc38985491672186c63f80b71bae0ca21f3c8bd167d025659a8b3b0ade158c2b8809502fa1e6c3898549055737f430d8d5f0492013c0598346812f025c5de85d500ea2cf405289890ff21564525850b0976040465a898d167608a42b785630ae20aac1148075167a318404a42ab98c204f4194836d07ce21fc2088b3f01261aac56982ab07d20eca208c08108fa0f9c43f8b3f01262b4c4438a3b158624e43cd8ab4812f2cd459d87130fc9020604b8080814b01d459e82290ab22cec5de8697166a1a4463080a5065232c459d8697166a01d459e869118c208a40528329016e0dbc32d869b0d3a1044668856f0ac6175442a8c451216264409982d7127e328a668c2290ade156459f850509d132c62858cb4814b2cec34b8b35019615bc2b880a500fd2ad661d89668d2301d417b8b3c88232b444b48ac2812b027c0528d1a80eb175420888af167632c459f8901085e2cd42b785590ac615c40218ab506de02dc6b0809f19a2118c03a861b17c60924348809499a3175459f89011676302c2464ab5915e2cec59f8901085e2cd405e85fa92cf2ad459a427d966a048466840759676259c480842f166a048446e827d01aa0a1c23e807501dd09f6090890101961a6c32d8b5b12d22154055827c9ac3055c1ea4cb1882222bc2ea856f0ab215c459d84611962023420983ce996302dc2fd8087078a24042178df9166931be05283e6978b021c5ad4411978a10446004bc5977a149459d85d5167e24045f68c0b0919282e052887e8d232cec34e869b12d21a5c59a89010ade158c1b780b70cb602cc42a827c882317544488b3b0d2210bc59a82290ade15642b18571177a31bc10a820f141634bc0ca8891085e2cd40638b7d09d22f142084a0b941637e4282832909d202dc6b08de898df17544488b3b0d2210bc59a856f0ab2034c2748bed18de04cc06f8b38941715bc2ac85d51b1a11841e28cb11bed14162b88df90826346a208ca4b0a1612ec080860c81a708a42b88df9145a2cec2ac85630b92173c5de8413082202dc09e832906c200dc5be860d01a61a6c42b82730502141450540d3967628bc06946918baa2cec114856f0ab2158c2b885c90b9e2ef4480891712322cfc2748691145e104c2088b35016e37e409e8a2d06520d8401b8b7d0c1a034e06981eb12b6200c14088db01b214145d140d38dd2034c3668a4a9bfb152459c861b03d602a406882489bf72664637813313b937e605283e69bef021c68dc0b706511a464d8869116e9172e4d2898a84b7172c12d826116951b3619589690d9a16425bacb75167508a61148b3f0122346a6e2c6e30db5346e1148b3f0ade156468d82bf167d346e23083c496eb28bc3f24229857a08a2509c81f10561c2a224cb3b10ae09cc5e18645012a28bc224865d015a1eac212893d080509ce42b8bf90502036204ac5490a56186c3f38b39166a02843f48095049108ae139822a93bb2cd459c80a9051e372434c485b8dc61642114c56f0ab2158c2b88b3b0b92173c2ea8bbd0452005c00a85fb0a2237d448080010f6e32b459e89cf167209e45f687e30086123434e86970cb61a6c3bd8b350152216c1bf81c91426164429f844490b72ce439183471426092c0ad80c10a7a06aa26ec2790e46317c0ad86ea845315646fa8acf0baa2404000856f0ae22cec4cc885b191e1edc59e8d1b112207642468b3502662774065827909ba2b0c5ba8dc516721c8c29f82289beb) (ReplayFast.packedGroup 6 0x3dc05b80a708c2025c2ac8bbd02660db42fd80ba8267025c30380f7016e11840398b370ab215c459d8705039a1ff41408ba90fd2072401f8ce081ef023420984610ade15646f040bb8a12273c60740a7814e15c46fc40a7814e05640cb8571177a220405d40a7812215bc2ac85630ae2029c07b8b3d06122ce409981810baa2cec3f080f7167a35e459c418197621d5416a84131a7204f40c0413396720a3c39a40f78baa022459d8891085e15bc2ac85630ae22ce4147882d1b9202a40e78d5f08fa04cc429837101961a1a053c5d500e62cdc0448b3b0ade158c2b88da90276029c59e80cb0d2e25ec6fd40a79b52324c59e40a59dee2f6204bc0a7167a09cc59a8073166e025c2ac816319de1b4c2b88091088a31ac59c85cf0b92098c2b88c6f01222ef412a825304a202dc0e480a501ed029e1398b35167615c42ac8073166e025c0b18cef0da61b2c044856f0baa17242e78bbd0122089c6358b3904a6020405b825104a6095401a81c90bc611841e785fb01ee000444481d90296029c3ed4273812e058c13942299a0210ba04bc09704522cd4139c073166e15642b88b3b0df60b640488d82827736a44cc813a8453025c0398b370ab2158c2b880910452089c59c80a9035908a623085590ade08a40598de0845315c4637856f0b92173c5de80b70bf62ce4127825104aa020407b8011057622245b7814b0e46142467241c985760b0c09e83470bea2fba07bc5fb08c204f41948c370072049c2fa850305860ce201ac461078a0aec2f183c9078a0ca40b98347006a03da0e2c463091906b64ad861b049106066fc832916fa18341a382ab09d105261648c86826b019c0178114812f025c2b780910ab2118416483c4823b006403e872c814f00fc3914097812e02242b785590ac615c459d85d5177a029c103811d0622228459a8c6f10e22474458885512461184316813302b214246f48148823b01cc59b856f0ab2158c2b88b3b0b92173c59e86fb0fca2cd408e8281101a02445d4813500e62cdc59d86fb0baa1f94103820f042a02242b78563123a0b5c4cc86db13222cd459e8941182d04d609a813d0bbe02dc05a861b17f6090a09ac2f708c231dc3818757024e049416184271b2904760398b3716761bec3f2894f1006186c59c8c7f016e2cd42b88c6f0652015424440a780e62cdc08e8a331676060408e88570502025c2b78571026a04f4053808702a1029e04b83290122029a0c0c829166905262fd8c0e826f2b9c306413580e62cdc08e8a330c3615642b18571167602dc05a86fb0ffa20345fd8242823b01cc59b8b3b0d2e1a6c32d8a2110da1ba41b78b35012e158c2b880bd0652047414082111732200a08ec091166a029e23080390fd1025e04b8073166e28cc0008b3b0d3a1a6c32d800110b5025e15f8017002200545de80a7177a17542b885630ab215bc0398089012e186c59b82bf002e004408e8b3b0ae2158c30d80010d2e196c3fb8b3510da1ba459c80a90485047617e848d1112118c4cc8bab007e142419b814917f22ce469a8b6f0e5a01f415940a7842e2cf2052c0170022005410b4097857e15bc2ac809108c20f12044c073166e15bc2ac85630ae22cec4808ab3122e246459f8b75166a0224406809117aa058c04b880d167e02445ea81631bf207ac37480b50b220d8419482bf08c20f1204bca3311ba216c5e040898112245c48c8b75166a2cec0398b371442240459f8ab30ab2158c2b888030ffa07ac5e086e90c2a21b40b18c54811315c44868901167e2cec0398b37122e24645108b75166a37e4559856f0ab2158c2e78bbd0502200c3fe894f0c3607ac5e08b390dd20dbc054886d0d2a09240b180d1026a094c12a8089068e17d434c807508de011c40d8329057e12ea044c901167e0b1c6e040759006253c30d80fe80e701d42ac8571180a01d40398cdb177a142c6958175045215642b88d3f01160d1c0428a2d0452006405b8097060600d40b0850b167609e453e81b700921bec0444097810a0ca2044c87d166a1f92038c0710dc10206128825303920ddc1bf834680e7025c114807300ea15642b880b701163022039c073017a17ea039c073017a28b2039c097045204f405285d50102010c28880730ae201d42ac82790f7602241a3880508c6305404b8dbd167e24042b78033167a229463982db01be2ce2052c0bd065101ce03a8279012e08a42b785590ae2006400e80b700e604f40ca830316f9025e59a8b3b0e261f92040c0750ab215c4040857100ea09e457a40818e8e024c60240758302025c59e8075059a2cec114856f0ac615c42ea85c90b9e0eec59f890115a602042468463133214440218a8f10ae029459d85d507762cfc4808097167a2e6c08e8b34814b06b459d885705020b340218511167e2b4c48087e90126222c09b8b3b10ae0b340218b3f120209cc5e180a7116e051c05241ad966a20a44d88635085e0c4451e88af04e62f0c19884490dba0e0c6154137945a13dc38a80c5100a37f42fa876c823b01d40c78809017a26cc59c408196761a5c59a83bb167e1a7434d8b390152181c03a82cd012e2cf4190836f042a032c114856f0ab215c45de8c0b0e1a19dc42d81630a1613040ba808102c6060459a8b39015215bc2b185710b92173c0ca8037177e06b409b810f03760a04401861b0492)) (q (ReplayFast.packedGroup 6 0x288a29ecd71168101460288b3c88cb11942c74009951a00220dfc8f7037d083647c820c8a6b343c59f4505950614d2281cac1168105fe1c9817e89ef1c342fc44d7811a378a265c39d0f6d053624b814c861b0c345484449920e34ba220c1f913ed0c3e1878c60884f081c48e4425922e242a211cd6b03bd104e00e801903dd1046021897687cf2a046a243e5967e103c1e58147080d0f6e3068b76854f03f42eb8273854e2cfa0d9c4c104e606ca1e7cc7b16750c0617f88af08820bd459d8b3d143e0c0422382fb15121c4c37789df13750dde59a80a918b901060208376879b275468b43c79bde2cd21ddcb3b101a1ff21c1cb3b0e0e26da1bfc9b716750dde1b48a1c86e32a0c52443119a8602ea184c2c50f1d0b1e59e835d16d20d7a161c85f16810ace2d282bf1be90aae0b085a518ce326a139c06915f9098e59f82c9131d089e2e68894842f2cf4540862e8423144426541e193be05da0e7c697136203520e6ca8114da07820e4cb3704f2058453e8b8b0355070e6088a44811f023c20983c8834b29640218b36832f032c37c4181959e37620bfc0870bc505de54088a517c1054600b80110bd216d41ff413b967a11f43a48b6906b904ce23e8475131503de1a6884b03bd034e38a8b3a817735b459b8d591096069205bc707166d02ae4e68dec80e72cd4093846f023100d60398b37167600d459a86fb0fc9022659c8097003e317a03aca8313be140201acb3b00e62cdc37d85590ae201d44ad8803050200d400c801f0042317c59c4035967601cc59b86fb00ea200c140895b0bbe02f43f28035167a15bc2ac85630ae22ef405b80ab011202ec00d8507167102ee59e847b068e17d40278c1d023502ae1408b3908f602a420b840b05a6141a04bcb390e460d1c37580bf0495022659e830908f60b4c0b98177174a085a03acb3b00e62cdc37d80bd006a2cf423d87e50ade158c2b88bbd0c362ce405481f50492013c02a825304a20d1c05b82d3042e05cc205403580e62cdc2b785590ae201d45fc8089167e215c140809116721f345d480b7006902262ea8b3b00e62cdc03a8bf9017a0224246899908c61bec2ac85630ae217242e78a330dee186c59c87cd015202dc12485fb010207a203acb3b183a025c04485d500e62cdc37d80750bf2196c69789c30a122ef42ac8321059a321c000869b1a021a5c065856f0ac602ec05e852f0bf60ca43c7846305b618b4055407d8bf6358a03ac09716761a7434d860700e62cdc37d8559177a058c06986cb0dc60f545d089f9167615c42ac8073166e01f404b816301a61b2436583d5019605d422281110bea09b40a886e306de1a5c37d80bb017a0d1c194803f008e01ec03a87790fe211aa069c65b163e0c8204bcb3b0d3a1a6c3038097167d030e46a88d88177008400f80191676032c0398b370df6158c2b88c7705021e9c30d880281571e6c6068966814f17445bd409f87ba297c321407d977a17542e785c90ae2158c2ac856f00e62cdc04480a7167e01f459d8da9167a202405d80ab01262ce42f183290186027c5f4873514c212344928a55116e05040e440c38156024c5de8073101215bc2ac85630ae22ce42f180bb0652000459d8b370cb60dbc061853d0dd220b2061cb390bc617ec404832916761a5c0658509057a130c4448c8702ca17d459c828f14c20d1c02680fe81772ce414785630ae202dc0b580d2815701f42ea8b3b014e2cfc5de8073166e02242b785590ac615c42e485cf01560bf406180a7167e2b3c2ea874700e62cdc05582fd00fa2cec5de8da9167a02242b785630ae2173c05d8be9091a118c07b8837015a2ce45308d990e6a2f1c1278a55116e10140a0846f0a060aca07bc5d5011201cc59b8b3b1b522cf405580bb146601f42b780f703fa2f9426b847d01be2ce207bc00106561d6c29e40c382a2142415e815f098622240b28d9b013e032c34b8b3914c20a3c1a3804d01fd027e59d8da9167a0af428484c305fa22240b28d9b02a204ec24681810fc6118c3c7806b011603dc108809f018503de0da8b3d17f62afc0e18b4b02fe31c420240bb80021a7434d865b12d21b2c42d40ab8156158c2b88a60815702dc40480bd065101f6404807d015602dc07b82bd177a15bc2ea8b3b00e62cdc6d48b3d0112158c2b8813308c6123405d413396762ef42b785630ae202ec03e85d51676029c59f8bbd00e62cdc5b5856f05fa22240a580ab0112158c2b88be9027604cc17e80d718c904ce39a8795068d03de042832881770bf405d407d8baa2cec0538b3f177a01cc59b8da9167a02242b785590ac615c407b8be902761234231813300fa06040cb82bd039a0bf45d680dd18c907360e48734832f2cec6d48b3d091a118c5f481cd02e629840cb41cd85fa2cec6d48b3d091a118c5f488890296065c530407d9012158c2b88329016e02cc03e8bc683932ef42b782fd0baa02240398b371676029c59f8da9167a1234231813b0a120aca0cbc7350bea2f720c0c001167620340e68ad30dbe0cac32e88bd0302058c3698150830302b42f98bc682a30af41ea4133818a054207bc5710ade2ef459d80cb02a220242b180f7016601f45e340f7816e0ca42fd80bb8d2e032c15e888907b60f944ee40a78ade156459d8bbd012e029c34e869b12d211840488149156218346f040a78122) (ReplayFast.packedGroup 6 0x20dc5e8827d10061dac1a3828107ad1d8641685e9010a282a387cb3501522ebc16b83cf167a190431c88848a6f0c3c29b46d798ca0ca236ac16301261ef45ea44c5806a364a1d0c9010741114e642815f08a6044426246c98d2e1b22366cb3f071236fa066c0cd1789194e3b089bf0401160e01a881089732d041cb85d50b0512be025806f022d10de58e841b98a62d020c8c017001e004c5a0874d136d02fe6dd8b390d7e153447383fd0016246c34b8ce719aa2cd4094854501ee36cc5b98b3d0ca61f542a7859f16d235e438980cb08f6105c05e80a90d361a740fd85b51dae3a147c68a2914da23e454189c119e208541b7870f0dc622bc4c2896f12fe39bc5358f0106d61fac02a8e911abe045c41b827d17a23a9c14984af0ed6379463e83470e4624b41358b7b049620e436b8f65017e064416b8a0f0836018c25c8437076a33ca25cc21503f612e42ca8d35059a0b243e1862e883705f41c48ec10daa3eec2b984f70aba27d42604191868e2ce40fd8723049602fc7b28b3d18fa3b5c5d88baf06aa0d7476081910daa106c7dd80970ae61b342604b8391ea2a7a08ec697166a2ce43bd8b9f023a0a0430d86fb100523161008b831a1623125d2c1fb16712e661878ab0971f07ec59c45a388d20a1461c4263967e1184131453788f629aa229c5a915a23484111427b802a0af429b42278b4609ec229822697172d043098c1318852e16065854896ef29cc5288a4c96df2cd423a811884af095c59c4b699d0a2cf41b5892a96670b141a34b058b2a14f2273c29309cd2bfe0ad87cc95fb02143ae4af58246221e01e80fa8f5b2cfc3d68887059a3102573c12119112016021851108ae0bfc4024ac5881e05cc04d8b3e958314a45a14a4b94962cea55fc01d1be52ae66b6884b147d18765b985168ac716e42b188628aff15fc5de861c8917122c1714ab588fa26c46af431186221fea3d2c5b50f4901e659c80a100f209223d2c3890f491e0e3c1876a95671c4c5418a4c956329844dc46539af2194a54dc71318c5194e6738b350252194a44fcb3d10ee2a3c44f49298a3a1c1c59b4927924e24a46858e9095232cf431a8a8f0e1a28bc546cb3d136221c468088a294d70ca42f48afe94c311ec05482d502a11f5e2a687d6911b0b344464a55872e31b24e0ca830e262702525c7130fc925664ac8b7a8813051c0b98408947f35d41a64403828e100a51dc9e515062932514cc450d8623e2444c2fd111117b62ea85ec94472f7c59d4a1f860228924fcc30319e527de56889cf0ce51e6607988050f3127765e38c288e13024c38449d193be33c2122c61b048926de5a085d5137217b24daca89114a29124d9ca891775262e6e38ddc80f301e4059840493032ebc59f4791967a0d7454186ca8f1335fc6c087830f122d323c5c7910f1525ee3a689d287b70e141ed42af9b4a1afc15749699336265432a494f88c22cfc231890113190f162d48d210789252e33a8b4d158a2b0a324ca590c91250e52c866c928311e45a5429186e60a442f08d72927f147c3db46cb915e0bdc1a546738b7216d443445df966a26b44148b3d136a28a431a88a7114219cc2ef86cb06551bbe3778b4092732a0c6a64925914a287a491c98b180e262248ec9e51941244606081b68aab16e42aa490b914a1bda483cb3702c214e247cc7131506290247bc5a90b2a0b0a3f0ca5f0fc104e628f85091491023609c808d01dd2366230804313010c1e15f83068c1f278c30742b9857232b245bc8a5039d054e0a98d28916302b40548b3510521a5c514442f85ee10bc59e4895912a2cea217c8af05fe10ba44ac7130fc922064808aba90ff10d42318db690bf2cec38987e490b70af46fa4269804209a242ac0c90196261a428c159002e068c2ca89da907f2ccc59f48379052186c2448b38905b30bc19485e90ff30af4488441188222cda3fbc10b03b11fc62d485a50b2a2cfc48082c28c3f07c436d861e837f27840df47e191361eea3e8c05d00aa1a521e1c10f1a1103ae07580e307851f360fd86ea8f771c1c0e146858a122a0c342478b8f1632440f746ff8dfe1ede4ef8a8314911e665db883f14391e5655c8ba28d0b147428f8685166d1df63cc89c48edb2a246454403881e100a3adc60719411cee54487991a890c4e17f8db4831b0c4c0c64137826e0f2239ac329108a34b2382c1d702ba06da160c2bf058119fe452867e8e072a0c22d47018a3e14240e146f981922c8a37bc9df15022902047cb3f070a023a121cd6704851bbe57688628dc32f6420a8ef48dbf15d4431461f8e0a187a055c71301551b7637f80aa8da70b3467e46cb8c6a2a3c30846c99362313a134c5f504d20d1a35bcca50c4900ee181803a8d6316d44e58625168116c613c8af48b5716ac2d843118a9a0c422e1c7d10b862cda356cc5b059a0cba355c237044204a435b8b348b031afc59c43c7842a083c213888f0b020b5c1e38b3c8d2b1ac459e4691806a1ce2255c4ab1afe0ff42148d5b1ab22e3c6c046878a3e29aa332c70113f1026600a8098813f224c04f462f83fa216a316cd691681185647a877c82df2a0c0b745d1970a1742053cb85014d15ee2bd8b408c0b087430245f399522d022efc6ad1669085e0f88216811f023c59f411d804204722c7c9d110a115c66cb8b3c8adf2f4c59d455991ea))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc1948163088a094c2fd83d5058a1c8c0238b7d00f628b459b421b82f21f8a0ebc0350b2a124c2c241bb945a1cd20d6c0bb07122ce42da81fb0d2105a622a8a1e8177022459e89df1249022634b8b39019606b40b481bb01962ce40d681690d3a1a6c303803500ae2f340eb808901962ce40d6816905ee00d401180211aa602ec64741d7967207ec23d84170b6a124c2ca815103ae025a0ddcb3f07122ce42da81fb0d2102ee24980bd08f614242f082c50fc614bc6c6882d0fa22f42044c0cb167206b40b480cb00ae1a7434d847b1672105c30385b5017615cc62983890aba15dc5618b3f159e2b4c69a81bb1982309404440bb806a2ce405d8b3f12022b0c2d484930c9d05a64ef88f9048222bc6788a830e26292402b80cb0d3628a4455897f0c5e1b8c561816905ca27ec39282cf053e1a1c59b8a6f11b20a6459f8bcd091d075e23d8b390b6a094c50d827d0dd6015405a85e8837711ec59c80a90b6a0d1c63e81890a12130a044cb39004231fc5b3808881772ce405485b508f61e6c20b8a6102fe37a40dd8575093e156c04a80bb012d06ee01a89d2835b2cd402d822e832f03440f5418985a605cc20041698ed61da402e8836817702ec59b40bf89262cdc0038cb10bf636d205dcb3512b606b430d81eb01a21a6203ec39f00fa17a203fc2cd166a02a41ff82d70f3610142fd807f0b1e22e46438cb312cd01fe01c8b35015227e43f1832f167e118c23489c31322321c2618b51008e06d41458293168d01f62fd882e80af015c34d869d14522ce40fd85b9006a01f42498ab680fb143434b8b351672015c065865b017607ec05485b907122cfc03e807f13862cdc59e880d08f6105c38982f7100606b430d824f04aa1c8c03982d3158215c203ecaed07122cfc2ae857300fa02fc06586970d3a1a6c02b865b01762ce40fd8aed166a02a45568aa3182616e444b81690ae60e242ae8b3f1332112442784271322242435d8b3d05ae11f43e087c50676105c389840118fa018c30b807f155d01f634b8b351672015c065865b017a02ec0fd85b900fa14240008b39166a02a406582d710e2062459e407d884a14241668b1f170e3214297821b043e01f20c4c47b082e1c4c17b8401182a1cb4391861b048e06b44018b37050228b40b0877b09bd05a601a80bf00ae196c59c81fb155a304c57685b9078e1ce459f40bf8d3a1a6c59c8057138e28a205dc0bb00ae2ce434d869d138e28a205dc0bf166e01d459c86bf1b761a5c67383e311ce0ff46d28db11b8e3774005891b017e35642118cdf0a9e167c59b816901761fec4248b7f124e2cd4094884b1ada33541578e790f8e24b434e80570d3628a45768de507de00d478081fb01523b5c2dc80cb1cde047432984b5171203a47718bd91266258461e876f1862062405f8b370d2e2ce434e80570d3628a40fd85b9023a032c6928321059a165469a8b35167202f401a81fb155a304c6bb88f7108e124c2978c9f170e17ec01c87e3065e05e416d804683132cf4742847b06d6105c2df8c7d1eca3d6c57b8f791ee225547c287cf0b2e2a0c6a6854b1ea2030e061867a82d31a5c59a80bd1672015c2dc8d791aca2cf432d8001065220240f040bf84f22ce40fd8697166a2ab4551804300fe23dc0b08d35017e032c1ea82cd058a17d465b40bf80ae1a6c34e8a2880ff1a5c59a8aed017a015c59c80a90b7201fc288865b0d36065c0008b3f145a270c59e853708222a0c6a6407f80ae2bb432d8197167e270c05f405786de08541058697166a2bb459c8c1301961c6c02b8b3700fe06240658b3915da1a5c59a8057166e304c2dc8aad0e360dbc0548aeb15ca00d4249816916722cd403f836f0bf505a60dd81d70aba15dc1cb85e90cee34d4371886d088a094c14781690dc62a3c32b88a50cfe27cc545428f967a11ec02a804702360b4c50641d7967216e40a841bb892600d459c89d3167d06260e68b3d14c20ca431787b700aa1cbc41b880282df05d425d4047966a0d1c2fa8047022d01ee12a824f04a6124c237847f1036199425d80390a1a0b145a58081068e17d40dd804700f505a64048b3482a307ec55b407f815208141cf807e80af1a5c1b78b39166a0f5c02b817f0bf62cd45768b39006a0e242dc873917322cf45408c13155a1c6c4528a4d1a0a334c5758ae511b22ddc52d870f08fa11d44c88997079e19d202bcb3f019616e45768aad0d2e1c6c1b7821504162ce459a80a91826124c285805701961a5c59c8b35015208141cf807e80af015c59a8151101217a20a8cb391af22cf459a828f015222940a881d702d2372c0ae8251031105466bc8b3d166a0a3c0548d230d3211f416d8c931012010c2fd86d680af18bc3718a8302a2082c60982150c5e058c3718b39166a00d41b785b90aba0e742bb85e9145a025421f8b3d0976130433f81750e6617ec5df8b7d09fe2c040dd810f00ae0d1c2fa861b03d6311c23f816e82a314dc59e88a502a2293430d880308d60ba415282cf0cea271c4f9415182c6142c2498b39166a02a44528a4d13fa1ccc0a88195161d0546194815108fa11d46498991133a17ec15e8a6682a3054434c81411b9612fa1ebc0cb0d2e1c6c1b7821504162cd459c8c13039a2cf46bc847b082e18bc47c87b70dc62a0c0b18733115e2e3c28f8761166a2cf423d8055006e) (q (ReplayFast.packedGroup 6 0x34f41b382a11eca04941a282930506254c2ec86c085c7034c0158029167620dc0ca8b37005a138c5a085490d361f9459a847b167e2404140802706c20b0c303846709ea1b6433f88410e5e17d427b82e30b52114a171c2cd05c5159e73c8e85162a3a3476586051dca24d42b48ef91df6157e40e8ed71dbd119e08b8b3888932cec34b87e68877024431342498c360922219c0bf0585011e59a80c7008d101e5408de6830b11f44d889a9030a1e6a200c021003e0064140880d18bd0fe6457847d0876261a16ec8af08c610cc4c4422980ba1d6a0edc18f03b5081e59a812919aa339c6f28b37109635643468dba817710045d98406815f186c0578c1881432ce42f080a1165901f61c484930d2219aa029c053138e2ce202bce790fb1014e59d8b39167a081c107821505c60b343128057006a02fc24684630b6a124c03e80bf041e08542da82070c4a22844c3847d04522cd401a800108922be459f873900a605c203ec50902a2053403e405380a626e203fc50b1a55015e59e8467167a279c4438207041e085417182cd114200044e1868500ae08bc09e4057967a02ec43889e7110e11f448b89a9041e2cec103821505c611ac02b8b390b6a266c4508685017e30744d289af0ae6124c547800100fe083c59d887113ce081c10a82e3114202fc4e18685183a0b34547805d04fa357c08d812305ba1d4c3fc42dd8cde0fe45c3407f8bce0b7437486350c3607ac2b389b9040608142af807e85bb2cec05f8a090cde2b9416e8857169a0a8c152876488cf2cec05f8215040e2cfc2338389041e0b8c166898e8c6b2cec389854881772cec4438b3d040e085423588a1017515ce59e8a8f041e18d42b94887967a2a3c1078b350c6a15ca02bc215040e189402b848c866b0e2c65c413f8aee347409f8334910b2cdc285806881d33b5c074488191da0dac59e4849963221242f6487b868e17843f5486d8a9a2ae46ad47eb88ae1faa434c279008614743cc462f9ada18ba428c5330c2e21266858e8c908f2cd423b84168a47148c2a9459b8652211465844898a122102202cb3500aa1222199c363080909865968332814302842d782610491097612e84cf0b3521061b18833858a0cca36dc6db10ce0caa417c8910e22121c4c0482d81962ee20f4c08103d120465a081fb09851fee2ce89708e9f1d3c5f047f98c3615222a6c54d069a2dc45c887d68feb02fc42b47f38b5a16cc59647eb807e28723eac61b105207d236bcced03de34722c7c8c11986163c35f86d68fa30d3458d831c8f8f1f7433a88688f8b347458d85768f87169463447c1967e0e1452747b7940628143b5478594d22a723b0c65b091a118c3fb851119f6010c43d815b0fd2022c322475b80b61d8a314c94d0c521e1239ac8410ee11cce2c18b728e4b1f5c68e44e788fe139a387c5d501a905a62ea81688dbf26a448789868daf36e468e46bb88fa11d442942f1858a0bc225ec4c1174212f234ccb391b761afc6e18d128d0f1c4c2a446778346130a05dcb3d01762f2a332c8a5160519664808b410b2a369a18ec31d069a2dc45c8858a8c5f10946ba8b711572356c2c5461f8aea35044258d5a88b7244c22d429185222cf230ec9cf1295151621285448c2f3aa45c046059d522e222f6cea9125917465bf89268b872dfc74945bf8fd6249a2c7cddb16f512ae2558db08b0b12ac6d9400b8956002a1fec3fd1b61160e1fe8db28aff170c3fa45778b861fea2bac5c31b5d15362a687f287c71534473431d87c61fca150c31d0541033600a80cc8ae70854546455d8eb62d022adc6191059026600c80988a8f17442a3454f842a18ba190c3211675152e2c18cf88a5f17b45a04169870a05a20c0c18116810f1656783c48a070bcc3fc44ff88ae253a26fc9d51285130e6018b4087cf27341f341fd83fa187a24dc8811681123e10c8604879b0f345a042e985d22cea1eac57f168109ee008827a878f279436f41df801e21420dfc899037d03de66a80f70a9a0f1c0ef880d0df60b621e3c54d11ce0ff46f283d481ef37942a688e707fa0f1c07b83d487db224459543d587aa0fb2235c5d519b9116e48a846a87db0fb422d851688d718741f6445b9b662dca222c713136510fe59c8dbb0d7e246a212c3e311cd108e1ca8a2487af37945e483d707fa1534473440f967236ec35f898a880b0b143f143d79b762ce400586bf12350f560058db312290f1e59a8ce70252151207dc5f501f50cee59f838f04c5085e59e82170e9e2a043618a40865f16a42ca8502864b273c3394135826a32ec0d543218e1a1f9a174c80d1ab90b3e1628d3106650abe5478ade854317841928c84853f1844371876b04d60a8214cc50b145a13fa147c69b0cb631145f9424783f634d2120ca8f1916116c1a9422f893614ba10fc2c919e5075e5418610835b005400681a31ba504760ad83470bea221a088ca53106502fe02b8697166902ee02b86971669022608886ea80f72cfc207865880af015c0658b390b6a022459e80bb035a2cfc34b869b0d3a24043038bcd03f602f403d80bb138e2ce203dc1d70aba0e745618acf1a6a01ec02b869b0d3a181c5e68b3903f6075c2ae890115862b3c69a839d0ae61a5c01a80cb1142223c33082cd123e2c7c28480bf13220564261811d08fa0ca42fd821b008d01ee32d836f0dc6) (ReplayFast.packedGroup 6 0x3782423cb350192211a134c01f04d122862408560913322944d481cd1649225e01f83690659223e76f821917ed0d3618e8b1b0699221e7b2895691033d6444048859d062cf449587ed0b7d220e46a8f828e7f1cfc4aa48818e7e3dca431cee51df52146771893290933b8c77d48419226246a40ccfb911c119ee7dc88e48c9b3ee457045439f762382255cfbb11c912067dd8ae08563261c1588988840311f430d88188017120425584291aea1f5c5b88dad0fde145c66b85331dc63be461e873f1ee2370c6618e771d1a08047658edf1dea2f647ac8f6d1f0e1f3c33d800b122a24842df8683125e251c4ab85970a8619347f247618ec22cda3e3c7c7168104de09b8b3e815f20a4057482d801a2a522e1c5c3167518a64a486288c4f189c59f458f8a52163a21dc43b167d1ce634b882c819b004c06646658cca2cf204cc00d0131153e105854e88cb1724232457f8e722cea0a3c1471681090e1218b3889cf16dc273450f8aea15fa113c50f044d07f634e81fc8aeb15342ba483384f205843ecc08b0fb11fd64078a5b10d51f7e04287568fb307ec2ca8aee8a8b0afc4dc434d8a8a0d323eaca830e2629223e8c68312611e760738118880f101c59e47998d2e032c63f476594c622a2147c69d10620a3a30aca570c291d6e16489f88ea72cf44418bff0bcd1d3e625809486030e141808b0a887f002c21f42fb93420bec5c5883e85f70bec05f82e885f70bec34b89a1101a353a17dc2fb16822cd440484930c5a2ce2248c46f092111962878464839f175444881ce8d172d041c4868a8d0b26e42a54143828626e217dc9a105f62034511868484b309642f047398e26112238dcb2d14391c6623e847301a91bf61cb8389116e2cfa372c9cd0fbd0bee59e89a1101a0bea32fc7130cbd0bee38381cd1a9d01de17d80768dbf3a0c59e8cbd0ced01de021851d057a01da36dc8af11262362360c6ab18991a8e45289f28ca739e474686528d331fb459842579ba2095c6e7423b804600843d44219843208744404237846e08ec44046918032006c3d446859af22ce233bc5330fda148a335cb3f1d8610546714669871218340be465d8086118416488d9174e343231ac69b0dbd189e32e88fb16b1189608586da8c2f23040cc45d9918a3b2a2e8cd750fa1081e6dd82071671171617a83690fd5170e38d88028b8311f44d88ad68b37350434c458f8b9e34422c1c2010c0915ce06587fc8acf1c1c6c245239cee148a2aeca810e9d081e6a082068a833504460430789320c1a291c5c310a10e3653a8a5314890bf617e89b883432a0450a403b859200ec2cd414783f619a208ac0cb1a9d01b60a38173017501a65828b40805f00bc01e8b36805f0e3445281a100d201b4024802f01961c6459a85490c3602a408a41a1966e068428f8885151229143898b3a89c7279438c84f51481136e4f284db0a3e1eca1c6c38d035500be017806703560e3628e8b3680cf01240368116805f00bc0338116825b2cdc1948a2d161d00b633b8b408057142428f8929148500a60ad8910804f0e3459d84e310522cd430d809f167207ec0158029004e00b428685b5015203fc0fa8249024611fc040812d0e45138e0698549013e124c59c81fb0b2a2cec05f84fb15490e3604f838d167e2ce40fd854a871b034c3f2809f071a07ec59c4453967236ec35f8540871b2ce459a809f09262cec0ca8b37005219641c680bf0d761f54519438d89f6130a172c7f516750b662ca850685431afc4644283909635046f28b391b76081e6e181998d7e330a096c509106503a61038b38813f2cec015802901a603a4401809f106e2cf204fc1991676034c0748b410ffa065459b869b1006207c4158027005a0d840968b3b01a603a45a087fd032a2cdc34d8361013d04b60968b3f12020f7433f88a50f42376452982e513e60b7c5a6419981a603a416c8b391006186c0148107966a11d40fa40f9965a148a074c195166e00ac01380e9168203e437e8b3a81f32cfc4808aba81d3065459b80e9167a0a0c0138b41005a01d409640e9804e065459b8b3b168200b40748b3f0db204b2074cde51676065459b880d1b4a06646ac8429157236b44258d6d0fae163c2c18b730a2e034c3f286a31cf2170c015802705423b041418e831d1a194c30b84531cde0d84013802b032a2cdc59d8b411672066406987e5166a0a841418e831d82203435f89011ea20a0407c8de51ab210a455c85831b4a2dcc28b845b1b5a212c6b68cd50fae163c2e886a31cf2170c424812919ce202c4098fb900523b2c772893501d2114c1b0802d004e00ac59d8b411672034c3f28b350152138c480828108fa11d427a88a505b61b94591879907ba041c0af8d371396372c25e40e9822e1f540918549068a1a6c27d876d07ba20e44318dbb0c1615745728ef9096a3b5c0748d550ad217147b285c1071a238a229c195166e2cec59c84fb1022277c3838a5f11362a0c52642e388fa11d464942a18122118407840f9824203e2141cb41167e240459d8195166e203447b84fb1bca36940cc8d5908522ae46d6884b1ada33543eb858f01a61f943518e7905c63a14746858316e6145c2e18b150c0a3b047658ee508b617444248f510ace13bc59a812919ce3ee40158029005a1e7427a807509c63b5c59c847b04fa0d644b08117082e))) (q (q (ReplayFast.packedGroup 6 0x2d042da8b410a220f041df83d5180227e417e42878d6a215a046cb3510521a5c22488490d5e1af438a890310022f0c143842f011a19121dcc93504c62cec56989010b3610cc473889504c6240459d86b5077e0ee460083f9060a037a44ac895166924d659e8b3b166e1bec4068935039a353a49acb3b166e2034131814711cf0b942cd43dd96760f745fc4265967614fc47342598a220edc12c826491cf24e434d8382911f2cec02a80c7106d212659d8a9108911b060ae863f021e377a322c0d90c890c467378e831ada21b43d9851719ae36ec59e86770a661b04188479d95060d844738b0085df017417740a38bc6028c3ce45df811604845ad45898b122d0210ecb350d2e177a098c88f043a04c2411ced71526212456e8d471dbe07bc4114933815201ca498ccb50bf509c647a8270904f1a7434d8a6d104d23b6021851d06660b14476492f839a31c2496c5b5015234f46f5822892531a5c5ae492797e2247e53685da91432b6447189091141087e2c98c0f043e30ba44bcb45123e225a3f7cbf70fdd218e44d8a848fdf3b7c5f385e6869f26d41a7878b8a3e0cca2f3cedf1ea21a0c43189470fdd06666dd8b390f160662097cb3d0ca204bc2f346719e021f445e786709243048c49043ef9dbe3b0459f8f010d06218c4a38c3d094a340c5f389571dd63bb456e854312ca0fbc2b04671928e19c2098ced71d822cfc5498849026220e20c1c79b0305248601f836918b1243e2fd86448fb71f6c59a45479d82148c44786830a8d223e760852315d23b0459f8a931092223c378431190da35b45c6831091f723d44c848df97620b5404a43dd8d361a741ee46ab99ce18bc6b68dcd0623243c5888b16827f35b42c583110d5604fa466cb351362333244fc1e5177d1f6e13e88fb17711e2e3178d6d166e3564425858b162d157e5e7855f10c51ab616687da8b372d044808d90847714543ca4237925616fc11d82370f16166a2fec5fd0d591f3e24088cd0f9d220e59c80a9167a11ec44f450391023d94281467b9502237a281c8c512ae19ec281856084433b043298edf0441140e32687cf1f02140c441489f90d615c4396486b967a013c69d47af914a26bc06a406d80da1cb237ac4810ba32f9c578886a8a071bd47a8437d8ba21612005cf810015099e2c1837d0b06099c3d744a5987a140a110cec1044100264d58008814b3a1476b8e6f16721afc6dd8cc317fa029212bc4a51579029676b8be7014a095c6d04827904e28a2281c76f0a051fb659e89a9113d1ebe7418b3d0f5e1fb248dc73f1102246a48fc8af0e0119c64a98c3d123d08564e682150ce1247e681891b8a86235c450c4810ac120667b288188a07228428148c193be269a40ccb6312ae20642b0864d11ae2aa4460491580ae1762281cf510cc9126624c839d0a05208e4118bf68fdf30f433245ed8fde32742f648cd9eca220a403cec10ca63b7c4248c3d0cca088648d82211199199644088870a8624542b043ef900e0fba329ce830ca5044e08983ff00ba0b5c332491b9d822cfc5f38a97119b3a0c4668b3c915b292452288ad0d85245624088c11eca2b623f6c5830fda1812489c4150fdd24267c087ce8a8f251c61e854691432d8c4ab85430ac2120437a88d68c2f369430b45479a061cfc47188d711410fbe46b84808753151c1d48e7907dd174631784250ba1112e2258f5b172919ee7c3867a89573e1c25545979f0e165a460cf8711811f3e7c387ce91c73e1425548d79f0a2302462cf5b1ed9222e7ac88d68a873e342a148199f1a2062428cb1910a117b62f688508d071a0c4284885963224c23f7c5ed126115d62ba87ee905b35043f74605918a181230fc8c51d9912d614087fc87ef0fdc25a46178c3e185a19bc3371b111ab65ac86ac851f29b41474239866e08e240bcb6516691f164848b4084d3006413447778f8a0c42009c01310591dce52e88168133008404c461f869a187a3b2c59f11091d6628b845b11091cd612489dc80571c4c09c802b0eb2312462246ad8d5a222a338ca590ce117063b987770e690d361a6886c8ad7238c346412f80ba1702095ced7082a2a4a08ccb350ad604ac145812f023119ae32087648a773b5c33540fd81fa14ea488c52909cd243e2ba8dc29047081c57447b18c3604622c4c5890b5a0f52370c8d10dc11d4e20a8bce8abb05842ca89db1046149210ac2150ab9160602e87528a2b145425d84c102ea13241a3450f94e6159a268cda51ab2143c66185808457093c11541319dbe1a445fb412f9ef23dec3d8834509a204bc098483d8e0e29e2411cb3302be208c25e43378a120bdc1628363066d0d46361883c869f0d441a7811292132b1c6ab413182622d2a47dc61b04511c966b6872491db0b7419648e780ba08f2472c71314a229dc66c46d783522cd212bcda515ba351c36b825691c708ec11b8b9c8cef3a0c59e851719ae19dc66182568e4b2cdc6ac884b0e49194e3298eca8d3316e42da87a08c2f2ce447186171622143a25ace83167a1a6425a48e383322ce2466cbe7014a2b7446688ce90db0f8c43648e18086307a3d9c58516e519c633887b291bf19c45fa48d586d23392464cb3519ce04a428746ef968224344ef86ee896312dc25846dd94b21b72460cf8d11bd21ae7c287ce896312c43f148179336205c43548b98b26) (ReplayFast.packedGroup 6 0x9046a481eb01a209220cec11b1676023459f880d11ce2ecc3494199811a046c59f88fd033a046c59f8b3b00562cf45448493033231c4452869b0d3a1df4307828f059a14920cecb4107ba2d820ccc3970119046e015808d08c210dc1c4838707162d041e6803b07ba169a015c57f166e0234015811b1682314c1ee8b60823700ac7418e6f1bca2cec17d8d6d1ab210a459b884b147e1614673858b105a145c66b80f70b7e02341418ae901d218142f68199033a3d440f78f01128e046c76b83891d8208840988915187a2204443820911c6158424089091eca2b62104ce83167a3de47bd8a2b09aa1cf45a98209077d046e0f78b3d00562cec3898c71039a02340158b3b05f635b459e80e91d0639bc6f28d5908522cdc4258a3f0b0a339c2c5882d0a2e335c1418ae90c0a08641c48ec1122a157c40e826116aa2f5c0f78c71166a09640cc819d1ea203dc2df85ed1e02251c59c8493080e183c02e862b051e07d413e811b059a0a4c1458123024e134c39f8f651a06238c2b0848112122b645f388d104120e043d487d3190d086659d81ef0056207459b8199033a3d4417d8d6d01d23a0c7378de51ab210a44258a3f0b0a339c2c5882d0a2e335c1418ae90c0a03dc2df85ed1e02251c5498c3d04322cec59e81ef005631c40ce808d0e260ebc0e6808d07220e4c284875b045e0ca210ccec10442245444083bf110e082434882191eca134c45041ef872e02320cec265166d066659d8b37101a0b92015cb3f1d0639bc6f28b3b05f635b46ac8429166e212c51f858519ce162c416851719ae3b0c0ce8b410332148c07b85bf15d2244c59c82e90196203431d882b0c361c4c1e7808d086e0f347a88b3d151222941ee869b148200ac321856710ba03a43ad8a5d15921f7448a8d550c721d4c104856911a20e1420a83351e022644663836f0dc20adc32d8503025e21bc29d419d967e0e24046419b94fa2cec17d8d6d1bca1a346bf841303de06740cd87d884230c3c288804305ee0e4c2308391180217941088a2d075a0e9c1b2836704b6053c1db43b9877226e2136c49304d9098661e83971e01065e5fb856b0bb104ae0958130811b023459c40ed8fa22f3c4a38c3d12a6340c2a188d7068102361318dab167603b42bf8b350e26023413080a90b6a11ec217826304c22cec2bf8b350e2608342198b3b01ee09841b5826301da02340cb8e851256207410682fb0afe2cd423d8d6d19ce0df40948a830e263b047378de50196209c34d869d14da105c59b8d5b1452335447c89c10a7e1b8c2ba88af130a3d443ed851706660d1466b80a70a662ba45fb8f650ce110ce2a4888f00d21104617442f9dae1e6c7b283bd06d62cec17d8d6d0afe339c1be8b3502521c4c76080f71cde37940658827017e073434d869d14da105c59b8d5b1d0a28a466a88f912560b2c29f83b10aea261456e8f510a2e3c041a280a70a8d0ef62a4888f00f32ac403c434f967620346a7419791ea2cec2bf8b3508f616d40548a830e26073445289a9125e152442a82f50c36223c41b8499069e2ee402e89b910f6065c39a42cb967603dc1b5892b05f635b42bf8ce706fa2cd40948e6f1bca209c34d869d14da2cdc6ad8a2919aa23e44e0853f0aea22bc4c2851706663c0466b80a70a662ba43f74261967603b459e81dd1249081659d880d10ad03b61318dab0a120ef459d857f166a2a0c38982630b6a124c16582f7093237bc19982d704c20ef459d857f166a0b2c6f782d70a120bdc19984930b6a2a0c3898263101a183c4738033040a2ac42e785c900f20f542a4892d0b0e29b46bd828b059a03b2130cb3700860c3c55880790a9224b405f8a6d05260a2c4dd83d509f617242c38261059a12cc6bd8bdb0502170a165c3bd0afe2cd4235849304c601a459e88a50b6a2cec2bf8b3501522a0c389890113be239c34f80bf079e1a8c4c3867f101e19d42a4847d0596186c1ff81f505ae16021e0c4d3121107ce406860f03e50efe76f8be71102221c46788d3111612ac3e785608067009c01943bd84c61bbc249820d00d107ce42b81f313710eee01c802710f901e659a847b0152186c12481eb1a7a01e40688c3a8773223c401434189021582102c5b516761bec2bc83bb12b6080c102865b111e2a82134cce71ada37940cc826885fb2fdc74c83150a4909b65fb8e990702336c292879504d9029e59d82fb1ada2cd40948ce71bca029c209883303dd0aee59a845701920d0419842879bca0df45b985170a460a0c66a8b8c84d303a402b42599676203437d857282632ba476b8130843f2b4c48083dd10b9050e4ce845709190236046865d02862cec3898b37101a209c3fe4143828615fc59a4143811a0bdc0a1804304220d9c1b2826318020efc1da83bd0576118459d830f0d6a239c5a0817f08ca26e461f85890b9e23845d1825b051609dc12c4143828615fc59a414396762cdc0468263101a239c5a0817f05ee256c42b861b0f3209942308509043d0236230826316762cf449a8043011a2494389857f114a27944e689df14da2cd428e8b4105922364686859319d632145cb8179088e24bc06a847d015216d467b8de9008e050c5d7408d926a144459d8b3d00861184131808d07722d0449a8b3d04c62cec0bf82870a22118459d80cb181609a410f82c90926164c4984287850e)) (q (ReplayFast.packedGroup 6 0x234003857f166a2ecc1ce839f015e010c015888f15620ca40f580b90a3a0284046803b167615fc59a8bb3104e06d2050c34f12ed02562a480cb017e073434d869d082e3a1451482cb0dc6184454c88388077001c0158b3b011a15fc59a847b073a0e7c057804315061c4c17b830f145a0254558874d091234b40a986e90bea028459d808d000e0e5c2bf8b3500560bdc057804309120e741cf8a2d061e1d3404a8ab102a617d41b780a908f60e2459f890517661c4c30d8249007634f460c8199009e032c4c4834712c602cc19f80ba8143152411480cb022d015e3ed8346807700ac04680070afe2cd4057830f15620e7c1ce80950a220bdc0548bb30086186c0f5858f016a059c2dd828504ee2054050819d1831001e057804316760bec389808d086e15fc59a819b03de066c59d82fb0afe2cd40468437015e010c015871305ee0c3c288803b167e124c003808d005602bc59d82fb0afe2cd401d8b3f103a39bc07b8de50336356c0948d6d19ce0df4106819719aa15d428b85bf1d820bdc0218489014e148c3e88f0109261444187861b1b76046402b85d90abe30f43b781a700560bdc2bf8b35011a10dc54f896306920d0c0548d5e834f23cc0d3808d005602bc59d857f166a00ec59f830f0336010c389853f10ea196c1cf839d0bd228b468a852a834f3d441df8b55073e0e742f48d3d0b1e28b44dc804f02a634541a3828504ee2ee4050819c800f152453681a703620a3c32d82cd0002001c1cf85e90532155c6b041ef83de197401541ef87e614740da854914da1a6c34e88f9145222bc0d841b5815e1474046839d073e00ac4478329137207ac05c841083632cfc5418b3b0e261b8c1d8854f0c22200c3b587bd0f7e09ac2fe41a78a7e18520cec0e10661065e59a830f074626e40cb403b861e0e4c1c884650e9a26e410885290075066e59d819b167602bc015857f166a023402182f7061e12240f9819d0c3634f41fa83f3009e1cb20cecb3b015e099424987130c1e152414782cd00fd066e413834e83332cec52b837e832f124c17b851d166a010c5da83a5074611646648313104a29c42948ba3057502be015836b16760bec04680f71cde35b46f28b371ab2212c4068429147e16140578ed707120e5c59f8ec10afe239c5b9826504d22cd467385171ea22fdc09482870b7e066404680af07123b047378b3b01ee379417d8d6d1ab210a459b884b147e16141cb8b730a2e16fc76b802b06d62cfc482857f166a04a467382870d0609947a8826917ee157c2b48f01187a1c4c1ce880d077202a423d80e911ce2ecc1cf860f05ee00cc249850906520ccc0cb802b0afe2cd423d861b03d607d40b3804f0f4d065e2a480cb14da196c52b841710ce065c3818a831dd63bb46a486f112ca054c3b6884309de01746b74197877e23cc0cb8c7d19fd06667b283ee815f2cdc59d80af101a209c42b40af966e16d459d802b101a24a459a803303e6142417b8199167607cc59a802b0e2602740574199967620344948b3504ca183c015895b1a9e0a3c16687e30bc236740f540af967620344ad8573015d065e2bf8b351676183c3898373013a02bc2a4824114da213432d41199ab6066a01dc30f05ee0e4c1c884651b6a26e42e78210805700ac2bf8b34805700ec0158b3d16761c4c04681191682314c37b8d930db62cfa08ccb3916760bec66a886d025200ec0158b3d1d061c4c04680f71cde35b46f28dbb0f66145c2df8119072e023208ccf01113210dc2bf88a5039a11144da890b1dae339c3558549091a0ac47a8838912b2207c41582e7128a08147608ae90a4604c46ad8683187a15a40cb891b100e3b7c3468be70f461e2201dcb390056023408c8b4118a60f346c982c3167e16a41c5838708c200ea08dc90906810466046802b023206540c985e88233046401580430a2229f208cc11b167e08640cc8ed702363b0459f8b3b101a0bec425802b0a222cf45448e830e26023407b8e6f1ada379448286fd073e0e745d98397166a339c5168f01025202a4317837d114a2dcc3b98cd5171a1a8c28b8dbb09261aac11b82070cee2ba40988683187a1dbc30788e704ca3d447b28d0312ae046418184ed09f20bf42fd89b90376139c76f815702a617c445986e90cae0abc0ce88a515121c4c23182dd132229b432d89af0cfe19844388a8b055a0b84504419d833a032c5bc88550bde1ebc100894500ba238c3da85610e7a1bd20cecb3b167e02340158b3d0b1a1bf459a8043033a2cec17d808d072e09947a8880d11ce2ecc0158b3d1e021bf459a80430e260c540f781b1097e2f9c2fa81b515b203cc25582770ac21f4c240837b0781067668682cd058a12a42fa8b5b01e6024c13b81a70f56154c3e985d70921046659d880d0e26046406587fc823302340ce856d0b9e17247b2811b1d822cec17d8b3d03321bf4673862f1d0639bc07b8d6d06fa0e5c5b98b3f19aa2cd40948b8d046e3b5c6f28dbb0d5619dc34185171096081c0988f01187a1dbc1328f511a06255c40688e70c1e2ba45d9802b114a02a4482851100861c4c1368edf043e117c0a182db14da196c08c866111c60b342b087e3090207bc2e8421f9dbe340c4ab8b3d0e260cc40f78be715b212ac2b0848112123de47bd84d510d1086610f8b4083df2cd40548eeb1dda0f444b2895f095e) (ReplayFast.packedGroup 6 0x6b203ec101011101ee66d817500fd01e617d8b3a8057340c015403b80762ce2031cb3704f2010c518403b800e2cec01d87130afe2cd403d807d0b6a02a4031847b00f2018c03e85b5167600ec2bf8b350e26001c52a839705a633c453683bc80f333c453685db0a9210dc447879b00f1018e59d803b000e01ec44d8b3d124a2a244f28063142a278432c81d880c700ec59d8b3d1512001c44d865f124a15fc59a807d015216d403d89990fea1c4c0648a55083e0e5c23a82d711d229b42a4861b103e20ac08980310a3604bc320897900c6198c45a407d80fa2cec003803b00da01ec47a89990fea226c38988e519e2218c0e18a6d166e147c2a48a130da609ca03ecb3b000e00ec036807b11ea15fc59a871300fa2cf44e88cf114da176c050854880fb001c03d807d0ab101ee59d803b0afe2cd43898007167e01ec036808d13a233c45368cf70a92223c558408d967e0e2459d803b167a0774492407b967600ec003889b0e2601ec67881c314da22fc491407b80f62cfc59d803b0afe2cd4003871300da028c04680a10a91028e59d80070076226c59e865f151226a403e87ed150e285441888bb07d9028667b8307111e26e2046cb3b0076001c389869b0d3a0d4203ec03b16761c4c0e6407b9676001c01d89d080db27946784057967620a438983b2807700ec2bf8b3480772cec3898b3b0076152403d806d05f61a6c34e8a6d1506124c23d80cb0afe02a42da895b166e028c1878b3f1562142c02b843711fe042c1d0823d0dc6153c27d805d0ed6058c4b381e7177d015e036807b16760bec01d895b166e0c3c53080070a92318c24980bf136e2ac40518b3f10062a0c23d80a1019615fc05485b51afa01f427d808d073e155c2f481bb1962053c374818900ad023659f8999101e226c5368c79017e2a0c2da8def0eaa0f5416b85a9084e1ee432d829f0dc60ec42a782ed0ed61bb45b6407d966e2cec17d800700da00ec2a4869b0d3a142c03d80a3167e26641878ab114da02fc54184930b6a17c42f5836f0326055c696865b0c4a2efc374884f0ed60a5c137407b967600ec2a4869d0d36001c59e873b00f6124c32c8b3b05f600ec2a4869d0d36001c59e873b12b62cdc285880305020f3c03d8493019601b4171807d011a0e7c1ce8a2d014e13e4363865b0f3a367a053c03b0a92204405f8b3a811b2cec003806d167a00ec2a4869d0d361cec03d89990fea124c544889b014e023456d85d51afa18e45368c78811b2cf45a480a680fb02a42da83890b26329c6f480df0f360d1c1da8c8480f7124c2da803b167e05fc1c4859300fa01ec401895b05022cdc285808d003e05740d982c1145902be15e8c84814f001c4488b3b0a92032c17d8449015216d417183ff01be0b5c3dc848f161a017405485b5000e0b8c06f896707362162051c06d02fe02a42da803b061e298423d853715621d34516814f0cd202862a484490196105a046c08d167d01b659d871300da2cfc47a8007133200ec59d800911361fd40df85490cb629b463c854f10060f3c3858b6c80db01b40038b3b02fe16d40b480a116762a6c00340a180fa080c3a78b3d1122363431a87130b6a01f459d803b09260e242c9817f04061d3c03d8007167a23742858549100602fc140868b0d8619fc27d86c1011b17d42c985491006032c1408ca711b61b3401b854480db00ec59d8b370df62034401403b800e2cec17d861b10522f8c01d806d167e02bc003806d167e266401d8b3b05f620a430d8d3d00ba028c10687f5011a029c28580a0815f29842da80a908f6223c69e89b900ba013c0f582491bd603440c18437072e17a41b780b9016a2a0c49385db011a1da43cc865b0a160d1c4278bbf05a609cc3bf87870de50286051803b111e16d4249806d167e23d40038b3b04e60b3442784cb137207ac05080b506de1c7c32d8627164e0caa050c4cb137217a42f980a1148d029e47a89991056207c5f18a13127a24ec3148a7b117a26446e28768814700ec447847b015216d4249806d167e23d400389990c36017c59d8829061617540648397144a2d5c49980a3024a08343fa81910972291c3e983ab059a284c13940a18bc616a46ea406d8076223c036408d96762cdc5f88a6d070501b6625868480bf173c29484828077001c59e889116762a3c01d808d014e186c41480a100be2cfc24980a900d210dc57c82e3167a2cec0038891167e26644c880cb0d9e02bc24985b503f601b403f40af924e2cda02fcb3f092602a42da8b3b05f620a430d80070baa032452a841f08ea0e5c0838c5d1a6624cc0a5805f0a362ee4216842a8143001c59f89990b6a2cec59e8a8f112202fc4808ad3014204cc064841f072e1ee428d40a783f6152a050c0bf0e21025644889970b95023659d8a9b000d00ee59d8b3d151e001c44888290c361a543f689a910ee017432888eb0b6a02a408381f51b1a0fac1ef847f08de2cfc2c9854b09d201ec10182cd057e18d409e848b01fe1a2c09285f50b92372c084825d1746206c27585528057238c56c811a800f2cec0468713005600ec0038b3880772d0462989df1b260b0c59f85a91672118432e82c9166e2034307856f12b6066408a8b350c3623e455980a918320bdc0758720800f2cec17d8a8300561c4c04680071dae0e2459f8ec10afe2cd423d803b012a)))) (q (q (q (ReplayFast.packedGroup 6 0x27a46c7856318d9038e410861b00622d5c69380e6819b029c17f84571449029e0c48087014e2b4c06740a782c2142c13c8189010e0324039804b015a0bfc06b8b390732029c4f28145108a28b401b8b0116fa2c3c54181b700ba1bec3bc87690ece1ba430d82430b721e4c1e3832f0306141a053c2ff0192021c0c4843108862ce40b0850b04f210e40668183106a0e5406785a9155e038c0fb879701e200dc05383c3036d03c6064844d08ba00dc37c40e39a7e141c2fa803d01e503360c48087159e033a043c2ff167e115404385d5071e2892043cb3900e6021c1614073820603f4064804b0512260c21b80ad05fe240448b890d167e28bc22a8475144a17542e985cd0a92066442b861b16de01cc59c8125010e0f9406685f501e2038a081cb41031103f659a8199166a20a44c184371682175446e832102162cfc51c8b388097012c59a86971052037a025c04b167103c62d78673064a28443a589e509921b9a025c0a9009611d4064818d168209e406680cf167e11541c28301044e02442e98af501e2245c48689191306066451783e510ae33a4391861b09ae0d1c0ad80e30b5e19cc19285a51422279428a40f1831a012c16140e3819209e422a809115ea11d41c280a91a961e5c01b80f0819f2d0448082c2819b2d0406689010585033606683950ea209e4054847501922d0459f845501220acc57a82c3167e0044000890d1232260c1ec8a2f0e46065c4fb82490a9103361ca801700021d44054847501922d040668b411202069a066cb3f05660c940d3890d123225e44c18199175e237c51782d702822cf449b8551151e18f2025c475019206345a082ff0b522ce4054808f0a16021c4808ad304f2060c3a8816105a200a4066805d031a2d0459c808f010e2b4c3a8818304f216a4025850703ee035c0b0885b01a204b4401872b0bed03360678845188203f4000839500ee05044cc80cd1726088c049808b01c607d408b82930246039a066c16104f2334c05485070dd630140918093023e1eb411a80cd046503f60b082790f2e141c37581bb024608c408f40e7833617d2071c96d16e900a616881610ea2060c13c850b015211d40648b4105fe186c4148bb906ee2dbc1a385070e46088c07380e30052125421185d3033500a65168029036e06a408785b9078e2aba072c16104f2142c516812d036e1bec0f385f6819b2544205404b80ba05843a882790a160bfc06b803d0096012466287eb036e1bec0fe8a2d0002075c41040879682023c2d480c9167e334c5668ac9010e0a0442b8697019a0ddc30d87131005033659f828110ae1a5c0648cd3015203344ad861b16de039422840cd967e11543e0815d0502215c4c1869704ee032423a83010b9a174c17f88d919a60e142858105167e334c140827708aa1f04066815d1682215c34e898512fa032423a83010b9a174c17f88d9070a142c04f8b01061e017408e895b1006041c0898bbf0e1a1ac448e81e501f903360ae8b4110ae260c34e869b0d2e2d7c0648475060217342e9838515c60bfc46c850b0152033430d8b6f01ca2c243038667059a158c15381090a2a13c443c40cd82ba2d0442b869d08aa142c0548803020e034c38686b102262efc084884502060332082c1f5022e186c0728b091006199c16680d3113e0a9a043cb41167e16a40478cd3019211d418085cd0ba6115428580a905fe329c3e0815d010e027c01b8b01021a03cc0db810503ca04242d78a10810f2cfc2d484550192329c3e0815d058217342e9838515c6142c23a815f010e28b442281130c7e14544ad8873099e186c508415f8b52114208ecb3d103e20ac3208608811f16a40648ad11a422b3c59f827908aa0e14634808f02be04720cdc50b02ba0b0c2d4823b0981063e557816104f22b9c28a87951645063659c81fb0b6a333a0c4cb390b6a07ec66740cf832a033c58040d781ae2d042ea88111671035e3f8819b167e2ce406b89c70935035e0cd8b3f00f22ce43a8818d04f2063c0c1818902c2142c6c58b930446076c03b808b068e267c3828da901ae038c59e86c9102d069e0fd82c2833b0584111419b967201e413c80910555066641488dd0d6d065e116875d02aa18341ed832902820f2a0c6c18d166a217a0c8c019003e008462f418980f209e40c181610a16076c2834183900a2cec0c8849303122d040138b0f03061b6459e419180f62d043f8816f8a1605840b78aae83131d4442241838a16058413c830b004e2aac1868037161e033c59a81b70df62c0441482ee81ef2cdc07b8043190505ce048846119c105a60e181679a0e2b520afc6b902e60f120abc1730875054e5a5871d06ea12420a7c595058a22bc4528b3d05a61784163847908da16ac5a584cd083a1d0c2e3414b967e16641c483c8826726644488990825f11b44a0412193ae271208dc9a911f501f603e815f0979046659b85110821044e59b850b02ba2efc087863e820f2cdc0ae89e50a1618fc4f389e9021e20840698bbe816f09e405b84b4820339bc1b583d7125503fe14082790c762cda07bcb37031e028207ac4110bf503ae64687fc811b153453f8b171b4a02343eb40df8d0e2cea068c6fb0e2a33ea05acb370a22010c0d540a78116048407a40a3966e142c53e40a1966e09e402185110822036448781ae811b01e46b640898b2a) (ReplayFast.packedGroup 6 0x9e0138b3a806b000c15e893f0fc5009e38986970fcd000e0018b38804b055c1e44003938e009c0298b3d007607ec59d8025139e02fc01a85b51162000c48c8901145e2dd459f88570a922cd42cc809102fe186c6c3897b1bd6058c1b0859080072cec05f8027167a03340688b3b017e009c59e848d10ae0bac0128003063e0c6418d861c80072cec05f8025004e014c05e8003167a123442b82eb08c622c42da8a8f03f600d401b8327008a0c8c246885705d62a3c519865514ca186c4548deb0cde231c4618986808b2cdc02286e903d6286c2a480570e8a19aa022cb3b017e009401380bd00062cf42468463116216d454781fb139e19bc55382d7008a1aec417404590ae0a0402187e90116015c12482510426027439b872b0e6222a44ff88f10d5900de05e88570502123459d8037167e26543008c8d05462cdc022854881a32cd438987e6819b20ac305409d8a22010c05a85bb121d015e59d8a33147a0282001cb3b017e00940138053167a123442b828108c6273c01a8a171432015c59d80bf004a00ec0138b3d03f600d42d48acf1a422cfc5d4814b13a60e24306849d093e04dc001813d13922cd441488cc80af2b0c57582a900ae00dc05e8b3f133226543008c8d054a0a8c59b80f70f6e011646e8a3d0a221c3407a8760806f0bac1408463007607ec2cc89d30712024424e849f1b0e2ea40b1817f0fd204f44bd8045006e04dc4ca874080af2cd441486ae806307ec0188097019a2cda013cb3b0e26015c01280350076124c4e98b3f159e16543278c5303f62cec4e780bf004e1c2442987470a6a301415a87fd0a922cdc409880b0daa0c5c33c8784804f00ec2ca824703f62cec01280bf004e330459b80cc804f0bdc2848333166a08e42f0834708c6118427f87e312422cfc23e82cd096e019c5678b2901c20892012c025166a217a012cb3b0e2600ec04e89c7004a2cec013890d017e214c4d48b3d009e048c05482010a9102760138493013a01ec03a8b368187036c112409d8b2a07ec59d80bf0a0e12d2013c5950076091c59d81fb004a02fc1828509004e0ccc38985f5018611f44d680d1013a17841a387e3082e0af406d80e1183604f2068cb3b004e1c4c05f85950076091c0fd823919822cdc06640c39676009c38980bf0b2a00ec12381fb09fe08e45cf8bad0969027604e8b9f175a0a0407087b10ffd009e59d80bf004a271c59e88a5090d00960698129004e16d476b84931ea22cec05f8de51eca00d40fd86bf0b2a271c4e980bd02a23c0459f8ec118a600ec6d2824701ca2cf47418af9091a22dc7378cd513362654673850915020f8c1a683fd16e61d6401288af0bf603d41fc8b25029a21940ac80cf045e26bc6b686e901a2094c11882c510962e3432b86d10f520c440fa8dbb012e208c4a2868300ba012461e856912a61ed43b48b071a061cf432a85c11ab22b1c0614025892600d401380e5167a2cec05f89c70b6a054457c8a810a12274c59f8c53091a26544cd8463116e00ec06980bd0b2a07ec07189df114a2c9423e8025029a21940ac81190dd213042b386570c7219d451386a4804b02a42da85e9027a00e45be82cf004903964e38b3b092600d42da815113a62cfc0698027017e244417b8a7118ea00ec2ca850d0066027c06785e881a72cec59a87130fc9009e07385b509262cec05f803501c6034c0138ab10b2a02f464f8a2d01722cdc0d48a3281a7038c06985b509262cec05f8035167a014c0fd8595017a34e45168027166e327c1b780b9035233d441088a701c9039e59a80d30fc90396319823f0e4e17da071c035002a00441ce864681af17841ac40cd967610043fe40c387523b045fb8edf17ce0fdc46788d3118a3e0448485970ac2030c3e48f510a6a39ba053c4570471027e65581e880ef01dc59a408f938e2ce2039c2c506f21f8a012c723166a34d406783470bea0ca413e8025164500064c1808f058616a45a08073014e0bfc284883f15762b4c0668001058a12ec0ac80d7013d00062848983011e0b0c2d48073014e2ce439180cf013e000415e84bb02c6023c5a0804b166e2cec34d865b144217e206bc3950571033e0fb8da2819b115c06580cd010e2cd2066c6971675029e4c1808f13ca21740398495092e027e5a08aeb05be2ce422b82ff130a25f4065804b166e20fc3a88acb0652027c64a805d014e2cec0198809167a182454788a3140e195c4778641169d029e59a86971675023e59d869708d62cd2043c123184501de0918c2680e72cec34b8b3513061a6c34e846b186a2d02025cb3b00522cd44148713076500c6391827915fe317a014c029168217542498397168216545cb8b38805301cc04380cd098a09e459c84350312033c2d4808f030601dc391802901160672014c073010e03342628b390312033c04781830b5200a4053844104f200c42e685d3086a032417f80d70a0e0d1c0fb804b092a211401b8b0100ba039203bc03d02461be2025c5a90192010c0c740318312021c0188acf019d00c604380a7167201cc0668441145a01dc4cc84f10b9a10f42e9804b01c61a7444e89930d5205840648073009602b446e88f70c362abc0188b571a4e08ea071c073010e033459c8183014e1104516800102c213c406985cd087a174c28581890192012c05687e511ee12ec0a080e30416)) (q (ReplayFast.packedGroup 6 0x2bf204acc33008600a459e8095017e2cf402e835508f62cd452540bf817e16dc2d78b2d01ce168a05fca830e2617dc65786d681730edc08780f708c225d459f885d12e616a448389cb147a216c27781950c3620a43cb8883166902de000883e812b0cc43a4810e810b2cdc13c81550b7500a601488a501ee1c4c41f80af00021c040858b37008609e40b0804b14fa16ec5cd84fd166a31943f48085025900a607f8b3700522cfc59c88a502c21f0c06f88570e260f3c415880f1866049c5bb804b012a1f1a014c8a501c602dc07f8b370052049a05bcb351495012605b8b3d0172012459a8a4a8093229407b80bf003a006c00c80c900921d5c0488b3e816f2ce459e89a9114a02dc6388b2504c502de22b81fb011e02e459e88a50676012410e81a1166a268438380b7042d02e605c878c81e72cf44d488a518e22c9413140b98e0e09e459b40498bba31c2017cb3d1502229401785b5007607ec13c8595167a02cc2ae810701a62c944d8847d116216d401d859503f605843758089198209ec69a801d008e0ca46178049145a02e43dd873719e9012658380f3009208c455a402f807607ec2ca8b3d114a2cdc0b082790a72138c2ae85b5020e1bf40698b2508fa00ba059c4930d4102c651680a080e72cf401d81fb18e22e0c06584630b6a01cc04580b1016630dc49785950926033c0824073967a31c40658b8308c622dc59a89a911ea04cc043807281e32cf45cd8b35135222944c88463130e032c5cf80f1029616d42cc81fb167a0e2408a892e82972cf445289a91322118c048814a81e32cfc09980870b6a01ce59e89a9007607ec452892f150e1c042ca80f11a6a13e403983468307267422b8270816f07ec2ca869b1502229463887071a0e16d4069407f8e9a02da031cb3700c601fa0a7c0230042053a0bfc36311d9058e0118abe82bf00ec5c54045827a0112052c007014904fe09f8724823f047c40c415d8926000c316412191560482036c49300d9055e2ca87f11681054633e8c32829b0774619405f8526017a0a3c03b0c25051622d8b6881bb037413a827f0e3505066b68b8d0c2d04964a9812511ae158432680030901023e001808e800300045a0402b800600aa076c00301d904e600185e6826f000c1f7413180061292093c8c11681049600185428247000c403411f8006199208ec9d116810466001814680d3000c034411780062042016c0030059045600183d480eb01d45a04113800614ba087c4ff1681043600184c282171bdc5a04109800615ea083c0030a79041600185f28207000c2de40ff8db22d0207ec681168103ee0018cf681f3000c67f40f799322d0207acc75168103ce0018af281e3000c34940e78aaa2d02072c00318a1038e3888b4081b7000c4de40d3800615f2068c0030c6103364f58b40817f121c5a040b7800617aa057c901168102764f68b40811f2d042ea84c28107023c5a0405b87c61ccc207886d07fa01e46d2400192020002005c61b0dd201740e58636800301d400189df16c21f14041805b0e0e02742dc8aed0016000405b800316721a5c59a80a90196016c28482f7066611ec03b8723017e186c1248739080a126c3f881f9015d02fe02d8da91506000c59c8697166a02a423d80cb00ee142438380bf03f2126c3f880ff00661dec05740b7967a2a0445286a30a1e29346468a8b103e18ea005c7070a92016c05b8da91506212c6b680030a120bdc199836b013a2bb476b85b91cde2ce44ef8b610d7e36943e280831b761c1c6f2861b105234f459a8ce700ba01540278129015206a431787b50e5a1ba453f81f903ee069c3cb876909361fc43e58cd51596216c597877512d21e047a88ec11b9a356478084d3091a0294742844b1eca002a057c797108a02bc1a340bf96722cd4054847b00ee1c8c284872d0e6a092c145829300ba1ba413e81170ed6025c63e81270ef216842ce80f90ff502de00189df0f8a020c3838b3d150222942b38a4d14ba2184405881f0bdd027600189df0f41020e4ef800315d61e8202dca4b1672016c48089df166a05dc59e87071af21bfc5418b85022a272c30d81a90e5234f43748c9680b7078459a8b3d08f6277c3838a8317c219b459e8b390106277c5418be1115e19b428f870710762cf419980071672105c3918de519ce10946d283fd081e145c35f84df1ea22cd46dd805d00b62ae453f8cc3013a39bc1eb85bf1d0a2ba466b8b3d06d6160c2f68b3500b635b402a80030f2e1e8415e85b915da1f8c19f80a907fe2cbc5d78c53028a3c047608131058631040748947187a2fdc4798c571031027659c80a90e6a1a62041cd3d0c361fe431d872f09ee295a033cb3d06662a0c09c4057966e05d469540538bfe2bec19440458652020c3ef4035827a03ea013cb37007a0722001cb3b0076165400189df017e011402981770e0e2cf40138035115e2e9405b8b390a0e0ccc5418138806b000c4ef88f91675009e00189df00a605dc59e8045004e2cd4490804906d2048c01f8b3b0e0e02fc01d859511f222bc5d28a1d006a13fc05b847d08ce04f406d8c1a80a7011459d80bf0006277c013803b0b2a2cdc13c81610086147448381ab11f2249459c88af167a07ec1238b210f9a0ccc0cf89f1068e036c27f847d00cd011600189df19e22cea01bc03f06d228743f1899d1119) (ReplayFast.packedGroup 6 0x3d4401e8e6f19aa3564268871319ae15dc574826719da17b44a3802b1dae04ac08c80668007000c105836d12061a6c0ec80230e1e071400c801b003a00fc23e806b0b6a0284023833117d603e404084a9095a1f32001cb3b167a22dc59a88a509f62a040018d8d18e2046c0658a6d133a02f4043800b166e177c050400380ca04647608da50d7e36ec4208b3b167a22dc673842507fa103c6f285170eca2cd44528bbd1e023b5c094800300ca2cec59e84e109f613e42e485cf177a09e401e8d77120d000e59b8d5917d60c747a880610cb21b7c66a85650d061ddc4a38ced0ca6157c61e80030bb629b433d4067987a000a015c07301e1000e7b28d0312ae3b043298f011cde08840158003041100f613c81fb00f605842ca85070cb2128466081b3007a249c0db81ed013d019601d8b3b107e01540a34061967236ec1504055819a027402a405788fa26c40b840558cb6007a005c7070b6a002c4578a4109e613e4068400b8a021c1c34b80cb0016019c38388a51aee1c0405982c504362e1a005c5b503f600ec05487230e5a092c00580550b6a07ec391824b01521cb4005803b08f609f42ca809680ab2cf445289250776165406780b30bd201a2025c1ab036e19240c9819509f601fa012c5b5003d008e0458021800a008c00f80250096001402b804b000a229400f859509261964284816f00aa008423e83f905b6113c184405582862cdc02a89270006020a012cb3f0b32009404a85b511621b341c48402804b2cfc0488599071e11540124057803e1c4c1f388a503f6015c04780d480af007c2da8021030a10dc1cf839d028635dc0588b3680ab142400f8493058a2e1c0b28595045e0084011878f04720bfc2fd80f30499012e0028a890e26229400f81fb088a197c683851f0b2a196402182c5028602d41178179065a00e408240438b2a2a24683862300ae028a002c0a7167a012c1b180bf01722cfc002801f0b6a0b4c02a80650e26026c00f80550096226c59b8043167a0b4c2da8363017e02e459f847d08e611ec59a80ad00aa2cf423c846d0096226c59b8363017e02ec0308187066502ee00f803b00aa2cdc13c81fb094102b6206879f0a3a0d8c60a833108c6060c4c6890502f9026e1af835d1506017404d889b166e23d40bf409b81360b4c2da80a91762030405d409b966a20a414e80d7015a1e7c359825f12ea25ac1a9809b05360a5444640d781761e6c060c437158902de6f28cc280cb01544d04061808609541278c810e3a148419840558e0e2cf416980a70096226c1b180bf003e00ec0fd85950666144c28c80d713ca0184072847b06b602f41ae81d500aa156c06780b704aa093c0bd815280c3012c05f80a701822cd4030889b0e0e278c06b4061988a0db444d8b3d06661464289801f0076165438382d306c607ec4f28a3501ca018400f85b5007607ec2ca80d301ca01a428c8513167a0b4c1b1846308be2634616847d027607541ae8c8100ba20a43758763094e1ba419e82f080c32d3c2ad80cf04aa093c0a7812f06be0d740ea850500ca018206bcb3d0666147c1b840c18e0e2cf4053804b113602fc05c8b3f0666196428f89e506e1029e05c8b3f003e07ec05389050b6a165408a40a78096226c59e80d7009602fc0538571017e012c0538b3d1b5228dc0028021004611f403a847b00ba2cd465788290181035e0bf8b3681830a443b840a7967a226c26c8332809702fc05c8b3f167a0084011801f0182029c06080b9167e007c0fd804b120a16d42ca81148097007c0fd85db00962cdc3838a5f1476044a053c0a7167a0d8c48288f50b6a1c642b8840909b21f8a053c0a7167a0084011898908c608e2060c0bf01722cfc00f80c101b22a0c06b87e1038216540ba871302d1035e5418b3d0e26035a06cc0b9167e02fc59e8a8301b2030400f844f02da037c38984e481bf20f459b40d98e26035e3c58a4481832cf4011801f1206241447f88f507d216d416987191626102454180b4817f2cf445782f715061c4c683801f115e2cf40fd82f705f22a0c2ca8713058a0d2c380822f020902e600f8461012216640b140b793ca27340ac84bc816b29141a58d070a59028e0b38a44812b007c45289a918e2347c5928b3f08c61664048802481171c4c00f803b00e20a043fe407183f60b62014c707071a03aa00fc01f0052012c59b8001107d00a608e8c33003e00a459e85c505ea115c389883f015e000459b8b3904f205fc021851d02c21c8c50e81ab14962cd406480a918ee272c2a480710489007e00f8b37000220fa03acb3d05ee035a00fcb39003e01e40b089a10f86000459f401f80522cf403a865d003e01d459c800704f2010c3898029167a2cfc0578c331382000442e89cb0b5205fc0b081ab0fce037c3fe8b350c3606a46c380a908f603040458135068d01d608e801f812a03d459f80751672006400f860d173e2cd45254095812a02bc20d8262812b001c13c807501162ce4129819d0b52069c6604035806a2cd203ac043012a01d407a8b3f0e2600a459e852b016a0c3c54d8b3918961f9c06f861b1a7a013c0b080a302ae1e5c4ae84f502de1c8a05ac7130fce2cd204ac0b7167209e4288804300522cf417b8c330172001c13c8511008600a459e82f702b6036405a84ef09f6065406081e703c6025416a8a2d0f2e))) (q (q (ReplayFast.packedGroup 6 0x22e41f0888880171d7c13c800b01962cec59b87070f19004e004803c80170014249800b0b2a005c00881051671002e13c8b370502288c01d80050b2a2dac59a800b0026007c019847b06520564375801b1671007e0048005021a000c59c401b882e1c8a005cb35000a142424982c5170e131c0bd84cd04ea09fc08685cf02a5002600289c71671001e0fd8190800b001459a8046800b001c59c8a8300362cf459d8713000a2734004800b01561b744e086cb034a2cdc00f8279167a02f40fd8595066605842508507009608ac12a886b008207b40ea871c803f2a0c003801b167a2cec00289cd0012002c38986cb16721b7459b8279138207ec2da85950666141c12b80d08017001459d871315061a22004c03b000d001659d871300362cf40038b390076165400280c908ee002459d801b167a2ce46788047082e0082004c2f50012001c59c81fb13ca29b401280d2801323e44e080490d4e007a002c00716762ce441f800500da1964011400580362cf40138f011672001c01d8595048e37940058d6d16761c4c43687b30a2e006c7428da500c232f40fd8585028a2cf4541883f103a23d400480231cde0dac5748583110a001434e869b14da00a44568a2911f227046ac8d5b0dc622bc13c89f10b62044452e86570666317c049870b006d00a67a889471bca002c6b68b3b0e2621b43d9851700363a14003803b1b4a018465e8b3d06d639bc574858316721afc7b28dbb150620fc06586970d3a1a6c6738cd5145204fc3718ced11e6187c2af8c3d1a060494054847b0fb601dc1a24005967620fc003803b0b2a1c4c00d8b39005e00140128030804f11ec76b8f011672001c01d8595048e37940058d6d16761c4c43687b30a2e3a146d28061197a16140a28f651ea220fc737836b15d2160c428812b128e30f40988d03024a3de47bd8a2b0e7a2f9c76f8bf71d8211843d282c9112d008e41f891f19e1006e59d8129001635b421f80071b762ce4541883f0e2611147a8801b125e22dc01d8925039a22940118f651dae339c6d28d0710da104c35f81fb029a1ecc53f80fb15f2344c7608cd51cde167c2df8b8d016e37942918453122a04da00dc713000e2ce454188a51a0e07ec2ca85b501a5002e0058b3b000e2ce40fd859513422ce4003883f00362cf445286a10b6a034a005cb3b00161c4c0038b3900f207ec2ca8043051a00ac01488930a3e009c59b4043800e165459c800b009a07ec0218713000e2ce426d85b501a5010e17a8050804f009c02184dc80a3115c2e28b3900f2165412381fb0666007c43d872304ea09fc3e680cf00a216cc2d687f301ba1f8c5a782bd00a501462ca8b3903f6034c04c8c2f09463542026c83f116e35e2005cb391af2001c0288b39000e07ec4f28595001616d4069400b9672001c03c8595048e27844f1868f13ca1c4c0fd883f0d4e369c0c885db0f5217844e689a113ca001c74281011cde3d947a88b3903f61afc2da814d01f60e7c7608de500b6145c66b8533009a062c0b58d5910ca002c0e38ae904862fdc5eb8136809b2ce40fd855b0c3201645a7835908be11a4026405199e223e43ea88af0a3e1c4c59c807903f6165419982470d4e064428385e1007e0cc422f846900a2013629381d30a62074465f402194da0082024c847130a008200fc3330b8a01c2003cb3b009a20fc61981811ada2cec08e8e6f07ae37940038da5107e00046ad842907fa103c28b85bf18661e843018ed711f222bc59b8dbb1ea22364760801f167630cc492401f967a3a141b58cd70a661a0c00f886d130a1f5c53f88231e0202942b48048809b20fc00089a0809330f408f4047967620a438986970a9100be47a8065115e0b740178713003e01244d48e8511ea176c0808e6f135a339c4d589a308fa013c490836900761a4409488af05ee0b7417c82f31246068c4cd8cd5010e03146f2813d185e05640268049115e007c17982f903460bdc3898a83008d01363c883571ea201340dc81bd10c9019600f804911ea176c1b4803f143a118c0c1848500ca031c062859500ce05642ad40678076015c0fd8b3880cb105c59c405781c2030a026ce851b4a10941fe8b730a2e335c2ca881d02822ba42c18f0115063d9452089ef05923b045fb80ed1ef62514500881f0f05011e52083f107f60542017c8f510aa021a010c021011500ae389862080532a04325401b80ca07ec59e802b1e02369474187e1042a05dc45288b70e0e39bc4f28a6d01aa11c4673802f07ae1ebc01189a51dae10946ac84130d2203ec1fe8565063a24ac6f28ec10a8220b400d867715d22fdc76f813917ce1e8c014402b807a3c040328da51d062cf410581f1041e1a6c3fb8cd51cde0f5c1f183fd008e2dcc00080670dca05dc4528c710e0e3d444f280d51dae2ce40fd8023005e03ec3488d591d8224ac6f288c90cee006c3418947024600ac026805680cf000459c8003022d011e45b8b3c807b2cf445b8b34805735b4074401d8d8a232c090401b9ab215346f280651b4a0182001c00302322cfa005c84b1b7637940468cc2800701946d286bf1b7621040fd8de5167617242e78bbd167a13e427d84e1116e2294673842507fa103c28b876500062cec59e88b719ce2cd445284e109f613e403286bf1bca17242e78bbd1e02369474188ff13c221c436289d90252) (ReplayFast.packedGroup 4 0x1c59c81fb0cb204144c4836f1386196a001c0030027001405e8007114a2fac2498b37025a09e41ce890709f6040a001c009000a003c00b802d010a0dbc41f8493000e2ce432c8003038a21fc32d8d250039000e004803b0b2a07fc0ac86eb066e000a005cb3704f2241c51e40078076001c59b8089000a124c0314007800a002400d800700062ce2003c49905ee006c59d80150df61424249800b0076165427d84eb003e068c03e8013000e2ce2009cb35017a156c0ef8865045e1ba4162834710d6013c4908a890ef21dac30d8d3d1671001e00a8b3b105200240098b3f116e00ec24985950932007c0d1807d003613ac27d800b000e041403a886500ba1ba431b401f80662cd4525401b822e2ce200ac015166a20240ae8b38802b004c59f8b3b1b522cf400488b68027001424980910b2a142423081490592004c17b88d519c1004e59d800509261c5c0ac82c90a122e1c2ca814908c220fc048800b167a006c0098011060600e43ad8339039e05e401a40139676001441f84930e2e05641648509170e16540a484610122002c2f288b902f6007c00a80450025007e2308091000a124c38b8159059216540a48509001617ec0b9803f19ca01bc077401b800a124c38b815905921184048801b0012002c01c88b71995006e2f2810901b6)) (q (ReplayFast.packedGroup 3 0x142c41f8007057a0024005400180060054002883f001a1e5c0078001107d003e00783291ba6055a007c08500090036006800f002200040964015966e005441f400382be20fa000c0030001005600180008027000c02a400b80062172004c00301f9001e05780039676000c0038b350d2e20a4519400780062cd434b88290015000e59c8003167a11ec5258005092600ec2ca81fb048e045c083805f0b92002454d80068013142417b833300120d1c2838b9f0832108413a83d31685002617b85090076165412381fb000e006420b803f06d20edc25880568007000c0078012800700240018891107e266400284930b2a) (ReplayFast.packedGroup 0 0x2cec59c800500021254009801502c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000000004480001000000000000060008020000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000000004480001000000000000060008020000420000020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000004480001000000000000060008020000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 77, 87, 101, 102, 156, 175, 178, 182, 219, 231, 235, 250] 0x400088008000000004480001000000000000060008020000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
