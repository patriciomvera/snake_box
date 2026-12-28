import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31dc6434307989a315a00fc303003f007c617430386060c1e1828c1886070c0c183c2db18110c0e180830386062fe2007c129001d0c06094830186022f9a094c129060f0c345e9412982520c1e008830785fe0c1e5de8307977e0c1e5da8307976e0c1e5d3830797260c1e5c6830795d62e3a007c00f060f0c04183c303060f007c183c305060f0b6c183cc73060f3134183cc57060f31c4183cc5b060f2f9c183cbf9060f3024183cc19060f30bc183cc47060f30a4183cc2b060f307c183cc17060f301c183cbf7060f2f94183cbdd060f02ec560401f803e0c1e1828c1a803f007c183c2db1815007e181801f803e2fea181c30106070c5c5f5430186020c0e1868bd4860304a4180c307178504a6008812986062ea2008cba100230b3c5d1400f801e00466268c58801f0044007c317001f007c007c305001f0b6c007c30d001f0c0c007cc49001f312c007cc35001f30dc007c129001f2f54007cbeb001f2fec007cc0b001f306c007cc2d001f30bc007cc21001f3064007cc09001f2fe4007cbe7001f2f4c007c00f06032ea4180cbbd06032edc180c62f157d003e5d0800f801e2e8a094c30702530c0c094cbc102532f0c094cbb702532ea4094c129174500461808011860a004616d8011803e004618b8011861a004618380118606004617f8011986200466198011983e004660d8011981600465fd801197d200465f5801197ba00465ea8011978200465e18011976a00465d5801180220c6e5c68b92862f0c3418bc31717ad0c365e5830d85aa2f32180c30506030c0460e4305981e0c160018c1086030b6c180c30118190b6e5ff82db85b63002180c01f06030c045fe401f863a007e18b801f97da007e5f7801f97ba007e5eb801f9796007e00f8bcc86030c04182c31d17e10c06182830186022f6a182c30d060b0c145e4430d86360c361868bb286370c7c18dc31b173d0c7e7c9831f9f222e2a18ec301063b0c5c5ec4301860a0c061808bc6860b0c34182c30517610c3618d830d861a2e7218dcf9106373e3c5c4431786020c5e1838bc486030c14180c301175d0c161868305860a2e6a186cf8f061b3e345c3430786020c1e1818bac86030c14180c30117310c167c683059f162e12181c30106070bfc5cb43019f160c067c48b8285ff3e2417fcf8717010bee17d8f4c85fb3d2c17dcacf1e91002e0058e0685f3002c70242f38016380a178c00b1c010bbe0058dfe85db37f4005cac71bf50026004800b9692002a175c00905d72d1c00540078012001e5a2800a800b0014003cb3b000d0ba600282e99672001a172c00505cb2cdc00342e380120b8e586800a80070014001cb03000d0006000800395fa000a16fc00105bf2bec00142dd80020b7657c800285b7000416dcaf700050b5600082d595e6000a167c001059f2bbc00142cd95a20b365648ae2858b2b3c162cac715c10b0e56482c395a22b7a160cac705832b3c56e42bd9346002a15dc9a100150ade4cf800a856b267400542b19336002a157c99900150a964cb800a8543264c005429f92d2002a14cc96500150a5e4b1800a851b257c005428792ba002a13dc95b001509de4aa800a84db2544005426b929e002a133c94d00150996005826592920022131c00b04c7251c004425d801609764a2800884b7002c12dc9430011095e00582579282002212ac8e9000d09464738006849b2394003422f91c2001a111c8df000d088646e8006843f22e4003421b916e001a10bc8b3000d0846458800683db22bc00341df915a001a0eec8ab000d076e453800683b3228c00341d3913e001a0e6c899000d072600381c9912a00120e3c007038f224c00241bb800e06ee4488004835f21c400141a790de000a0d2c86d0005068e435800283171c4c001417f8d0a002a0bec683001505ee340800a82f319fc00541778cfa002a0b7c67b001505a633c800a82cf19dc00541618ce6002a0adc6590005055632b800282a717f400341518bf2001a0a4c5f5000d05162f88006828317b400141318ba6000a097c5b7000504b62d98002825716c400141298b5a000a093c433001104962188008824710bc00441218856002208ec4290011046e2138008823310940044117881e002208ac40d00110446204800881ef101400440f588060022079c3f7001103c61fa800881df0fc400440ed801203b61f7800a81bb002406ec3eb0015036e00480db87ce002a06cc36b0009035e1b3800481ab0d9400240d386c6001205fc361000902b61ae800481430d14002409d8682001204dc33f0009025e19e800481130cec002408786720012042c3370009020e199800481030cbc002407f865a001203ec32b000901ee193800480f30c940024077800a01de191800680eb001403ac321000d01ce0028073863e001a038c00500e30c74003406f800a01be18d800680db0c0c000406b85fe0002032c2fd0001016e0bf800080b305f4000405782f6000202ac1790001014e0bb800080a303d4004404f81e60022026c0ef0011012e076800880830374000403b81b6000201cc0d9000100d606980008067021c002403181060012017c081000900b603f8004805701ec002402980f20012013c0710001009603680008047015c000402180a6000200fc04f0001005602680008027012c000400f80620002006c0250001) (ReplayFast.packedGroup 6 0x9ca27dc9d709f72744166437195aa0dc61b884fb89be148227ccac309f3094c0f1c1e3158513de2918ad48987130c75a44f189863aca260c4c11e2513362608f148993130c75b44c789863ae2262c4c11e2d130e75784c385d23ac2260cf0f09830bac78844b595aa12d61b884b58a4212d606983de89670e34259c37107bd11362268ecc8963113476544a7889a3b3a252c44d1da1126e0c4849b8e3e04f21bcc3790661121e5048487941606da1fcc3f9090f2884243c48715ad126656a84998372126610c852087f7001c1fd449595aa125619884958a42124e06c82c089231f0c3ff448f8e3e27e20f5c1eb15851236172848d88ba0cc2245c45f036d0b5e16b8aca890f0ba4243c395068d11de5048477942211d628d8ad485a70b4c56544738f4a11ce3de87fe88e3260c238c985026d11be562846d8f961ffa041cad70107020c236c0850aa511662908ad488af053422bc43702d911560b9845584260702228c8f108a323dc16141f383e611460c681c0889b3b1c226c0051d91112e11e827882330464225c12302e1111608d8445824a05c2150c18d03850a5e4fd829793f20a5e14b82a185420b32219ca07086723f44544431956a2b5a217c093085f181c217c0c7085b018455e442b88ba146a211c007084726d4211442795ae109e558842784a22ada108c237042308c4108c23904230844213c977084d10a608882c4884f109c214c0e51581109e56b84279586109e51084279412109e52c8427967e109e55f8427919e109e205842794ba109e55a8427922e109e11084279582109e1ef84278702109e4d98a98884720544ac43c987b60f261ec83c981360f2605682c0842308e4108c231042308dc108c18504232b0c108cad70423109c108ca5d0423108c108c21107930b341e4ca09079328841e4c3c9085325b452c442581ce2b021e4cad707932b0c1e4ca210793102c55f42118402084656b8211941208465618211944208461e482118e56084620682118efa08462128211827608462108211883e084652c8211959608461088429918a0b0a213c423084f2b5c213ca09084f2b0c213ca21084f2adc213c9d3084f0b34213c3c9084f1034213c42708531084214c41f08532964214cacb0853235455f4427840204ea212c615157d108e56b84239586108e510842394b6108e4e68ab6881f242c161440d95861036395840d8d721dfa205cac308172324205c8bf08130b0c204c72d081318543be44078d620b32202cad7080b2a64202c92f1569100e52e8ab4880308c4200c24b06590ffe36d83ff8dc20b321fec5a715790fe651583f994460fe656183f989222b5a1fbc69f07ef1a3416643f595aa0fd65048a9687e7117c1f9c46507e32a5c56a43ef82e20fb60a383ed829a0b121f5c11307d7105409d43e981760fa6105817287cf2b041f3c8fb07cf23e41f3c0cb07cb019c56643d7957e0f5e30a83d78c0619121eac55515ad0f4e17582c487a30d441e8c34b05810f364e983cd92da27fa022cabf008b00f4022c045079b2af41e6c6070c7d0f2e2a98ad687932b0c1e4c6a907931cac3bf43c784020f1e21084d0878b2b141e2c32f0ff10f0e07283c381d20efe3fc8ac485b30b6456543bd9f0a3e52000c0011d110eee0008e868773000474243b780023a0a1d9c0011d010c1e1838d4087630c1c69f43af860e34f21d6c3071a750eae1838d38874f0c1c69b400f801e333a18dc31b19750e9618d8cb886df0c6c65b436b863632d21b4c31b19650c5e18b8c9486cf0c5c6494365862e32421b1c317191d0d8618b8c8c803f007c6424303860631aa180c30118810d7e1808c3e86430c84612435d8642308a182c30518290d161828c1285b70b6c602434385b6300a094c12917e90c7618e8be286830c745f0430d861a2f4219fc30d179d00460088ba6867b00445d242ff85fe2e5219dc2ff17250ce67c38b7e866f2b3c2784335959e125214dcac705350cce55e8333802e0cce5728018865f19a455f432d8ffe2b120f4c1e915850cae43c832b93b22802194c0930653023c194c63f064f171455e432587b20c9604183dc864721fc191c9bf13f10c7e52f8a92800339f4000c0011cfd0c1e699830785be34d200fc303003f31bc00fc01f060d0c0e180830386060c7a00fc303003f007c623430186420c061808c2686070c04181c30318550c8660f83219842024e560809381260c8655e83218c162afa18fcc43063f313462a430186020c7e1828c1686030c0418fc2db180d0c06094830186022fda094c31d025304a45f2431d97ba0c765ef806980d22b02007c31b001f003c65e431b995e0c6e1718cb0801f003c18dc01f06370c0c18dccab0637326c18dcc4d06370c6c18ecc57063b311418ecc47063b30dc18ecc29063b308418ec62d157d0c6e18b831b801e0c6e094831b86020c6e16d831b86060c6e182831b99560c6e626831b995a0c6e64a831b98ee0c6e642831b98da0c6e18d831d97ca0c765fb831d863a0c7e603831f982e30aa18ec129063b0c0418ec2db063b0c1418ecc99063b31b418ecc6f063b316c18ecc55063b310c18ec31b063b2f9418ecbf7063b301c18ecc17063b309c18ecc1f063b02dc560431b98b60c6e64c831b97ba0c6e05c8ac0801f0c5c007c00f192d0c5e644831785ba322a007c00f062f)) (q (ReplayFast.packedGroup 6 0x17ce2fa85f388ca17ce2f985f793fe17de21085f783fe134a2f9cacd0be72b042f9c34b0be70d5c2f9c5670be72b2c2f9c0cf0be720242f945f5944217d62f38ac28b6f2b042dbc37f0b6f0e0c2dbc58f0b6f16bc2dbc0e90b6f0e842db45f380d2217a2dcc2bd0b730a942dccac10b730dfc2dcc3830b732af42dcc58f0b730ad42dcc5af0b730aec2dcc14f0b7303a42dcc59d0b7317b42dcc3a10b6f0dec2dbc3730b6f0f6c2dbc5b90b6f0d2c2dbcb270b6d17c61bf85f1870617c62c785f18b5e17c61bd85f186e617c607485f1811a17c616085f1873217c61a583da8b2b2b042cac0610b290d4e56283538b3a0d4e2b283538fe20d4e560835381d20d4a2f7cad70bdf291455b45ed956e2b5a2f5c35707b110ce40984328bcf06342f3c1f10381177e01b81368baf07c40df4353854a0d4e15a835386a6175e29a85d79596175e2d885d78bae177a2f0cad90bc300dc09c42b39c120ace40b8e0a854f386c153ce1d054f0a9c159c2b315b1177e2c385df87220f722ebc5b10bad177656685dd80d2177603085db90c617664048abc86a70a941a9c2b506a5169e0c18ad886a701bc1a9cac106a716cc1a9c06906a7019c1a9c06106a72b341a9c3530b4f16bc4fe4353957a0d4e172835387ba0d4e1ec835387420d4e1a985a7869e169e56b85a7957e169e56585a7922e169e48d85a78b8a169e40485a78586169e30085a78c86169e0a885a68ba71fc42e9c5650ba716742e9c2a50ba70ad42e9c7b10ba71eb42e945d78732175e1a483e08ba72b042e9c0e90ba7174c2ebc5af13f917560c685d583e207022e9cac10ba72b542e9c3810ba70f742e9c3250ba70e442e9c5870ba702542e9c46b0ba7126406645879582161e2b385878582161e04680cc8acb0ad42b2c2bb0acb15942c3cac50b0f03ac2c3c5870ba709cc2e9cb1304e117461c085d18706174656a85d196ce2a62016cac1005b0e04016c34f005b1644016c0cd005b089c016c22d005b1394016c02d0581173e1a483da8b930f742e4c3d90b930d3c2b545b18b5e27f22b2c59d0acb1fc42b2c7e90acb2b042b2c0e90acb16c42b2c2bb0acb0ad42b2c5850acb0a942b2c14f0acb15942e4c4e10b932b542e4c7af0b9317244fe458f8b1e16222e5c08703cd172656085c98b7e172627585c98b5e17262dc85c987ba17261ec85c98ad617262da85c980f2172606685c9843206e22dcc5bf0b730dfc2dcc37b0b732b342dcc5b90b930f6c2e4c2c10b930d242e4c87d159516fe0cb85bf815608b22dcc3950b7315ac2dcc5670b73065c1164565829e15962d885658576159615a85658b0a15965608565854a159611385658aca16e64fe85b98a6a16e62d785b9959616e62c885b987b616e61ec85b986f615aa2d8c2b50b630a942d8c9fd0b630ad42d8c2a50b630aec2d8c14f0b6316bc2d8c5850b632c9c2d8cac10b6316c42dcc37f0b730dcc2dcc37b0b732b342dcc5b90b7f0f6c2dfc5b70b7f0d242dfc87d159516de2b385b78b6e0b022dcc3950b7315ac2dcc5670b6f065c11245b1964e16c656085b187ba16c61ec85b1864a16c62d885b7959616de2d985b780ce16de43e8acc8b6b02342dac0950ad516ce56085b38a2e16ce06585b3812a159a2d8cac10b630d3c2d8c5910b6315ac2d8c0cd0b632c0411245af862616be29a8aca8b5b18542d6c623058516ae27582c08b432b142d0c9fd0b4306242d0c1fb04dd167615d859d854a167649d859d96161676499859d856a16762ce85a18cce2afa2cecac50b3b161c2cec2710b3b06244fe459b80d2166e03385888b2f018c2cac08f0a2d16461a48591869e159a2c7cacd0b1f2d64432458d95ae1636559858d96d22ae22c5ca9315a916264308acc8b0f08dc2c3c2390b0b2acc56b45838a2e160e0478abc8aff190455f455b8496156a2bdca9515a915c63e58571831a2b0a2b5c38d0ad70e5416045698efe2b0a073c7ff01cf200c073c0e704f10cbe1978569870203322b3c0ab0acf02c41604565844e1596019822a81fb042c07ec0fd0589147e28f8ad48ac72b142b1c32f0ff915860c681be8abf20d42afc83f15b51576566855d844215761268864808b18fc022c0450abb174456542538702145a121c24304a7094c2aecac50ab71f34561455980ce031a2aac8bd0aab231c1614553958a154e072826e8a9726ec54745498fa615263e585499586152607e8549833607aa081c1030a93042456c45458f4614fe3e187fc8913122429fca33158514e6560853980c6032229bc50d0a6f27ec29bc9fd0a6f25b429bc9ab0599045e08b82c48a6b27fc29acb7313f9148e560852380c2148e1c080c689db110c276c43f09db148c4fc44e789ce13b62768ad689cf2984273c4e715a90bd617a8acc8a67033c56045318c922afa297c50d0a5f13ec1ea452b872a14ae1ed852b8a5614b64418acc8a570c3c1ed41e783ce2b0a294cac30a5300b4294c02903cd10ae2158ad48a4f1c6c293c72302d5148e43f8acc8a3b2b5c28eca210a3b1f2c55b451b8702146a11ecad7047b08f428ec47d079514660b5851982e61466025851982420b1228bc0c71581144e34885138e621d82288cad70a23297c288c7c3156d143e11b82788a1b274c286c9cd059907960f28ac2880f1aa4203450b958a142638d87f88a0320242cf44fd846e) (ReplayFast.packedGroup 6 0x18de7a7863788ca3d4215ecf57057b3d6415ec2bd0913122456b462f870218be1c1858a818f1804161401d95820076065801d818e007657f801c80f72604500401d87b200761ee801d864a007603d801d81aa0b0200dc01d00372bb400d461b83ea09e2082c10f020b041456c460b9c12182e4058e0a80ef386c03bce1d00ef207403bc81b15b501c603b807180ea01c603885868bf72b0c2fdc09b0bf7025c0f045f989b217e659084ce8bb71df456145a18582168604b84da84e309c4562459d800a0b0a2c0c21b0585067e397819f833e2b0a15ecf57057b11fc7ac42b595820ad656682b581960ad606682b580d20ad657685da854b2b04152c5dd019509767be8f7e836707e40d9c47d09ad033e0678ac081ff2b5c07fc51d01ff159407fcac501ff1f6413840e984420b0a067c2bb019f0af4067c2b5019f0a94067c0cf01d30c3c074c9fd01d303a407fc1b301ff053c07fc0ff04bb0c3c12ec9fd04bb062412eca0104bb108412ec1ff04bb0fcc12ec17304bb177412ecacb04bb2cc426740ff856a03fe15280ff861e03fe4fe80ff940203fe07480ff836603fe0c480ff829e03fe07f825d8b3a097615e825d857609764c0825d95960976598825d86160976566825d84ba16065048581940e16065058581947a16060a085818b42160655e858182e616063f685818b1e160603485818bda16061c1858190c616061ef8581902e16061c68581872a16062da8581819a160619885818372160601982c084bb03a412ec59d04bb0ad412ec2a504bb0c3c12eca0104bb260412ecacb04bb2cc412ec0ff04bb0aec12ec0cf04bb2a6c12ec38304bb0f7c12ec30b04bb2b3412ec8fd04bb0fc412ec2bd04bb0c4412ec30904bb27f412ec1b304bb062412ec14f04bb2d8412ec42104bb002412ec59504bb17ec12ecabd04bb05c412ec17304bb10ec12ec51504bb01a412ec05d04bb218c12ec25d0b03205c2c0c1f10b032b0c2c0c51d0b030e542c0c5b50b0303342c0c3790acd14b63218abe893316b456141b38e3a06ce38d81b3958a182a07fcad501ff03a407fc2b501ff0a9407fc30f01ff27f407fca0101ff2d8407fc42101ff167407fc2bd01ff0aec07fc14f01ff1bbc07fc18901ff06cc07fc5fb01ff05c407fc17301ff10ec07fc05d01ff017c07fc5dd01ff2b5407fcacb01ff2cc407fc25701ff0c2407fc38101ff002407fc3df01ff097407fc1f101ff2b0c07fc51d01ff12cc07fc39501ff16d407fc0cd01ff126407fc46b0b0d03ee07f80fb81f62b6212ec13304bb04ec12ec03704bb03f412ecac304bb147412ec39f04bb2b6412ec10504bb03ec162425783fe17e20d9c2bd03670a940d9c30f03672b540d9c14f03670ad40d9c9fd03671bbc0d9c18903670e040d9ca0103672d840d9c4210367033c0d9c59d03670aec0d9c25d0367095c0d9c52d03672b140d9c7ed036706cc2c0c1730b0301a42c0c0670b0317742c0c59b0b032b342c0c98f0b03218c2c0c9910b03074c2c0c5810c37241430dc9010c37088430dc5850c37138430dc3f30a4106ce15a81b3854a06ce18781b393fa06ce50081b396c206ce37781b3831206ce29681b3958a06ce21081b3930206ce56581b3966206ce0a781b395aa06ce07481b38b3a06ce15a81b3857606ce00481b38366186e30d862f8a3a18be561862f82e218be09d862f887603f230fc4690c3f03f409d461b95aa186e1c0861b87be186e259861b872a186e30d861f88d6161a30dcad50c370e0430dc4e10a4106ce56a81b3870206ce0d9861b8a42186e270861b856a186e15d861b8a3a186e0f88ac28a5b03a4296c7f70a5b09bc1004101820214b608982c4861f0c3c296461393fa18465b08a008c17080413745fb8bf62b12067c78b019d18160db860583821816235860583220b022fecad50bfb2b042fec5210bfb034c2fec2c10bfb02342fec0cd0bfb00cc0dc45fb83f617ee0c285528bf3117c26745f7930627fa2b2c56515ad0506030817281d730d4075c625186d033e0a080cf819e03aa2faccd10beb1acc66940eb831203ae3fa80eb81d617d613781fc8bbb019c2ee45f3884227fa2f8caed0195174e56685d390c2174e5b8885e8b5f0dcc2d7c37b058105561cc85ce8283033c0a0c0eb028316740a0c2a502830ad40a0c2bb028327f40a0c535028316bc0a0cacb028305040aac35702ab0f640aac5d1158105060a081548b3f167c55e45b7812616de04785b7957e16de55e85b78c3a16de2de86428acb28842f642a395ae0a8e24485ec82ab033c0aac7f502ab03ac0aac56502ab0554151c59d05471bcc151435395322b52151c66b05471edc151c66f054729cc3dc40cf8aca033e15a80cf854a033e15d80cf958a033e3f880cf8fd2033e56080cf81d2033e2e980cf829e033e1a980cf8ba2033e1bf80cf86f6033e56680cf8b6e033e03080cf811e033e06782a382e60a8e05382a3815e0a8e2b382a393fa0a8e29a82a393fe0a8e44182a395960a8e2c882a285570b44155cae905b10a8e21082a395960a8e01e82a383060a8e0c382a385a20a8e15182ab85562b622dcc30d063916de56085b786f616de15285b7870216de15d85b795aa16de1c185b7953216de1bf85b7829e16de07485b78b3a16de15a85b7857a16de55e85b78be216de2dc85b78b6e17ce56b85f38912))) (q (q (ReplayFast.packedGroup 6 0xd7231bcd8b05b70b6c6b645b99ae20b6e16d8d5689e30b6c6ad43079a620c1a1a2cd2b06890d0e69383428683348c1a0433f89e20cfa19ecd1f067d0b6e16d833c89e3348416dc2db1a09133668482db85b633aa264ccef05b70b6c66a44c799b20b6e16d8cc0898b0b6c66243a5994a0e921b7cca306dd0dae262836a8643327c1b542db85b60c82262c2db19410d9e641836686cb32041b244c398fe0d921b1c4c306c50c1663d836285b70b6c18244c398fa0b6e16d8c5e86030b6c63142ff86020bfa1afc35f05fd0b6e62782db85b630e2008c0110b710ef67c183bc86732dec19c42fd96fa0ce217dc2fb0d510af617e82bc85f70bec35542fd85fa18da260c4c10d6112c625886e6894f129c31d44c189821aca258c4b10dd1129e25386408983130c26244b189621332253c4a70981130e78186ba89633c0437544a79dfe190a252c4a50d79113622686be87630ec432443af875e1bb2252c4c70949113626184a687630ec422643af875e12c2263c4c71d89130e2618ec287630ec476043af875e3afa263c64f098d130e32684c887630ec426143af875e13c2327cea10d85193674f86c487633a7432643af9d361bba176cde505d90eb636686ac87571b5436343a78db61b221b4c6fb0de908e637e823886c31bcc1b0cdad0df10d766c386fe860f0c1c357434587621b8a1a1c3af0dc90d061d68706867f0eac385433d8c9e0cf668e83a6864332741b4430598f20d82094c12906410b6e16d835c825304a418242db867a0d12094c12905b50cf61a1833d97e60cf61a0833d97720cfa19cc33d06730ce45c8435986b21dae33c8aca81cf039c13a402d869200b2202c40515a91a0e35086828a4719a429142538cd2094a197c32f158101160228abe8d0f26ec343451b8a362b522a2c545158910ce17284328ac703942b1454b8f62152a2e8c5d10c5d11ce2398ac486f30b941bc401b80362af21b6c00506d903e617180f883c30784561454f8a9e2b5a38ac7fd15890b7e16f87148ecb2004562465d8ff62b1216ec2dd0cb90b461688aca8eb72ac456b401980322af23acc77915851d463c08ac28e9f1dfc56147418ef62b0a39fca8f15a90cd623f83348e7b001447645ff90be2b322ddc0030bfd0b3e16785ba81bf0b7406f434785d20d1a2a8c55115ad15362a68ad68aaf155c56b473b90c62b3239cc86515991cde003895884eb09d4562426f84de2b12139c273158916a62d48abc8b4b169455e40cb81962b0231fc63f157d191e3238abe819b033456042f785ee2b32198c2e5066103260648ac08c8b191455f4017802e2af2397c82f15951c9e4168aca8e4b20a4565419383261c9639e8ac28e33171c55f471390ba2b32332c9f90ccb19944fe471185ca22a2387ca5f15ad1c364ec870d93b62b6a244c98713f111fe23f848888230bac208418185be0602008c0111775193e3278d468e17193c6a447078c9e352a382cd9d1b411c0e6ce8da28dff36746cf46fd9b86372237dcdc31b951be66e18dc6847308e46ec46f58472376a379c2391bad19363268ea88ddf193475346498c923b62376c6491dad190e3218f088dd7190c78546418c823c72374c6411e3d18ee31d8f268dcf18ec79446378c6e3d4a15ec2bd1eb51b963278d4c8dc7193c6a746e19b3a369236fcd9d1b4d1b766ce8da88db7370c6e646d59b86373a366cdc31ba11b2611c8ddc8d8f08e46ef46c58c9a3aaa361c64d1d591afe3248eda8d7b192476e46bb8c863c32359c6411e411ac631d8f2a8d5f193c6a846ad8472378231cc6391edd007e00f8cca8d5718dc7aa46a9857a3d72007c00f19cd1a9e20a86a7821604ea352c44f0d4b114c162469580d21a56033869580c21a565668695957a1a56404869591f22172349c9bd0d2726e4349c3e502d91a1e4de868793721a1e1f2816a8d0b018428c4683901e1a0e4db89588d0315d4340c56f15b519fe033867f887e05aa33ec567045107b64dd81ed8e3627e20eecad703bb07740f6c1ed156919ee351867b8d220b3233cc8d9157d123e4c1848e8b072b042c1c0690b0717a42c146778b862af233aca2115ad19ce0f78673846209d2338ca21156919be27182c48cdb26e4566466b8d2e19ae349866b957a19ae030816c8ccb25ec286465b89c22b5a32cc08d0581195e34d84228cab06540df45a38b462af211fc23f0cab1f6456146518402194620f84ce8677133c19dc42113f10c76560831d81560c7604680c88637170c18dc5c7063706140994317880e1dfa186c56b15ad0bfe6268c52801f003c00fc31b003f007c17fc30105ff0c8417fc30505ff0b6c17fc12905ff0c7417fc30d05ff004417fcbbb05ff2edc17fc2ff062f2af418bc03f17690bfe00f82ff86020bfe19082ff860a0bfe16d82ff82520bfe18e82ff861a0bfe00882ff97760bfe5db82ff957e0bfe2e38bb4803f007c17fc30305ff3134629401f803e0bfe65482ff86ce0bfe63b8c828023004417fc2ff062f0ce418bcb7d062f2dec18bc33b062f2e3418bcae7171d007e18b801f98ee007a327cd430c9f06246a242398c9e08e656282399baa08e611c8dd28c9f3754327c55b1ba51936751864d85ca3a92324cac10c933b54324c3831da5190e7828643800e3c1a320cf1b0c83108478c463b9e4618ee0048f248c733dac31cc4e71ed1) (ReplayFast.packedGroup 6 0x1cec0e6c1cd0dd3088c161455d95861576333855d8cd21576560855d870215761ac855d87b21576187855d8c6a15760c4855d8cfe15763f6855d89ce157609d855d8c82157620a855d95961576374855d8e5a15762aa855d89c215761f7855d8aba1bbe27f86ef88621bae23f84d48dd3176c374c47f0dd306d426a411f888a047e07e811f8202047e3a8811f8eb2047e0b3811f88fe047e375811f823e1ba620a86e989aa1ba627f83ee8d870b1c361cac10d871bdc361c1890d8719fc361cacd0d871fb4361c6690d87199c361c6c30dd31bb4374c03f0dd307fc37446ed82721bb658a813c8d872b04361c6f70d870624361c67f0d872b34361c4450d8703f4361c1010d871b0c376c6ed0ddf18cc377c1ff0ddd157e1ab855f9596157e1a5855f959a157e560855f87a2157e27a855f8056157e55e855f856a157e2af867a8ddf2b0c377c1890ddf139c377c1330ddf1bbc37ac1670deb1d9c37ac4e10deb2b5c37ac5ed0deb27c437ac9ef0deb143437ac7250deb1a8c379c03d15791bbe2b486ef88fe1bbe0da84d68ddb1114376c0fd0ddb0404376c0930ddb1d44376c7590ddb059c376c47f0ddb1394376c52d0ddb1bac376c34b0ddb0d5c376c4f50ddb0c9c56546eb89c21bae56b86eb888a1bae07e86eb95861bae1c086eb89ce1bae26c86eb87be1bae1ec86eb89fe1bae03286eb82e21bae0b586eb87de1bae00a86eb80a61bae03086eb80be1bae08786eb95b21bae55e86eb87461bae35186eb8a1a1632361c4210d87107c361c4150d872b2c361c6850d8721f4361cabd0ce7171439242c795820b1e37b82c783120b1e33f82c78fda0b1e33382c787020b1e33482c789ce0b1e16386738ce61b0e1ac86c3948e1b0e1ec86c388161b0e18786c38aba1b0e27084308ce72b04339c6f70ce70624339c67f0ce72b34339c4450ce719cc361c1010d871b0c375c03f0dd707fc374c1890dd304ec374c6410dd31084374cacb0dcf21f439246c382721b0e265813c8d7f024c35fc03f0a5919ce3f686738ce61afe3a386bf948215a2339c7ed0ce713cc339cac30ce72b04339c6690ce7199c339c4e70ce71afc339c7670ce719cc52c46bf95861afe1c086bf8ad21afe51086bf811a1afe04a86bf95ae1a0e26f84f08ce71384339c9ef0a3919060c4864189361906578813a89e72b0c279c75909e7288432d403f807e13ce38c8abc858f1bdc163c189058f1114163c0fd058f2b04163c667058f0e04163c669058f13cc163c3d9058f07c4163415382a60b0a279c6f709e70624279cac109e70e04279c67f09e72b34279c35909e713cc1ab4637825a14b2279cacb09e721f4279c98109e513d604584f581220b02163c723058f04f4163c13b058f1084163c2c709eb13d4565407580ea18de039863783f218de1e885b9890a135227ac72309eb0c3c27ac8d509eb13cc27ac2c909eb0b2c09c44f38e4613ce38d84f38cd213ce56084f38e4a13ce2e284f3957a13ce57684f3819613ce10e817289e315ac266c3d107bd132655f84c98b9a15fa1d9c3b31d1d08e611c8e58898f38ec72c44c59c1e38821b0ce0f1c4d0bb61b082ec86d735bc320435d9ade0d7219ec33d1ab10d8e6768d068643330c66b430599863372177c30506410b6e31b82398b7208e627a823985b608e6177823984720cfe279833f89e20cfe266833f867e0d8e2648363898e0c06262830186d60c061808362863325e4341430186020c622a5c673158904a62a58ad480230044094435f80220d7a17fc01105fd1af600886e68c6f004436145b980221afa27ac0110d790b6e00882da85df00441774239802208e2279c0110c6d13c600885b8899b0044278433f80220cfa264c0110999131e00884c8898b0044263436b802213121b1c01106d50c66008836286030044180425984b20c6224bc4f509e50c0e27a849685ff0bfc18146e785fe31921afc35f0dcd04a60948c608dcf04a4633430182520c0231cc6391eed1b363668f7685f73d0417d44c19e7e0bea252c4c11e691136252844c8dcb129477540019cca0002364ce650d911b8e73186c88dc338cc72546bb9c663932005c00b1c311aae35d8e18875b1aac1d646b18d561ac2354c6a90d611b7e6b38d7e8dbb359c6c043079a320c1a007c00f19fd0d9e0078cfc86070c0c1b341298252314236dcf7b1efd0ce65c6833885fb2e3417e44b189623cca253c4a71e6111362268eec8dab113477343b187623b921d7c3af1dc504a60948c3a85ff04a417f46399ece18e2366cf650c710bee7a382fa857b3d1415e44c19df61302252ce990949000673d80008d9339e400043bb9cee0eea363ce7507750ee673983b88d8b39c41dc43b79cda0eda1d9ce6b07651b0e3618e548d7f1afc71e46c38d7e38e235ec6bd1c451afe35e8e1e85b70b6c70846bd85b63832005cdf900151aee6fb800a85f337d417c46b39be60be2179cdef05e50bc66f582f085df1acc17742ed9bce0bba16dc2db05d91ace16d8de8875b37041d646b19b7e0eb21d5cdbd07551abe6dd83aa874f36e41d346ad9b6e0e9a1b4cdb306d108e6356823886c336bc11c42db85b60d82356c2db1b611aae6cd86dc8d53366436e464f9b2e1b7a326cd950dbd19266c986e08c87364437046419b1e1c0a31dcd8d0e0518de31b870486bb362438242db85b6)) (q (ReplayFast.packedGroup 6 0xa7c339cac30ce71c9c339c41f058d137e56b84df9582137e1c084df87b2137e18784df8886137e38084df87a6137e1e384df865a137e56584df830a137e0b584df8a76137e4e984df92de27ea25fc1f915850a5e08f829788860a5e380829795820a5e273829789c20a5e56b8297897e0a5e3f6829793ea0a5e0c4829793d60a5e14b84df82d6137e22284df8bda137e20f84df8a76137e51784df858e2b0a25fc11f097f020425fc4e1097f2b5c25fc667097f110c25fc701097f2b0425fc381097f19a425fc3d3097f2b2c25fc529097f0f1c25fc32d097f061425fc16b097f018425fc53b097f2af425fc96f0ce50f1e22183c78e020f1e56083c789c60f1e1fb83c78f860f1e56183c783f20f1e20083c783060f1e56683c793520f1e1e384bf8dea12fe35383ee87a70d5c1e9c41f04ad0c9e2b3822c852f2b2c14bc189052f27cc14bc16b052f1c9414bc061064d02063338081823e02062218081958202061c080818cd20206040829786b20a5e46a829787b20a5e565829786160a5e566829793720a5e0da847481032b04040c3810103047c040c443010311dc040c701010319a4040c081052f2b5c14bc26d052f14ec14bc16b052f061414bc18907a509b64b6826d943a2962040c66701032b04040c381010319a4040c4df01031374040c08104db2b2c136c98104db14a4136c72504db1714136cabd04db022c136c09109e10206560808187020206221808188ee0206136808186ae02062f5808181020a5e1ef829786120a5e187829786160a5e188829780ba0a5e29d8297873e0a5e566829784c60a5e175829792da0a5e4dc8297858a0a5e52c8297852e12fe23a84bf81f612fe25f86408a77018429dc0670a7502060658081803a02060158081861602065988081959a02061ef8081937202062b58081810211d229dcacd0a772af429dc9a90cf50f4e22183d38e020f4e56083d388de0f4e19683d395860f4e27183d38f860f4e20083d383060f4e56683d393520f4e1e383d38dea0f4e0b583d387de0f4e03083d385d61bba1e3c16d078f01841e3c0bb078f2af41e3c22d078f19ec1e3c19b07a5060e560818380ce060e33f81838dea05b208fc667023f2b0408fc381023f19a408fc11f0307060c1e3c359078f0f641e3c621078f0c3c1e3c2d5078f10844fc42d595820b561c082d587b20b5618782d587be0b5616a83c793f20f1e4fe83c7865a0f1e1e3853b84f614ee29d86bf8abe2b5a310c8d50c43293c310cacb0c430c4c4fc455f9582157e4e6855f8cf6157e0478abc8a7b391c29ece430a7b397c29ece5b0a7b1b1c29ec6c50a7b3a5429ece930a7b1b9429ec6d50a7b3bdc2524183823e060e33381839582060e1c081838cd2060e0c1853d884214f620f853d959614f64fc85298c422b020c1c1830a53047c294c6670a532b04294c6690a530b54294c5290a7b2b0c29ec32d0a7b061429ec2c70a7b10d429ec1250d8514a633385298cd214a65608529823e14a60c1852985aa14a633185298cbe14a6294853d958214f61c0853d89ce14f6196853d840214f6073853d826614f635f853d8c3a14f6106853d8d8614f627f853d887e14f6267853d89ae14f6566853d86ae14f629e855f8546157e565855f95ae157e43e855f93b6157e4e9855f89ca157a294c18506590b561c082d589c60b561fb82d595860b560fc82d581fa0b5609b82d585aa14a656585298a6a14a629486e995ae1ba64e686e989ca1ba637486fd93a61bbe33d8abc8dd3022c374c4f50dd30f44374c48509a114a6561852989be14a623e8529848614a626885298a520f4216ac1f905ab0d5c16ac5eb05ab00f416ac4d105ab16c416acabd05ab11f416ac69105ab1a8c16a43f78f96196a0c1c11f0307199c0c1cac103070e040c1c6690307060c1fbc6fb07ef2b2c1fbc35707ef17ac1fbc41f07ef0f7c1fbc30f07ef16c41fbc9f907ef09ec1fbc26b07ef29141fbc3f70dd30b1c374cac30dd31ba4377c32d0ddf0804377c0e70ddf04ec377c5430ddf103416a46e98fde1bba1fbc00907ef0fdc22242d58a1a2b5a0c1c11f0307199c0c1cac103070e040c1c663030719a40c1c65f030706140c1c1870307060c16ac32d05ab1ba416ac6ef05ab2b0c16ac4e305ab03f416ac1f905ab1bec16acacb05ab107c16ac13705ab0b5435f46fb95821bee4c086fb93f21886187862190fa18861f2801c85ab2b0c16ac1f905ab0d5c16ac5eb05ab00f416ac3df05ab0c3c16ac5b105ab0c2416acabd05ab27e416ac69105ab1a8c16ac2d50c43143427cc39f15ad0b5613582d584f60b5623882d5807a0b5601b82d5957a0b5656c82d58d220b5633d82d585aa13e628684f9939e13e656b84f995b613e629d84f98c4213e237cc30f0df316c437cc30b0df30ac439d46f582ae1bd610e80ca8ddf11bc32d46e98f9e196a361c1710d8705d4361c69d08591576049852c858f03f4163c1f90275047e37b811f8312047e222811f9582047e3f6811f8cce047e1c0811f8cd2047e163811f8d86047e31a811f86b2047e1ef811f87b2047e187811f823e15762ae86e983f21ba635386e982761ba616286e988421ba650086e985c61ba637b86e983121ba656086e98dd21bbe56b86ef8a1a1bbe0a386ef8d461bbe21681728dd316d4560455d83fe15720e6c713039b) (q (ReplayFast.packedGroup 6 0x2b0c016c39d005b0e8c016c02d01b7040c06dc13901b7091426f408180fe0206270808195ae02063f880818cce020656080818702020633480818d2e020634480818d32020655e8081878e02060308081843a020633580818886020600e8081861e0b5203fc07f01031a5c040cabd01032b04040c66901030e042ca407f8cce01fe560807f870201fe334807f810201fe22d807f883601fe148807f80fe036e34e80db957a036e1e380db81b2036e06d829581e60a561c0829581560a562c8829587a20a56048848c81b7036406dc41b01b70fec06dc2950b2101fe148807f810201fe20d807f88b601fe333807f958201fe1c0807f8cd201fe21d807f87f601fe03f80db878e036e14a80db81b2164203fc08100ff0a6c03fcacd00ff106c03fc45b00ff10ec03fc3fb00ff0a4403fc0db00ff001c03fcabd00ff1a4403f429b95820a6e1c0829b88760a6e334818280ff2b0403fc38100ff19a403fc42f00ff2af403fc81700ff199c03fcac100ff0e0403fc47500ff26e403fc66900ff139c03fc4e100ff139403fc18300ff2b5c03fc50d00ff0ad403fc30f00ff10e403fcacb00ff01fc14dc21d053705c414dc7230a6901fe55e807f959601fe2e2807f902e01fe333807f958201fe1c0807f8cd201fe197807f819601fe03f829b80d20a6e14d829d8e260a7614e830391fa0c0e479830386060cd619a85d986b217661e885d98e5e176600185d98586176610d852c866b0f7c19ac4d9066b17e419ac097066910e61ab84398b6210e626c84398fda0a8a15ac9b9056b2b0415ac381056b17ac15ac3d9056b0c9415ac01d056b2b2c15ac359056b0d4415ac3d1056b159c15ac069056b14a415ac5c5056b14b415ac003056b0ad421cc71308731cbc21cc223087323f42c0429181020a4620d829188b60a4633482918cce0a462ec82918d3a0a463468291957a0a461e382918bf60a46566829188720a4614883fa8bf72b042fdc71b0bf7001c2fdc9bf04d9176604085d9800e176621d85d9958217661c085d988b6176623a85d9958217661c085d98cd2176627385d989c217660c185d9959a17664dc85d98bb217ee55e85f1878e17c603085ef843a05b22eccad70bb3199c2eccac10bb30e042ecc6690bb31a442ecc1050bb314342ecc5eb0bb30c3c2ecc5b10bb328042ecc7ed0bdd164605585918ace16461e883d387be0f4e04b84d884db0e04136c4e104db2b5c136c50d04db09b41e9c59107a5157e1418330899b0f7c266cb3107b90f9643e8acc87a716c41ec43c795820f1e1c083c78cd20f1e2f8832e810f2b64043c03705a102060408087810e0f1e34e83c78a462af216ac50d13f9021e56080878702021e33480878102021e06680878a2e021e2918087957a021e34880878d46021e16a8087861e021e04383c781b20f1e27383c789c20f1e10e83c781560f1e56b83c782e20f1e1e883c78a1a0f1e27f83c788860f1e4fe83c794020f1e3f683c788420f1e15183c78bda0f1e52284d8810f2b04043c067010f2b34043c669010f199c043c185010f0624043c163010f0364043c381010f1384043c0ab010f2b5c043c50d010f0cb4043c9fd010f021c1e3c9b9078f10ac16042d595820b5633382d587020b5633482d587b20b5619282d586a2159a052c039014b0294266426d959609b64c0826d90fa280a082cacb020b2354082cacb020b2024082c981020b171437340fb81f6041608282c483c3245c16140ff83e2070a043c4e3010f0fdc043cac3010f03f4043c401010f0864043c5fb010f0f7c043c085010f021c0f04081958202061c080818cd202062738081810203fe27080ff84da03fe37b80ff831203fe33f80ff888a03fe56680ff85aa03fe56580ff86ae03fe20f80ff858e03fe56180ff84ae03fe56b80ff8abe03fa16acac105ab202416acabd05ab2bb416ac0cb05ab08740b9426d8cce09b6334826d810209b6270826d95ae09b6560826d870209b613682d586b20b561ec82d5861e0b5616a83c795960f1e41283c78bb227e216ac66705ab19a416acac105ab0e0416ac26d05ab0d6416ac3d905ab138416ac41f05ab0f1c16ac62105a90f1e56b83c795820f1e1c083c789ce0f1e1e383d387a60f9652383e58abe17b2136c66704db19a4136c08104db1384136cad704db2b04136c38104db09b41f2cacb07cb14a41f2c3e50ce71764339c6730d7f27e435fc4210d7f0b5435fc4e507a119ce560867387021bea2eccac10bb31c042ecc4430bb30f1c2ecc32d0bb306142ecc67f0bb305ac2eccacd0bb301842ec426d95ae09b6560826d870209b62f5826d84da19ce2af85b084db2b5c136cac104db0e04136c70104db110c136c3c704db0f4c136c32d04db11dc136c26d0ce70614339c53b02d50f9656083e581160f9601583e5957a0f9606583e590120f9231ec2010c7b061413c458982160b122afc9d30abd14f606982c0805b2b04016c381005b0f64016c01d005b057401644df806e0a7e1ce829f87462b6214bce2f052f38ac14bc6e30a79047e43b85888103199c040cac101030e04040c6690103139c040c11f01031c04040c4430103020414bc297053f0d6414fc63d053f0f6414fc30f053f138414fcad7053f137c14fc7ed053f062414fc9f3053f27ac14fc16b053f111414fc5ed053f14ec14fca2f053f) (ReplayFast.packedGroup 6 0x117c0bcc0db02f313940bcc3d102f30f7c0bcc43902f303340bcc2190371058e1ec816387ba058e06983d082bb063c0e040db9582036e04680db819a036e01981b8818f063c0df402d836e00b60fd802d9632137a015c609018d00963338025958200961c080258cd2009606d802589fe0096012802b805a00ae55e802b878e00ae030802b81b200ae129802b8056057627a815d87a20576197815d87be057604b815d962a1352016c025005b00b40aecac102bb181c0aec15d02c714040b1c25702c7107c0b1c39d15950576012815d8cce057606d815d89fe0576560815d87020576334815d84a60576065815d8056057606c815d87a2057629183de804b2b04012c02502bb2af40aec06102bb023c129402595820096279802580c2009606d8025805a00963338025888600961e9802589e600960b18025887600961878025891e009608d8025887e00965668025820a009620f8025958200961c080258cd2009630380258a0200961ef802580ca0096146802580ba00960ae8025804a05e603481798a0e05e627f8179896a05e60bc8181830214ee066853b814a14ee07d853b83fe1902279c66709e72b04279c38109e7036c279c66909e7032c279c0d909e7094c279c02b09e70f44279c3df09e713fc279c43f09e72b34279c10509e7107c21cc1ff087302542d043d3805a0f4e33383d395820f4e1c083d38cd20f4e1ec83d3803a0f4e03083d3957a0f4e3038500865f0d2c1e94291941a0a464be8291900e1cda0c0c0d303031c7c0c0c1b1030302340c0c095030319040c0c2c103030e5c07d4179861e05e6184817982f20606247818195ae06061cf81818a8606062a0818181f606060c085e082f3198c0bcc65f02f30c3c0bcc5b102f305e4148c48f05230b54148c9db05232764148c3f705230b8c148c68105232b0c148c5a9052300fc14841798cc605e632f8179861e05e62d8817993f205e616a8179891e05e64ec8179884205e6171817982f20cbe2d4832f8c660cbe01f832f85220cbe09c832f820213ca06dcac101b710e406dc0db065f2af4197c0610a4d036e33380db9582036e1c080db8872036e3f880db805a036e33480db8e36036e21780db88be036e39180db865e036e23b80db8a02036e12b80db883e036e56580db8b8a036e18180da8a032b04280c3810a0319a4280c3570a032b2c280c5c50a030c0c280c2530a03032c280c0d90a0300ac1e8432f95820cbe217832f8ec20cbe0ff832f96360cbe0b5832f83860cbe1978501811a140604a8501959614061ab8501899a140620f850181a6168221ccac108730e0421cc669087310e4280c595157910e63338439958210e61c084398872140601685018cd21406217850188be140623a85018a0214ee565853b8b8a14ee181853b84a614ee065853b81b214ee015853b87a214ee1ef853b8a7615be4dd856f8df6148a29dc6670a772b0429dc3810a7719a429dc02d0a7710e429dc42f0a77140429dcacb0a77171429dc30301b5148e0ff8523812a148e29184d48a03117c280c3810a030d5c280c4cd0a03107c280c0d30a03140429dc4770a771d8429dc1ff0a772c6c29dc1c30a77136c29dc08d0a770254291c0970581140632885018bf2137e19684df87ee2b0a21ccac108730e0421cc7af0873117c23a442393520b321d1cedf07470784770439d8b8a0c0e034830380ce0c0e0308302866b2b3415ac2b515790cbe034832f8b8a0cbe303832f95820cbe2ca832f80ce0c0e2cf830390122b3216fc6370b510ad62e2850083c3246c0f0429d883a0a7620b82c485373ce414dc9dd1e6d0a564b682cc85230b14148c0fd0523105c09c428d941a060e4bb842282f305e40c1c575030705f40c1c56f03071a040c1c70d05bd036e06580db843a05b203fcb7713f500b6333802d958200b61c0802d8cd200b603f802d8fe200b6270802d89ca00b656b802d81b600b627f802d888600b6016818383060a3655e828d878e0a36030828d8a460a3600e828d81220a36187828d8b220a1e21089f883071a440c1c6a3030714340c1c2d5030714d40c1c30f010317ac565402d80fe00b606d802d888600b6333802d810200b63d1802d89ca00b6270802d8fd200b63f8802d958200b61c0802d8cd200b6273802d805a060e37d8183957a060e5658183878e060e29181838bd6060e18981838156060e048818393f2060e1368183948a10c206dc66701b701fc06dc4e101b72b5c06dc4e501b72d7c06dc7e901b71ebc06dcac101b70e0406dc66901b7139c06dc42b01b7036c0c1cabd03071a440c1c6a3030714340c1c585030709b40c1c0ab0307199c0c1c66903072b040c1c381030701fc0c1c4e703071fa40c1c4e103072d7c0c1c0db03072af40c1c69103071a8c0c1cad7030714340c1c5ed0307060c143cacd050f1fc4143c0cb050f0a34143c30f050f0b54143c9fb050f0a1c29d428d87020a362f5828d87b20a36565828d86b20a3643e828d8b8a0a36404828d8a6a0a36397828d8e4a0a36146853a84db0b04136c3d104db0e641ef40db8be22b02016cac1005b0e04016c443005b1bec016cacb005b1334016c43f005b2b34016c4e1005b2b5c016c4e7005b1a44016c6a3005b09b4016c50d005b032c016c51d005b1614016c5b1005b17cc016c05f005b0174016c163005b))))) (q (q (q (ReplayFast.packedGroup 6 0xbfa32bce670caf195c734477d9d761df61ac8ebc83b33cbc0ecc7a91e59007e65f801e801f338c007414f829e07663be8aca83a707640e9c1d30b3d1f4e2e6863e8f9f117c23a413d827604f6578813c8f9b1f0c40147b3830a1eca3e4cb3309ad1f065a986448a53221429447bf986a1efe04c8c368f7738243ddc28b1c15004e28b8013802603323dcc567044d1ede3de880284fb107413e47b5811e06da017c02f03cd0bde55e82f784fe005a17ac2f505ef2cac17b47b38f521ece34387b395aa1ece22f87ab95aa1eae1c084748f53110c3d4c9bd15a91e8618587a186fe0f623cfc00d15b11e76565879d90f606023cdc5ad0a5915e626f85798af20b0a0c9c1930f371ca40e0417580ce05d23ccc6b90e9d08fe121823e8ab30e1c2ac4797890607a23bbc41b0eed1afe20d86bf882a1afe35f87928f2b080c0e0479388361e4e20a83ee8f1f051c0b9478d8d4a0f5234dc69b0f1b205439b478b89021342209c4130f1711e42684419887a10623c4ce1d0f132cbc70d42939c120a4e1498e0a8f0f08c413947858842133a3c1c16d0f07115c3c1c1470589106620c878388c209f232bce510caf2cd4727461192f6195a2bec2650afb27342bec6110cc90bae175857c8f032b5c3c0c2cd0f0314343c0ca2f0bd91dfe4e682a28efb38243bec8111c151dee166877b8a1a1dee4b78a0085a725e4169c80f0e6d0b4616882d396560b4a3bccad50ef31ea418f4777882a0b123bac48503cd1dce0ab82268ee325c43b8c97b05991d9e70e8767855a386a2bec72b05990ce603483398dfa145a17ec2fd067315f419c473b8ace1cea3a3c06515b11cee299873b95ea0332345c68b0e771a6c39dc2cd0e77143439dc97113fd1cb62b382248e471bf4391c8f90e471564566437586ea1c8e1c282c08e33296c34446fb90fa1bea385ca210e9d1c1e00282c08e0b0b8c352470395aa1c0e39f870396da0d4a37fcacd0dff21ec37146fd91fe1bf656086fb86fe2b3237bc2e905850c664b68a00800f001c18c46f595aa1bd63d586f594be0fc2360c191038108fe11f8ad68d731b0435c42e19ca20b861708e4e8ddf025c0f346e999a61ba60808cd08dcf3b7c373cee10dcf0e44373c39905811b9614e81328d731ae416646e390121c4a361cf390d871a9479b46bf886e0b1234cc8f915991a2611b8ad68d070654341c14704550a0626086cc829f38240a7c2811c1505266818149829e34020a2c149028b05142ed467390ee2b6a335c24b0cd708640f4465b9582196e2b380cc885f10bc56046378ae218de12581e88c43024c31f427d84fa0fea155c2ab159517c650785f191ea17c6409871088d32b5c234c2430a9d00a6561802983e200a62728029831a00a62b08029838200a6234802988d600a607e802983d600a60f48029805217c605082c084d309a41df442d8c0e10b62168ac08bb32ed42ecc03f176d157e728855f9c9e157e016855f906e2b6a2a0c7d10cb504b655e812d8b7a04b6298812d825a137a086ccd3021b0434668439b8736150618483e28a0304cc280cb0f0271119e0a38467833608b2220c4670abd103e0a58540873b181c1cec5c50c7d0a1e487840e8147191404cc0a3013302641604179861e27e20b4c09302d3023c0b4c6770c7d036e62e80db8166316a016ce51005b210c727402582d2009633380258cd20096560802587020096012802d88be00b606d802d873a00b638d802d82f200b601682878bf60a1e5658287811e0a1e55e8287820a0a1e566828788821bea0bccac102f30e040bcc45f02f3036c0bcc16302f30c3c0bcc71b02f31ec40bcc47502f3110c0bcc28702f113ce04684f3812a13c21cec667073b19a41cecac1073b0e041cec025073b117c1cec0db073b07fc1cec48b073b17ec1cec595073b2af41cec169073b04141cec5d9073b2b341cec7230cfd05a633481698cce05a65608169870205a601281698b2a05a655e816988be05a606d816983fe05a624581698bf605a656581698b8a05a604a81698d0605a656b816989e605a60b18169861e05a6049816989ce05a6310816986b205a61a581698a0205a61ce816980d205a60338169959a05a64048169830205a61fe8169884205a6135816982d217c62f884d68c430f7c310c0d30a45176633385d98cd2176656085d98702176601285d988be176606d85d983fe176624585d98bf6176656585d9812a176634185d995ae176627985d982c6176618785d98b2a176655e85d9820a17664c085d98bb21886566862193f2188621f8621951611d22fdc3570bf713342fdc41f0bf7034c21c45f18a1a0a8a2ecc32d0bb306142ecc1fb0bb306fc2ecc20701cd169e0db85a7963206e22d1c68f0b471a8428645a184d627e22c8c1670b2305843a7407f80fe27fa220c9bb0883110423a456f861e15be185856f93f2150e4c08aca8a8301740b6453b930614ee210853b83e214ee081853b88e214ee09d853b806e169a16cc0fb02710b5e16c82d795e20b5a279c3f709e715c4279c5d71585078e07e81e289bf2af426fc5a309bf2d642d444b59442176a249c18115990f4e0f88560878f07041e3c13b078f0134214402d805a06e21cecac1073b0e041cec669073b094c1cec0cb073b02341cec0950925060656581818b8a0606404872482f32b040bcc38102f3) (ReplayFast.packedGroup 6 0xab616782ad8b4a0ab615682d7902e0b5a199c62d066718cc2d442df95aa0b7e4e482df95820b7e3d882df87060b7e39f82df87e20b7e1ec82df845e0b7e47e82df89ce0b7e18982df86220b7e18482df83da0b7e38d82df92ee0b7e4b682df8b620b7e15782df859a0b7e16f83338b060cce2ca8333957a0cce34783338e120cce42a833382f60cce0be833382de0cce1998367844e0d9e1218367846e0cb2199c0a7066702bc199c0b3066714ec199cac3066716b4199c741066728a4199c2c3066700ac2dd42df8db20b7e16f83338d1e0cce2ca8abc85bf160c384417795ae05de56a81778dde05de5668177939205de5658177958205de33481778cbe05de33181778f6205de0bb82df86260b7e0f682df8e360b7e4bb82df90760b7e2d882df8a6e0b7e16f8333957a0cce0478333890e0cce1c1859485bf276416fc9db05bf2b5416fc7b105bf1c6c16fc83b05bf2b0416fc96d05bf25dc16fc9c905bf17a416fc5a305bf1a0416fc70905bf0ffc16fcadb05bf16f416fc2df06670e0c199c73f06670fc4199c595066708bc199c8fd066716a4199c7ef0667024c199c60703810b7e23282df94120b7e52482df86ce0b7e3da82de82ef05dc199cad506672b5c199c6ef06672b34199c9c9066719a4199c66706672b04199c7b106670f84199c62f06670e0c199ca5d0667281c199c7ef06671c6c199c83b10a105de3778177959a05de3348177909e05de38d817795aa05de3d88177939205de5608177870605de56b81778dea05de2c1817787e205de39f8177845e05de47e81778fde05de52d817789ce05de4298177811e05de04a8177957a05de4268177879a05de3f18177880205de5618177944205de2d68177866605de14b8177896a05de3ac817783da05de0bb86a192ee14321e6c7b1079b08ac1e6c855079b1a3c1e6c6a1079b0f341664855962e1c22429cac110a72b54429c6f510a71ec4429c3f110a7139c429c38310a7145c429c85310ab215442bc15f045521563f1885584220cb2429cad510a71ec4429c83b0381213e56b884f95aa213e232884f9412213e38d884f909e214e3e588538ae2214e2eb8ac2909f2b54427c7b1109f2b5c427ca07109f0cb4427c84f10a72974429c7ef10a707ec428ca0910a311940df484f95aa213e3d8884f865a213e56b884f9412213e503884f88ca213e4e4884f8b16213e479884f909e2146218885194422146561885183de1582427cac1109f2134427c095109f1fbc0dc484d8732213225ac4b5158521361c8884d83c2213600182c09097201c21848498086040a2cbc59715811bbe56086ef8cd21bbe33386ef95961e8212dc26504b7096c377cac30ddf2884377c6b90ad109fe55e827f80c609fe01e827f84fe1bbe04780168137026c3774847940a14323fbc1ff0fef1fdc267484583fe0212421c9f910831bec290483f88ca0d9a13bc277107f0584166483d83f620f60c2826e82230454088c11107a920ee0fd883b83e220ee2378ac28cdf0b04337c5670cdf0674337c2290cdf119c3374085899e021604284d690731bf42ca41d788fe075e0eb874090433bcc402c4b11e750dbe1b78804894b2b04252c0e51041113674a844d889a129636a84a4906f118c1604293807e04ca0a7c293029f053c55e44a59dee129241accd3106b1ae46684833958620ce3a8883396d21d023bac0990ee920c60468831812a14f2417c43f08e900c601881e8905b0d5c32843e5887e0f922cec6170b3920ae0fb8829846209e2413c03301992076304881c903320642994825869620961ca83da889707dc22548238696208e23d84d090430dfc00e481f8a1e2b5a40ec5ad0afd206e1bf851690330dec2b3481188ca204622f873e90172b5c403ca5d0b591676313859d8b3a02623fec93507b11df63de877d8f861df6561877d88fa2b5a2e9cacd0ba718742e9c6190ba716b42e9cadb0ba723cc2e9c5e30ba720ec2e941238096048a1bcc46b06f114864438521910a0f6227bc52115a9137656a84dd89ba13de21a84f68bb32b542ecc3f708b10ebe0b983af8ffa05aa1d2c38d07bd0e761ce8abe852f0c3c14bc87f07b107660ec82978efa0a5a19fc77d075d0b6e2ec82db997e0b6a183ccbf060f176419f4301997e0c062ec8300801f003c18340118bb200421afc5d906bd0c1665f830485ff0bfc1d246bd8bb21af211cccbf0473176411c444d8efa1132190ccbf064112960ec84a48963076425844a783b2129a36ac77d0da90ec63be83b0900b32fc6634801997e332200fc01f19c91ffe1bf87ff8cda0e0a3fec1210ff7013c16244438a1a110a203c4070ff708c4561438387061fee1c0873e8ff316d456b47f786b61daa3f7c1990fdf06343f7c5710fdf2b0c3f7ca210fdf16b42ed47e593761f963d4816a8fc7090c3f1cad70fc71f2c3f1c401158500560b5801582e2005600a87e380aa2b62221c44313fd1f3e3e78ad48fc3018c3f0c3870a2d1f7e2c787dd90761f764198ada88532af4214c90b0853243c214c02b085316a4214c59f0853192c214c81308530544143433395ae0cce510875a8247048c2144021806e2b2a00cc01900430ccc010c02115b11f6e40287108faf299c2c5436781260d9e3af81b6801f007c007c367001f33a4007c00f0faf33443ebcb1119a50bfe2ec82ff98ee)) (q (ReplayFast.packedGroup 6 0xeee38f83be8667053c199c60b15990b5e1e782d785ae0cce19983bb87760f0638e83c18e360f0656283c183ea09ba1ddcac107770f3c1ddc33307770b5c1ddc189077712ec1ddc26f07770d5c1ddcacb077712dc1ddc71f07771a9c1ddc13b07770eec078c51901e303c40b543bb910a0eee3438694877311941dcc5030773139c1f84333957e0cce561833385ae0cce1dc833388ca0cce22f833386661cfa1dcc18907731a1c560438d958a0e363338367958a0d9e3de871486670d64199c3cf066724dc199c8f1066723dc199c5ad06672b04199c6450667024c3914313958a0c4e33383be85af2afc16bc2d706272b14189c667077d0b7e333863e85af0b5c16fc45f05bf2afc16fc35705bf2b2c16fc46505bf0d6416fc3cf05bf0f0416fcac105bf165416fc7b305bf2af416fc73f05bf171416fc23105bf24dc16fc8f105bf23dc16fc72305bf2b0c16fc5ad05bf024c32340078aae001e00382df8e0a13ea16bc4bb05af0f3c16bc2d705bf061413c42d7957e0b5e56282d78cce0efa167cad7059f090c1e542bb958a0aee3e58714855b0d5c56542959aa60a560cc8d5485131cec56041e383c62b0a13bc3f504ef08bc39f417b930205ee18781ec802f005c0bdc66702f719a40bdcad502f726040bdcac102f705ec13bc1ed04ef2b3413bc30f04ef1bec13bc0670039099671a82658f121312131c82504c716bc131c3d904c70f74131c38d07a1075e1cf80de834f05442c041a39586068e2d68740805f00cc017417d8b2a2af20bdc98102f721f40f641778e162b0a00bc01702ef2b2c1ab41618d4a27f208fc3bb023f113408fce93019f1b14067c3b9019f195c72b40178cd2005e0678017957a005e2ca8017802e047e38d811f95aa047e333811f8cd2047e565811f8dde047e566811f82ee047e16f811f940a047e4e4811f9582047e3d8811f8c5e047e0b0811f8b62047e08f817b855e0a520b0cad502c32b040b0c66702c31bbc0b0cacd02c30dec0b0c66902c32b2c0b0c17702c30b7c0b0c46502c328240b0c0cf02c32af40b0c08f02c305840bdc56b07b505860cb81b8819f1bbc067cacd019f17a4067c017019f1c6c067cad5019f199c067c669019f2b2c067c177019f0b7c067ca09019f2814067ca07019f2724067c465019f2b04067c7b1019f033c0b0c16102f70b340bdc17b02fb0f640bec5b102fb1be40bec11f02fb0abc0bec59902fb164c0beca4902fb162c0bec8f302fb14b40bec5ad02fb2b0c0bec18d0bad05ee504817b940e05ee232817b8dfa05ee317817b855e05ee15b817b94c605ee2ff817b87a605ee2cc817b8b2605ee561817b8b5a05ee4ff817b949214b20b7c5b502df15ac0b7c1970371058656a816192da058608f816195aa058656081618cce0586334816182c205be2da83da82c3121c0ff40cf8e36033e33380cf9582033e33480cf8f62033e38480cf819e0586166816192da058608f816182c205be2da83da82c306dc0ff411f862607b2067c2bb019f033c08fc62f07b1005e38d801795aa005e33380178cd2005e56580178dde005e566801782ee005e16f80179412005e50380179392005e23280179582005e3d88017802e047e36c811f823e05860b0816f82de05ee55e817b811e05ee0dc817b8b4e05ee0cc816682df17a40b7c68f0e11059e56181678f7a059e2d6875082c32b540b0c8f30fad047e36c811f82c2047e384811f8bd2047e55e811f811e047e3da811f8b4e047e561811f83f611ca00bcac1002f1c6c00bca09002f281c00bc465002f2b3400bc9c9002f2b2c00bc669002f197c00bc663002f1ec400bc11f002f01a400bc5e9002f179400bc583002f2af400bc6fd002f18bc00bc08f002f1ed400bc4e7002f06e400bc5a7002f14cc00bc199002f065c00bc205002f2b0c00bc167002f0ab400bc6b7002f1ad400bcadb002f00f400bc877002f005c0b7c28b02df1ce40b7c1a713f9059e5608167957a059e0478167959a059e32f81678cc6059e30e81678b5a059e12a8167807a059e0fd8167802e059e19681678516059e3e381678ce61ce208fcac1023f0b8c08fc265023f098c08fc71b023f282408fca07023f119408fcacd023f272408fcacb023f19a408fc7b1023f047c0b3c70902cf1a3c0b3c27702cf059c0b7cabd02df023c0b7c59502df1ed40b7c06102df00f40b7c5e702df20ec0b7c1b902df1bf40b7c62f02df0dec0b7c53302df005c0b7cac302df065c0b7c20502df139c0b7c56b02df0a2c0b7c28902df17fc0b7c25502df16b40b7c74102df075c0b7ca3d02df15340b7c6a513fd047e560811f84c6047e504811f940a047e503811f88ca047e566811f9392047e334811f8cbe047e331811f8f62047e378811f962e047e1ff811f82f6047e0be811f82de047e36b811f8346047e047811f80c2047e2ca811f9072047e0dc811f8b4e047e299811f8c5e047e0cb811f840a047e561811f8432047e156811f8c3a047e2d6811f95b6047e12a811e855b0dec156c56b055b2b0c156c833055b075c1e541a39582068e38d81a39412068e23281a39392068e56581a38cce068e33481a38cbe068e33181a38f62068e55e81a387a6068e19981a38ea2068e3a081a38fc6068e51e81a38b7e068e4ff81a383da068e18781a383460ab61ec82ad95b60ab62d782ad8b7a) (ReplayFast.packedGroup 6 0x3f40f446f18f521bc64dc851e84d31094134c18904d11bbe07e813c8db3233c36cc35907bd09160c48245830a197204fcac3013f040c04fc1e9013f079404fc245013f027c56c46d7872a0f7a35bc0b90449092e1818aca8487092c121c2430d6f2b0c35bc7d915ad079e56181e78146079a305c03d0c150206187808190fe020643e80808d6b007435ac06507bd1a8646a804480130024080425f84be1a860c486a18fc60cb2349c84315950986212826184c21c5216fcabf05bf233c16f439d873a2af2347c60d0fb5075e05381d781c2075a211c9d308471434211c4230d1f25dc4fc4681883e1342339c9810b7d0bd656a82f58f620bd64dd83f085032b5c140c6db05030a6c1404127959a049e0908127824e0bd22e6c3570b9b2b2c2e6c5cd157d16fe3d485be8cd720f4562438987122b0229ec0970a7919a655f86698b5a1912004c0090d71199607e866582021d3a32fc59d03cd19063cc8ac28bf706242fdc185077d16ee1df85bb831216e61f6817282a31ea40a8c9bf02a305445664385845a0e16092822886fb1a9c1bec0fd06fb0ebc0f4437584560dd606c822c843738dc10dc7891c6907f60c481fd8e3607f6033816a8257160c095c37502570df4095c1fd025704ac10dcacd0437119410dcabf04372b0410dc66704370dfc10dc41f04372b2c10dc41b0437105410dc4250437086c1c2c067070b00741c2c1790f050df6560837d82560df6566837d83120df638d837d80ce0df620a837d88360df61f6817286eb07fc1bac46506eb16ec1bac12b06eb2b341bac08506eb2b041bac42506eb019c0d8421b9582086e033821b9582086e212821b84360dd60f68375861e0dd644283758df60072144c667157d086e0bb8abe83fb10840fec46503fb16ec0fec84503fb2b040fec12b03fb2b340fec42503fb019c0d8cac1036316cc0d8c37503630e140d8c08d051106be0d78ad482a3054456a41af887e05461be847482630d2c2dc412b88ca04ae3ae812b8ebe04ae2dd812b8bf604ae50b812b826204ae0a8812b825606be21281af831206be0d881af958206be0d781fd831207f60ff81fd838607f626781fd8e3607f620a81fd883607f603083ae835f0d2c0d7c1ff035d06c656281b183fa09ba0a8c12b02a307fc0a8c42502a305440d8cacb036306c410dc4cf0437108410dcac1043726e442141b1884a06c61a581af958206be2ca81af80c206be0e181af8b5e06be019853282a30d5c0a8c41f099d04c62c18131835e04c60ff813188ca04c62dd8131884a04c60c48131826205463f6815182a206c656581b186ae06c620f84ce82a32af40a8c46502a31d740a8c75f02a316ec0a8c5fb02a3285c0a8c12b02a310940a8c80902a305440d8c59f03632b040d8c069036314cc0d8c51703630dec0d8c1b10437119410dc74d043716ec10dc5fb0437285c10dc75d04371d7c10dc1ff0437109410dc12b04372af410dc15104372b0410dc8090437167c10dc069043714cc10dc5170437086c320c9cb02d5086e26a821b88fe086e2e8821b8436190655f8641890a190623d86419586190640585da84370dec2b341b18696159a0d7cac1035f1d7c0d7c465035f1d740d7c5bb035f17ec0d7ca17035f04ac0d7c1ff035f26e40d7c425035f2af40d7c1af03632b2c0d8c15103630c0c0d8c51703630dcc0d8c533036306c410dc4cf04370f4410dc033038506c621081b190fa27e20d7c357035f107c26741518b8a2afa098c18902631c6c137412b884a04ae0958131826205460478ac082630d5c098cacb02632afc098c34b02630d64098cabd02631714098c8090263137c098c52d0263167c098cac102630544098c06902630234098c5af02630f44098c00502630b0c098c21b02631cbc098c87b02630c3c00e412b836204ae267812b958204ae047812b957e04ae55e812b884204ae212812b937204ae2c1812b883e04ae331812b8cbe04ae565812b90fa04ae2e2812b901204ae421812b940204ae26f812b8b3e04ae393812b8e2e04ae098812b825606be0d78ada8c6f16bc2d944278a1a109a319c5c50c67171c319cacb0c17107c09945ff87da08aa2fdc4650bf72afc2fdc1770b0510962128abe8b072b142c1c583107916ee23285bb941216ee2dd85fb958a17ee0bb8abe8be313842b2417795aa05de5608177870205de01284588227044c0bbc10b02ed16ee2dd85f18b0620f22ddca090b7711942ddc5bb157d179643f848e8b7f0f944fc45bb95aa16ee01285bb95aa16ee56085a5870211622cccabf0b3322fc2ccc6230c89129e25385988a4702342fd44b1811a148a21cc08d08710bee25882fa8b3312c479e401f803e33ea2c9c01f19f10bfe17f88008b07109455f43898dfa0e261c48ad4884b19a4212c425158900a627180288b031f2c31b412d8cd62b0a052c12d157d00d601a80a48a9b1c7c32044fd89fa2b12284c509158914de3f08ac089f723042f841798f5205e225dc9bb0d250a36351828c85fb0bf455e419f833e08aa243ca2114b111ce24182c4884726d4211412f90fe04be332812f936a04be4d4812f8a1a04be3b8807e825704ac097c12f09bd099671f82659c8209961328e3687ff1f0c16741df8e4e077e0ef872487eb28241fac46509a90f362a883cd9646155a1e0c41f07830d5c26743bb958a))) (q (q (ReplayFast.packedGroup 6 0x5b2246c06d091b024c246cad5091b123425fc389097f145c25fc0c9097f039425fcac5097f1ebc25fc3c3097f09a425fc71b097f08740b944a19c86128671284a19cc217d2018cac30063116c018c45d0063078c018c0fd006300c4160425386aa094a246cad5091b139c246c9b9091b162c246c75506a5087e3e484d480db01b410fcac5043f087c246c0e5091b2c4c1384253850a1232079c3a1127901f600b850880db087c036c60700db024c036c07d00db214c036c0f300db10b4036c38100db094c036c06d09430324250c4590943117441740f380fa03ce1c080f3843e03ce37880f3897e03ce22f845880fb087c03ec20100fb10b403ec21f00fb2b5403ec9b900fb12fc03ec60700fb024c03ec06d00fb109403ec51700fb14cc03ec37b105d01b656b806d8f5e01b64dc806d957a01b61df806d831201b638d806d8a4e01b658a806d82e601b60a3806d828601b637b806d8a2e01b6064806d81c601b6070806d905e01b61a8806d803201b6198806d81e601b6142806d87da01b6565806d88f201b643e806d89b201b63c6807a8033128400cc07d00330f5400cc3cb003301b400c46f7960e1bde3ff86f786e61bde1bd86f78a661bde23286f7941220e225fc7af097f09cc25fc425097f10b425fc7af097f183425fc603097f024c25fc517097f14cc25fc62f097f0dec37b4273857612fa10fc21f04e7214c139c42d04e7087c139c38104e709cc42bc09310af094c42bc51710af032442bc75710af0f0c42bc26910af1c6c42bc52710af10ec42bc43510af05cc42bc5bb10af2b5c42bc0b110af02ac42bc14710af0fb442bc82f10af0f4442bc77710af11e442bc45d09b516ee1dd85bb857616ee2dd88578d4e2b0a40cc18910331c7c40cc54d103303bc099421f84e6087e56a821f9372087e10f881981ca206640c8857871210ba40ccad510331ebc40cc60710332af440cc60d1033180c40cc0931033162c40cc0611033145c40cc53310330dec40cc6f7105d087e139821f95aa087e3d7821f9372087e303821f957a087e306821f8c06087e049821f90ae087e1c4821f91e6087e161821f90b6087e212821f8786087e134821f8e36087e030821f8192087e030821f8f5e087e1dd821f82e6087e0b5821f8242087e174821f8c16087e565821f8aaa087e40c821f828e087e385821f8eee087e504821f9302087e099821f94b2087e01f821f843e15fa385c16b0e1705cc385c1210e17051c385c8590e171ddc385c70b10bb044409d481982d620660b98819824220663d788198776206615d8819958620660588819815620662b38819828e2066353881987a220663bb8819903216ea42dc85710b70e24217485795aa215e3d788578c0e215e55e88578c1a215e30188578126215e2c588578e7e215e23288579412215e030885790ae216e212885b8a2e216e299885b86f6216e37b882f95ae20be055882e90af1ebc42bc3bf10af062442bc71b10af149c42bc17310af048442bc85710b72c1c42dc0c910b302c442cc0ab10b3051c42cc3d110b31ddc26748578a2e215e299885786e6215e1bd88578dee215e56b8857828e215e3bb88388def297437bc6f70acd2066385881981e60cc2407c8190a2d1ce63d6850a84e72b14139c0e504e51136466844d91a611363288aca84370e1c29c41d98f8a076671781d99c56076672481d99cbe076636381d98002076622681d983b2086e749821b84361ce23fec55b0cb91eee71285f59c7e047e3e2811e82a326ec0a845cf861e173e1c487fc823f397408f45c9832e164e055822886670ccc2c9c5af0b910cce1ca85ce862f025418bcc4d062f004418bc0eb062f1efc56142d1862e2b0a0e3c2d11595003e00f800f8292003a00fc2b3003f007c0e3ccdf038f071c199c10d1585071e15981c7803e071e66f81c78b26071e2fa8ce8829f0ccc0a7cacb029f053c0e3c1c71599003e689800e8f3715ac266459f957a167e2e2859f901e167a29fcac50a7f1e9c29f46cf8d9e1e6e01f850085ff1c7c1e142b385fe085e64d8217884a32620e3c2b3038f1eec55e40e9842e03a20ddc1bb038f071c3cd485381ca214e1c0842e90a30394428c37f085d213e1bf8516907b11e456b4839815620e62b3883987a220e623d84d88f1338bc3c4ce470f1339243c4ce350f131e24714479b957e1e6e2aa879a9067082c06548218daa20861d888219dee2082417c0b1105f15ac417c2c1105f11ec1e545a58b4a2b52412c82f15a91a2652e8688902f10f41f6480b8c2a1552400c6671003233419442d3942a0b4e35182d28cb3025432c41b1958206c603381b08fc721f43f1c9b913f11e363c68ad68fc306342eb47d991fa2b323e2ce8d0f8b0c3c7454765958a1d963be87648f6f11fc3dbca2109a11d7e20f875e851f0a3c19844fd8f6213f23ccc4650f33117c38147878f4a1eda3b8c19503811d7e4428aca8e9b11fc3a6c4210e9b291426b4741958a1d0638a874186ce1d063e281e88af72b542bdc57b0e832de41f8473b87ee1cee121802881df03d4077c16b01df03bc28c47399c4a1ce636287399c8a396a38ec4210e3b292c267470b8bf61c2e078813a8e131e1c56246f38e361bce3d6880285ef1bcc17b4705886a1c16271851e85bb0b7438646fd95861bf60f586fd9646079237ccac30df3) (ReplayFast.packedGroup 6 0x18c17bc09305ef2b1417bc53705ef086c17bc37d05ef0bdc301c7ad0c0710fc301c51f0c0708740b642f7958a0bde13482f78a1219fa00cc01905ef181c17bcabd05ef01b417bcacd05ef018c17bc60d05ef180c17bc09305ef1f3417bcabd05ef018c17bcac505ef1ebc17bc7c505ef0df417bc50905ef19fc17b437d884a1c2a17bcac505ef1ebc17bc07d05ef2af417bc06305ef1f1417bca0905ef0bdc1bec7e506fb05ac1becacb06fb09dc1bec43706fb10f41bec98106fb23541bec37f06fb0b0c1beca5906fb145c1bec47f06fb28a41bec42506fb2b0c1bec3bb06fb07e41be47cd81ca206a3e2cac50f8b09a4385c37f0a2d01f603e8ac48c272b54309c8f10c2729741a94275840209d60c2827480330064309c06d0c27214456645ef8f1a184a198c355066100be06a802f805e0b0229cc75f0ba101e626b807980f21342293c5391589006603680198032149e30385278126149e5668527870e149e5628527957a149e03185278a4e17be3d685ef8f5e17be10d85ef887e17be2f7851e8a4f149c385c1890e172b34385c3870e172af4385c0630e170f1428b45bb8cce1f32293cacd0a4f2b14293c67f0a4f1eb429345398cce142a293cabd0a4f2b34293cac50a4f1c6c293c3870a4f018c293c3c50a2d124661a84918b3a30da147c7c5158909ce2488ac4826310dc098c43d058d0066562801995aa00663d780198c0e006655e801980da0066566801980c60066049801986fe006628b8019884a006600c8131878a04c61348131826209ce139828f8a4e0a3e21e85ba8033181c00ccabd003301b400ccacd0033018c00cc09300330dfc00cc51700332b1400ccad500331ebc00cc26900332af400cc37f003314e400cc0b1003302ac00cc3d10033018c00cc5170033038400cc0e30033109400ccac500331ebc00cc85d00330eec00cc3c500330b6c00cc21d0033050c00cc70b003320bc00cc019051d217655e885d86fe2176031885d8262145a42cc8590cf918c63188ac290b7121442dc34d09a121660ce82c08c630d64318c63110b31edc2ed485786b2215e46784d0905307d441447b988f21ee623d87b987da1ee2429cac310a71ca425a483986c220e67228839829e20e673088398002047a3e4c3b70cdd1eee17984aa80ef2b2c03bce3500ef01dc3dd47c58cce0efa3ddce430f751e1656a878591f21cfa3abc3410df11d5656a875594be15ea313cc350c4f189c61b40a988fa02a60fc84d0806b02a401a474b821a360a3a0c2f10ded1b7e29986df960e0322132cac304cb297413245d1884227e2217c3570d010dbe3f18aca80db0dbc036c85300db01b4217c36f085f10bc2e8c23715ad10be1b7842f95aa10be4dc842f81ca10be3ab842f80da10be118842f885e174656185d1847e174630685d18c0617463ff85d18ba21b7e3a586df8d12099616182658b5a09921b7c06d06df2b141b7c55b06df1d5c1b7c60706df2af41b7c09306df09841b7c32d06df1c6c1b7c06106df14cc1b7c20b05b706240b942659462176a0a7c14f04c9085e10b836e852b053c14ac29505b7085c16d4307852a0c1e10b83068603085c18043b38f8a0eca177c21705dd002e0a7800a8473053c11cc2950473085c11c44c5829e13121b0c14f06c11aae0a786aa867b0a5419e400f801e1b7e14a86de8dbb0a5436ec00f0db91be614a8d5c8def053c709466f8f8a3a4200fc01f1a250ace1598ce08beb007c68a458b852a357a29ec2951ac512ae0a78e14892b053c70b448d8f8a3a4a216c7c51d2904b61598cde80db10b4036c06d025b024c096c48d025b0e04096c517025b0324096c425025b0394096cac5025b04c4096c12d092b07e424acac3092b0fdc24ac245092b08740b944239e860a02096c093025b1234096c381025b145c096c131025b0394096cac5025b1094096c0c9025b01b4096c607025b2af4096c60d025b108c096c495025b04b4255c7a309570d9c255c3c30957158c255c26909572b0c255c52709571df4255c6a7095710ec255c3af09571a143a04495812612561c084958a2e12560728495958a12562128495877612563d1849482630394098cac502631eb4098c71b078504b610e812d89c604b606c812d82da04b60b9812d89fe04b6283812d887604b60c4812d848a04b61fb812d958604b6098812d81fa04b6339812d825a12ae56584ab895612fe01e8136892b024c24ac381092b032424ac0d9092b02ac24ac3d1092b087424ac219092b138c24ac517092b039424acac5092b109424ac607092b2af424ac60d092b0eec24ac71f092b1eb424ac7af092b197424ac3f7092b2b0c24ac16d092b13fc24ac43b092b04c424ac983092b19cc24ac179092b1be424acacb092b0f8c24ac485092b14f424ac285092904c621d8131815604c61e88131870204c626a8131899e04c609884bf890612fe21084bf8cde12fe24a84bf8b7e12fe1428aca8847024c211c48d08470e04211c51708470394211c06d08470f3c211c423097f138456b44238126108e28b8423884a108e56284238e72108e43f84238192108e2718423843a108e25f842382da108e0b9842389fe108e21d84238312108e122842393fa108e4fc84238b16108e1fb8423884617d621085f5958617d617185f588e6136a2c5c4ff0b171e1427644bf8f52)) (q (ReplayFast.packedGroup 6 0x20660ff881984f220664148819846e20662ad8819880620662ed8819833207023cacad70f2b2b543cac63f0f2b15fc3cac6090f2b16b43cac4030f2b184c3cac47f0f2b28843cac46509ad1dae0ff876b836e1dae3b587958f622042264c4c90f2b15fc3cacacb0f2b170c13f476b8f2a05022fac18d0beb216c33e458b88fe162e23d858b95ae162e3e584028a7b00ac445435b86b61daa24ac461036d0ece0b48abe868b1ed455e433f87660cfa00fc01f06890d962fa834485670acc67b4305856633d2096c12d19e90bbe177830485f30be424a4345868a14f21a1c3430b15085e1b282168eeb22a456046378e362062113c637158101be0378774838b07141134883915e2b12363c6c7158118ae3158abe909f220c56a47cd909e2b02261c42509850b6e38d82da821707fc08542758f9a2b020e4c275158906ee0e481ba8d1f231c34747058e0a2b52319c5c30c65111e3d48446862b0c3c18a488d8c12223234dc69b157d21ee43d8ad48e3b1ebc2f346df8dbe2b02169c9b305a51b3e0c486ce879b0f3456b41d7849e075a307c4650e3909862ad826089f7183c27d48b192ee22c64da89f8915f1ef4457c7a7065922b647e871291571c7c455c71b11570624455c03f115718cc455c1331157126c455cabd115701840774293919a0a4e461829395960a4e2d68293883e0a4e149869a89432b2c250ce3709431d9c25048a98b5e196a453c1ff114f0254453c463036d192e2d6864a912f1ef444b48a595aa229652e889291471a6c451c63f1147230c2ce48a1930e1f8a124c18d04930924450c3d3114307a4450c58911431184450c4e901f916263418589831a16261e98589845616260f4858988c216260a68588913f118444dc6a7113704ec44dc2c71137111444dc3ed1137226c28c489d81e2226e05d822491331f0c44bc7a7065922564338acc912723cc1a9489187120d4a447c9b9091d1c2e38581fc911b2324219488b957e222e34d888b8c7e222e46185ac90372afc40dc63310371a6c40dc5ad1037204c40dc8c30e210c7e18f8ad68eeb01cc3bac55b0eeb1f2c3bac5710eeb1dd456146c780ce206a25ac199096b15c425a440395ae100e30a84038b5a100e1438402885b1b1c21646b38d661252240c415090122260cc8568910f2b34443c619110f1874443c5ad110f1f74443c2210b1d20860df8821827a20860cc86648fab09143eacb6b0bf51e5e033879782d61e5e21e83ae8e7303040b546f982d61be621d83ae8def1ec437bc71b0cad1b2621e827c8d3714b434dcb5d0a6119be3d886578cce195a330cac30cc303f4330c7970589189e61a8627986e189e31386618c2e0b0a32bc7cb1005191e04785d48c532b5c314ca6b0c5118ae330862b8c321912314cad70c531f542b24581832a0702000c6c9000300042c0c6571cbd0b8656682e19cd20b822afc59d0c8d123646a8328876f143429a40cf86c2033e0a780cf9c8a033e72e80cf9cae033e06783b7876e1236246855f8cde2082085c7cb0217042c56144d3958a134e333873888db11b456244c380d216ca240c48109a5042e241810b82161602255c8ef095723d4161434188c619f2139cac504e71e9c139432183fe06da179ca050d350bc600f82f1868a0bc629e82f19af60bc600782f18c9a0bc61d682f18d560bc609682f18d7a0bc626182f1842e0bc666d82f199ee0bc668782f186860bc62c582f19aee0bc632182f18d5a0bc617982f189560bc671782f18d760bc667882f19a160bc61a082f18df20bc66b982f18c760bc61b482f185e20c8637b83219c560c860ec83219c920c8641c832185da0c861ae8321867a0c861b183218642157e177855f8022157e61a855f986e157e314855f8c56157a441ca5b1107269c1a9487b8f4e1d5243cc48307d9213e033884e8d3725fc34dc9c50d3502b6056887981aa033243bcac510ef109443bc3c510ef2dac32e4227839604f205cc0b9044d21d60498875871221d647c8875959a21d6033887388aa0322438c8bb0055045e0338117838e045e22b811690df07fc437c1b710df1c8c408486d89de03f2098c189026304c40fe486b8986085a170c2e103b121a656a886993721e12432c71b10c9219e033837c90cb0184432c2db10cb084c36f486393021f8a430c90b0861217e0b9885f8426034242ec02b1579214622a85328fcb393c0ec47d79c9e1f5e73381d88f8b2d4c2bf42db80c20b6a385c43d0e1710dc07e46c5882a1b1620d85b88c1b1084500460795aa181e47887d68c0727bc288419b833607a22accac50ab31f2c38a453794be14de4988430874b0dcc1d2438787da08b217bc0fb027509be1f6826f8ab608b2036c6c50919018e17783208033181c00ccabd003301b400ccacd0033018c00cc09300331f3400c421b884a086e333826e8417040437640198032082e303820b957a082e036820b959a082e031820b8126082e562820b8ab6082e17b820b870e082e3d6820b8436082e1be820b8cba082e10582da870f2b141c3c55b070f09842ac42f780320bde56282f78ab60bde30382f7957a0bde03682f7959a0bde03182f781260bde56a82f78f5e0bde1be87148033181c00ccabd003301b400ccacd0033018c00cc09300331f3400cc06d00332b3400cc01905ef2b5417bc38705ef181c17bcabd05ef) (q (ReplayFast.packedGroup 6 0x9f610d827d93ee09f64f9827d95aa09f613e8451919a114645d845190ae114611384519596114608a84518c1611460788451957a11460338451959a114647c845186a611462cd845184aa14f213ec42104fb027413ec18904fb1b4413ec1c704fb1c6c13ec13304fb00fc13ec21b04fb27dc13ec9f304fb2b5413ec62104fb15fc13ec63f04fb070413ec62304fb21d413ec35304fb24f413ec25104fb219442e41c7813a071e0c48552813b02740ff41bd957e06f62c781bd849a071a04ecabf013b02740dec465037b1ed40decabd037b162c0dec1bd04fb108413ecad504fb199c13ec22704fb20fc13ec65504fb06dc13ec63f04fb191413ec62b04fb025413ec08d04fb200413ec5b704fb00fc13ec31b04fb170413ec62304fb185413ecacb04fb04dc13ec28f04fb197413ec45104fb1ec413eca8104fb090c13ec7c704fb1f2c13ecad704fb104c13eca0704fb19a413ec00504fb0b0413ec34904fb160413ec27d022d1606566858190fe1f7a13ec43d04f9104e0db8413811a104e04a84138b02104e42284138d96135a113c8cf0fed02760ff809d957e027604e82278b16089e3338227914e089e32e82278f96089e56b82278486089e21082278826089e0468227844e195e46786578fee195e42b865788c2195a365c5ab0f71089e2c58227813a089e33382278cba089e1df822795aa089e3d88227837a089e20982279002089e5658227811e089e55e8227811a089e0498227914e089e3e582278486089e21082278c7e089e3228227807e089e31982278c46089e30a82278ede089e3b182278eda089e3b48227826e089e2288227844e1b2e365877f93721dfe25d877f959a1dfe025877f88321dfe1ab81168d972b5c365cad50d97184c365c66f0d9711ec365c4190d970b04365cacd0d970014365c4330345089e5658227914e089e56b82278842089e56a82278b02089e33782279372089e25d8227959a089e0ab82278096089e08b82279046089e1e782268cdf2b5c337c3530cdf184c337c4e70f711606230858186ae133a209c8a708271f2c209cad70827090c209c42108270704209c4950827065c209c66f08272b54209c1c10827065c209c1b70827229c209c7cb0827090c209c66708271084209c5810827104c365c9810d97128c365cacb0d97184c365c8f10d9723e4365c8f70c632b34318c6690c6316b4318c7c504fd184e56b861386a6184e27386138ad60f2a2c0c6870b0312ec2c0c1570efd104e56a84138382104e0cb8413892a104e2c08413914e104e56b84138486104e3098413882618c644286318d2a13a641184e98ace1b7a209cad708272b2c209c631082713a4209c4eb08270b14209c2c108270d34209463195ae18c63dc8631879e1342309cad70c27090c309cad50c271c8c309c3530c27139c309c7b90c271344309c2cf0c27020c309c0ad058102762c5809d8cce02760de809d8842027656a809d915e0276318809d81260276047809d9002027655e809d95960276309809d95ae027611b809d813a1b2e0c286cb86361b2e28786cb82761b2e31086cb85be1b2e06086cb86b61b2e3fb86cb882603c204ec801013b025404ec093013b199c04ecad5013b1ec404ec129013b0bd404ec869013b23c404ec8f7013b139c04ecacd013b222c04ec669013b00fc04ec8cf013b1fdc04ec09d0d9706a433e46138cce184e30986cb8636222a318c58b0c6306f4318c4210c6318c4365c1850d970394287466f90ae195e3dc865788f616aa318cad50c6322bc318cad70c6319bc318c6570c63184c318c71d0c630614318c1330c6300fc318c1c10c630664318cad70c631f2c318cad50c6322bc318c6670c63222c318c6310d9721d4365c7950d972af4365c76b0d97039413c45ef907e17be18d863e838f19a40e3c5ad0f8902761ad809d90ae027604e81c68b172b142c5c0e50cd5131e4fe84c78d4a15420dec421037b2b540dec6d3037b07fc0dec4c7037b22a40dec1bd0b17024c2c5c0950b1702342c5c3b30b17222c2c5c69b0b172afc2c5c8c30b17162c42b41bd83fe06f656a81bd837a17be4dc85ef959a17be03385ef897617be0e085ef84261b7a0dec983037b07fc0dec581037b22a40dec4c7037b261c0decacb037b2b540dec1bd0bdf19742f7c3bf0bdf090c2f7c7cb0bdf1ec42f7cad70bdf229c2f7c1b70bdf12542f7c4650bdf17bc365cacd0d97019c365c4570d970b14365c357082517be56a85ef8bde2b5a0dec8a9037b131c0dec0e5037b2afc0dec1bd0d971f3456641bd81ca06f656a81bd91f206f64c181bd83fe06f621081bd837a1b2e46186cb8fee1b2e42b86cb90221b2e23f86cb8fd61b2e1228818837b260c0dec1ff037b261c0decacb037b1b4c0dec6cb037b10840dec1bd111310bc444c785111311fc444c5d511131fac444c889038122be0c2868691532b14454c0e50cd5131e2c184c78cce2afa262cacb098b38dc262c767098b131426347fd88421ff64c184ce8bdf21fc2f7c8f90bdf0d4c2f7c4e70bdf1ee42f7477f84261b7a0edc2310ff906f64c381bd959606f623281bd8c1e06f60de81db810a076e1aa81db832e076e16081db8c7e076e2bf81db800a076e0ed85ac8e3308dc38cc2430e331c643bfc77f15ad162e002858b8b160b022e5cac30b9712142e5c5cb09a1) (ReplayFast.packedGroup 6 0xa3e026813a84fb194c065425195aa09463d3825188fa094618f82518f4e094623f82518efa094623e82518e2a094629b8ad6816b1af405ac35f016b317405acc5b016b02d43df42438d36090e438857e83cf1bac2ed411787da12ea04ecad5013b027408bcac3022f063408bc11703cf26e40f3c68703cf26ec0f3c8af03cf2b340f3c18903cf2b140f3c06703cf1f840f3c4bb03cf115c0f3c14703cf2afc0f3c66703cf076c0a2cac3028b07c40a2c4610cc1045e55f8117822e051604e8145958605160f88145831a05160a281e78126079e04a81e7811a079e40081e79596079e20f81e783ce090e12182518e3e094638d8251913e1f82121c09304870254121c08d04872004121cacb0487079c121c66704872b0c121c64704872af4121c1f10487076c121c3d3048718cc121c46104870b7c12141e78cce079e56181e783e2079e0c681e78312079e0ed81e787a6079e23081e78486079e46781e78946079e2c481e783d2079e43681e68487107c121cac3048707c4121c18d0487216c121c5f50487159c121c2c1048713bc0e4c4670cc105162f38ac2822f027408bcac3022f152c08bc189022f2b1408bc1f1022f1c2408bc425022f08c408bc647022f2af408bc18d022f14e408bc117028b024c0a2c095028b02dc0a2c385028b0f4c0a2c461028b03f40a2c1eb028b228c0a2c03f028b170c09b41178baa2b0a04ecabf013b2b5404ec117013b0d6c04ec8cf013b233404ecb5d013b2b2c04ec1ff013b107c04ec681013b133c04ec461013b051404ec09d03931ea40e4c9b903931a1c0e4c9bb039322bc0e4cacd039306240e4c65d0393019c0e4c7cb039320f43c1409d828a027608b809d919e02760ff809d86b60276466809d9596027620f809d899e0276230809d88ca0276340809d9176027656a809d813a07260c481c98e3e072638d81c98c16072655e81c98a9a072608a81c98a32072603381c9959a072643f81c991f207262cd81c986a6072612a81c98056206a04ec09d0393045c0e4c93913f1051656a8145958a05164578145822e0516467814583fe05161ad8145919a05165658145883e0516267814588ca0516340814588fe05165ae8145917605164618145839205160c28145848605161188145846e05162018145880a05162ed81458d1205160cc8145858605160e08145828a094604782518a62094633b8292822f14f408bc251022f045c13ec27d051f0a3c0ff40f390fe03ce47c80f2851f20fc147c63f115509f608b827d831209f6562827d83f6154a08bc251022f2b5408bc11704fb22bc13eca81051d045e0ff811784a2045e29e8117813a045e56a811784fa045e2328117836e045e40081179596045e41f81178c7e045e01f81178766045e0468117812a045e32a81178f6a045e55e81178a72045e3198117826e045e2fd8117848a045e4fc81178f62045e12181178f96045e43f811795ae045e56681178826045e20c8117822e0d36503834d869a13263838668892b2b3424ac87f092b23e424ac1bd127910de30e84378b7a15fa13ec53d04fb2b1413ec25104fb119413ec7b504fb2af413ec5390bdd09d623f8275848609d638c864084a314f4128cad504a307fc128c58104a309d4128c18904a31c7c128c71b04a31a1c128c8a704a322ac128c27d04a31cfc128c35304a31f9c128c251086f2b3421bc1fd086f019c21bc43d086f10dc24ac173092b1e3c24ac6c5092b0b1424ac13b092b045424ac621092b070424ac851092b065c24ac199092b080c24ac3cf092b184c24ac7b70cc909460ff82518312094638d82519156094613e825190fe094649e825184a209fe2bf827f8c7e09fe311827f812609fe015827f838209fe4328abc84fb23c413ec8f704fb21d43254275813a09d629e827595aa09d613a827d94b209f623f827d944e09f6510827d84fa09fe4dc827f937609fe4d3827f936609fe457827f959a09fe166827f8cba09fe033827f85c609fe121827f8eda09fe25d827f88ae09fe3bb827f83fe09fe264827f8afe09fe322827f807e09fe049827f826e09fe24a827f838209fe091827f842a0f5213ac58104eb07fc13ac53d04eb2b5413ac8a704eb09d413fc65d04ff090c13fc7cb04ff2b5c13fc27d04ff26e413fc68704ff12ec13fcacd04ff053413fc15704ff051c13fc77704ff0dfc13fc82304ff13a413fc31d04ff06c413fc80104ff0b0413fc3cf04ff2b2c13fc4eb04ff134413fc4190f7109f62c0827d8a7a09f613a827d8cba09f63e5827d848609f656a827d813a09f6453827d84fe09f6566827d93f209f6442827d959609f620c827d8b1609f647b827c8b170d4c2c5c66f0b17139c2e4427f90fe27e213ac09d04eb07fc13ac53d04eb2b5413ac8af04eb061413ac53904eb162c13acacd04eb019c13ac9f904eb221413acacb04eb09fc13ac31b04eb18fc13ac09304e9162e56a858b90fe162e47c858b9406162e49e858b86a6162e072858b9542207a2c0cac50b030394335453d884a14f6333866a88a329dc218409d957e027604e81fe84fb23c413ec8f90c61071e40981bc813b02740e3c6d1038f06240e3c421038f086c0e3c133038f00fc0e3c1c704fb119413ec83f04fb089c31f41c78842071e04e81c78312071e36881c7838e09f638d827d826609f601f827d8276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1162061c87f0187199c061c083018724f4061c43701871ef4061c38d01871974061c7a701871c5c061c721018711d4061c7a90187163c061c1c7018706f4061c1a50187178c061c609018718ac56d408391de020e47a80838b5a020a026cabf009b199c026c7d5009b06dc026c1bf009b04f4026c093009b0134061c2df018700fc0614175824e05d2128c07908bd071e49e81c7838e1c4a121cabf04870274121c07904872b34121c17504870394121c09d04872afc121c07904872b34121c1750487049c121c24304a3063c3354243957e090e3338582831f1c6c3c34175958a05d61c681758cce05d63de81758f4a05d632e8175831219fa093c1850cfd00a6561802983e200a62ea80298ac200a601481278126049e25c812783b6049e367863e81871f54061c4450dc90276561809d83e2027603c809d8ac2117a041cabf01071f041214079818601e618f8079810601e604e807980f2049e16b81278526049e56a81278f4e049e303812784a2049e55f81278cce049e46781278312049e38d8127957e049e0fd8127836e049e0df81278126049e1d981278652049e33481279596049e5618127838a0c4a061c08301870944061c31f01872afc061c667018701e4061c8cf01872b54061c09d01871e9c061c803018708fc061c7bd01872b0c061c313018716ec061c1fb01870b5c061c1bf018706dc061c18f0187024c061c3b301870ca4061c63f01872b2c061c03f018717ec061c279018704f4061c5010187030c093c0c1024f0744093c421024f1074093c29d024f17cc093c323024f1e34093cacd024f049c0bac11b02e90c4e55f831383f60c4e3da8313957a0c4e0c28313836e0c4e063831384f20c4e049831386520c4e1a6831381820c4e31f831395960c4e0b9831386360c4e090829c84a32b54128c09d04a30c7c128c7a704a30d84128c08304a301e4128cad504a30274128c31f04a31e9c128cabf04a3199c128c31304a3233c128c38d04a309441f3c53f07cf2b0c1f3c55b07cf1c6c1c2c189070b2afc1c2c1b7070b031c1c2c5d7070b024c1c2c3b3070b0ca41c2c63f070b2b2c1c2c6cf070b04f41c2c29d070b07441c2c445070b04641ea436183e20d865618361871a2afa1a6c739036d053e1b0814e85af2b5416bc09d05af0c7c16bc7a705af1a1c16bc18905af061416bc313157d020e03c8083810612e2128c6670e29020e56a808381060946343825185ae0946128834d88ca0d3656a834d813a0d3618f834d8f4e0d363c2834d959a0d361f38abe85af020c16bcad505af1a1c16bc31f05af07fc16bc46505af01e416bcad505af027416bc7a705af1e6416bc78505af039416bc38905af2b3416bc86f05af165c16bc09305af2af416bc2df05af0c6c55f42518106094656a8251813a094618f82518f4e094612882d786262afa128c1ff04a32b54128c09d04a30c7c128c7a704a30394128c27904a3156c128c34d157d020e56a8083813a020e18f80838f4e020e0c48083830a020e1898abe80f32b5403cc31f00f301e4041c7a90107020c128c42104a3106c128c41504a31d7c128c1ed04a326e4128cacd04a3019c3c1408380f2020e56a80838d0e020e0ff808395aa020e04e8083863e020e3d380838312020e0c280838106094626b82518efa0cb2041cabf01072b54041c09d01070c7c041c18901070614041c1ff01071e9c041c66701071d94041c2d709a101e60ff807995aa01e604e8079863e01e63d380798c0e01e6041807980f20946212825184a20e1620f838588360e1620a83858ebe0e1629c8385870a100e56584038e3e100e34a8403914e100e0778403875e100e3768403837e100e0e08403807e100e3cc840387e6100e049840391ee100e52f84038806101655f840595ae101656184058dfa1016466855e84a301e4128c42504a31014128cad504a30274128c31f04a31e9c128c41304a30d9c128c2511585104e03c8413880a104e56a8413813a104e18f84138f4e104e23284138f0a104e566841390ee104e1f38abe80f32afc03cc08300f3101403ccad500f3027403cc31f00f31e9c03cc66700f301e4209c36708272b0c209c4130833094420cc41f0833106c20cc41508331c6c20cc75f08332b2c20cc69508330ebc2eb4251880a09460ff8251813a094618f825184a2135a209c09d08270c7c209cad508271e9c209c66708270d9c209cac3082707fc209c4650827118c209c79908270fcc209c785082723dc209ca5f08272b34209cad708270f9c209c41f08271054209c71b08272b2c209c70b08272334209c86f08271e5c209c8ab0827024c209c55f0df90f9e04e83e7863e0f9e56a83e78f4e0f9e33383e786ce0f9e56183e78e3e04c2041cad501070274041c31f01071e9c041c2690107062403cc53900f3101403cc1ff00f32b5403cc09d00f30c7c03cc7a700f3225c03cc89900f30cb403ccac300f32b5c03cc77d00f3156c03cc0a900f3135c03cc07901071e64041c3b901070b3c041c08307cf00bc1f3440581ca10160c2840595aa101604e8405863e10163d384058c0e10160ff840590de10160498405811e101655e8405957e10163198405880610164158ac288072afc201c66711150e1638d8538869b199c401431f958a0c7e072866a85272b54149c8f70527281c381428f8382) (ReplayFast.packedGroup 6 0xb5e56182d7890e2b5a121cad50487128c121c4bd04872afc121c09f048712e4121c46304871194121c04d04870704121c24305af0f6416bc3db05af0dfc16bc38305af2b3416bc71d05af2b0c16bc19705af1dd416bc3c905af098c16bc08905af0fe416bcad705af06f416bc88d05af232416bcabd05af296416bc9810555090e0e0824395aa090e2518243897a090e55f8243813e090e25c824388c6090e230824388ca090e16b8243959a090e18982438276090e18f82438646090e15382438486209a191c19906472b54191c1bd064715c4191c11306472234191c68515790c7e08c83c686272b54189c4650627128c189c4bd06272afc189c09f06270b5c189cacd06270c3c189c1c106270664189c4b90627118c189c46106270624189c8b10627218c189c9f9062727f4189cacb06272914189c5e706271dc4189c19706270c4c18fc1bd063f15c418fc9cd063f223418fc641063f12fc55e431395ae0c4e35282a685af0dfc16bc06705af15bc16bc0d105af062422a409f88ca027e026809f9372027e343809f8976027e566809f830e027e0ab809f86fe027e3d0809f8d6a027e1ef809f9596027e28b809f8196027e46a809f9302027e0d4809f8b6a027e01c809f81aa027e011809f94b2027e56b809f8cb2027e510809e854f0134153cad7054f090c153c3a509e10a4e231829388ca0a4e02682938f4e0a4e1c1829387e60a4e1ef829394be0c32144c219019909460e0825184261b7a0e3c8c9038d090e1c482438752090e1a9824389ce155a10dcad504371a24449405982760166099805980b21e7a0e3c04d038f065c0e3c1bd038f0ccc56b41bd914a1fba0d2c04d034b13f40d2c5b5034b1ffc2664175813619f20b4c3b102d313143e440f399b60aca04ec47f05a101360ff804c80f310d403cc4e30a49013603c804d88be01363da804d957a013655f804d81e601360c4804d809a0276210809d883e0276565809d919a02763ce809d959a027633f809d8e36154a026c169009b03cc026c189009b2afc026c079009b013404ec45f013b1ed404ecabd013b02740bac7f7028105a603c816988be06da0a0c093028318cc31f41278f4a049e3be832c81e701e4079c04d01e7117c079c1b701e70234079c8a701e72afc079c09d01e7049c079c2c101e703cc0a0c53902831fdc0a0c4cf02830ca40a0c3571595049e03c8127809a049e22f8127836e049e55f8127813a049e0428127883e049e5658127919a0ca2079c7a901e70ddc079c4e50a49036606c80ca813b0a242c14083854e3892026c083009b013404ec0e50cd5020e03c8083824e020e270808395ae020e04e80839442020e273808387ee020e2188083957e020e467808382ea020e04180f3809a03ce0fd80f38f6a03ce55e80f38a3a03ce2d180f38e3603ce0798141828205a656681698bd205a61918169885205a6210831a828301e40a0cabf028302740a0c17502830e040a0c127028313840a0cad70283020c0a0c6f71049049e026812783f6049e09381418aa605060c2804c824f03cc093c079024f0e04093c083024f05d4093c459024f0134093c1fb024f1c6c093c7b1024f200c093c23f024f049c0a0c0e504f1049e0c2804c81ef06fc07bc19501ef0b1407bc29d01ef044409b40f3957e03ce3338582810701e4041c17501070134041c1fb01071ed4041cabd01072afc041c09d0107233c041c12701070614041c1b701072b34041c21b0107024c041c16901071234041c7b3010721fc041c08301e718fc079cacb01e7071c079c31b01e704f4079c06901dd013655f804d813a013602680f380f203ce0ba80f3958a03ce33380f3958a03ce1c080f38a1603ce38d80f38f6203ce32e80f387ee1162026c175009b2afc026cac5009b199c026c09d009b233c026c079009b0e04026c18f009b0134079ca2101e71f2c079c65d01e703cc07bc4e701ef138407bc56501ef27bc07bca5901ef07fc07bc8ab01ef20fc16f40f3959a03ce55f80f380f203ce1c080f382ea03ce04e80f388b203ce37880f3837a03ce55e80f383fe1ed2026c079009b2afc026c8cf009b0274026c04d01e705d4079c66701e70e04079c18f01e72b34079c1a501e72b5c079c4e101e71164079c52501e71bc4079c0f301ef10ec07bc1bd01ef2af407bc08f01ef050407bc1b901ef080c07bc3ed01ef0f2c07bc0f70aa106f656681bd919e06f64468494834b21fc0d2c667034b06240d2c245034b1f2c0d2c3f7034b156c0d2c5d9034b2b5c0d2c525034b1bc40d2c683034b03cc0d2c43b098d063e33f818f887e063e122818f87ee14920bac07908bd030e341878c809b2afc026c09d009b0134061c175018703940614175958a05d63d2838c81870134061c09d0187030c0bac18f0cd5030e55f80c38cce19aa026c251009b090c026cabf009b0274026c079009b05d4026c04d01870e04061c0c3034b2af40d2c7b5034b023c0d2c1fb034b06e40d2cac5034b0e340d2c877034b1e9c0d2c2db034b085422c40c3919e030e07280c381862b12026c079009b0e04026c04d034b165455e404d957e0136467804d80f20136335804d8cce01361c0804d84a2013604e804d82ea0136121804d90fe0136082804d8106013649e804d818601360fd804d8f6601362f2804d837a013602681a5911a)) (q (ReplayFast.packedGroup 6 0x2b2a01dcad5007700ec021c42500870394021c04300b71ec42844043809a010e01d8043960e010e0728043884a010e56a8043897a010e231804388c2010e25180438086016e02d80878e3e021e247808790ee021e32e8087861e021e1f18087819e021e0e08087816e021e2da8087813e2b5a02dcad500b7128c02dc46100b7118c02dc4bd00b72afc02dc03b00b7010c02dc04d00b72c1c02dc42500b712e402dc46500b7016c043cacd010f021c087c093021f023c087c1a9021f0304087c0b7021f1234087cabd021f2b2c087c88d021f043c0a7c3e3029f16d40a7cad7029f21ec0a7c8a5029f027c0a7c245029f18cc0a7c89b029f1264298410f81c6043e070810f88c2043e184810f821e053e0c4814f8a9a053e0b5814f82e6053e090814f829603ea087c3b5021f0394087c425021f21dc087c65d021f16c4087c55b021f027c087c22d021f2b5c087c469021f051c352408795aa021e55f80878076021e251808788c2021e2318087897a021e021808780b6021e5668087809a021e58380878972021e23280878382021e043810f87c6043e067810f8312043e09d810f8646043e56b810f832e15aa067c0e5019f1094067c65d019f15c4067c1970619021e0e0808795aa021e55f80878076021e251808788c2021e2318087897a021e021808780b6021e56680878972021e2328087876a021e04380cf8312033e09d80cf863e033e19180cf8aae033e103854e810f0ed4043c30f010f0394043c425010f1974043c9fd010f15c4043c771010f2b5c043c6a508d1016e026805b81c6016e583805b81ca016e212805b8972016e25e805b88c6016e230805b80ce016e02d808787c6021e04380cf8126033e04780cf8352033e05b80cf8b6a033e55e80cf95ae033e29f80cf813e033e12280cf8276033e44d80cf8c66033e0b980cf81e2033e08780cf9586033e31080cf8a62033e02980cf8296033e14f80cf9442033e46480cf900e10c204fc55b013f042c1c3408780ce021e0e08087810e027e0c4809f84a205ca043c0e5010f1094043c65d010f1b7c043c55b010f15c4043c219105d016e033805b8ade016e185805b8312016e565805b82e6016e246825080870134021cb0700870394021c425008726e4021c687008712ec021cacd00870624021c15700871974021c31d00870fb4021c1470087042c021cad7008715ac021c46900870f8c021c6a500870c3c021c30b0087150c4fd403b957e00ee25e803b894600ee56a803b813e00ee01d80439306010e38f8043957e010e25e804388c6010e2328043809a010e24780438bee010e4218043861e010e2e780439596010e1ec804387b6010e1a980438f42010e1b98043855e010e56680438086016e0e0805b83e6016e0e3805b832e016e561805b94b2016e2b5867480872b54021c0930087023c021c5b500871964021cabd00872b5c021c2e90087170c021c2f300872234021c8a500871a2c021c5790a1900ee55f803b95aa00ee01d80438f62010e00b80438e36010e28480439006010e11f8043830a09e201dcabf00772b5401dc4b9007712f401dc4610077128c01dc4650077013401dc09f0077090c01dc08d0077023c01dc1a900770a4c01dcabd007700ec021c3d900870f6c021c38900870dfc021c0bd008716bc021c35300872b34021c08900870e5c021c3930087139c021c105008708a4021c22500870154021c14d0087052c021c05b008704ec021c1330087010c07d405b8312016e0c3805b90c6021a01dcad5007712f401dc4a300772afc01dc09f0077090c01dc08d00770a4c01dc08f00772af401dc46300771b9c01dc1a90077346c01dc4b90077118401dc46500770b5c01dcacd0077399c01dc1050077223401dc05b0077229401dc627007700ec067c13b019f226c067cac3019f16b4067c7cb019f2884067c759019f0404067c3eb019f0534067c445113900ee6d5803b9ad600ee0a4803b803e00ee6bd803b99d200ee06d803b8d7a00ee56a803b98ee00ee435803b860a00ee687803b868600ee6bb803b8c9e00ee357803b989a00ee008803b85de00ee678803b9a1600ee3ab803b9ae600ee324803b8d5a00ee17c803b853600ee007803b8d6200ee005803b861e00ee047803b811a00ee7a1803b9ee200ee026803b831200ee0c2803b916200ee431803b93fa00ee16a803b9bc600ee71b803b93ba00ee17e803b8f7600ee370803b860200ee717803b86c600ee723803b867a00ee1b5803b86d200ee3a0803b9c5600ee01d80cf87be033e067814f85da053e1ae814f8e960c1a067c3bd019f0134067c5b5019f1b6c067ce37019f390c067ce61019f10b4067ceef019f20e4067c14f019f1304067ce5d019f18e4067c06d019f0af4067c6d5019f033c0b4cef702d3393c0b4c80502d302fc0b4cef302d305a432c403b862200ee184803b871200ee1d4803b817a00ee2d7803b86a600ee273803b845200ee112803b829a00ee1f6803b829600ee154803b868e00ee208803b807603ea02dc04d00b70c4402dc30900b7023402dcad700b70a9c02dc3a500b713cc02dc38900b702f402dc35300b7139c02dc22900b7089402dc05b049f093c189c1230627052c189c5df15b10b5e02682d786fe0b5e3d082d78ade0b5e1ef82d795960b5e09882d78b6a0b5e46a82d79302) (ReplayFast.packedGroup 6 0x14e077805380a605a60998169806e05a60a58ad882b70c3c0adc18902b727e45274155861e0556566815581ca055621281558c8a055631f81558b8e05562de81558b82055631b81558b62055632e8155831605560ad81558ac2055656181558cd2055647987de8227033c1f140f7884a03de24680f7959603de18580f7837e03de06080f781ca03de3da80f7957a03de36480f7822603de22b80f682270664089c57102271974089c24502271534089c1130f2d03de06080f7812603de02680f7960e03de07280f7884a03de56b80f78b6a03de1f180f7869203de1ac80f78cb203de1d980f78c7e03de2e380f78c6e03de32e80f78ab603de27580f6821f00ec0db406d807601b655f806d837e01b60db806d811a01b604a806d813e01b656a806d8f6a01b655e806d809a01b6087806d959a01b6446806d820a01b603681558666055656b8155829e05560df815595ae05562b881558ac205563f7815595860556002815594420556160815582aa10c20a7ca5d0fdd01b601d806d8f6a01b655e806d957e01b656a806d813e01b60db806d837e01b6087806d959a01b6082806d911a01b60cc806d861e01b6188806d861201b6598806d80da053e390814f8e2e053e2a6814f829e05a63f381698ac205a65618169814205a60de8169896a05a612d8169944205a653b8169910e05a64238aba81431534050c18901430234050c09501430134050cad7014316d4050c3a501431334050c2c101430314050c173014318dc050c2150143014c050c14b0143080c050c03701432b64050c3cb014302840eb414f957e053e01d814f8f6a053e55e814f95aa053e04f814f836e053e0df814f821e053e566814f820a053e036814f8a9a053e187814f911a053e0cc814f811a053e04a814f809a053e0a78169899a05a62da816995ae05a60de8169909a05a62b88169940a05a60b481c78a1a071e0c381c794b616120b4c169037d061e16681878a1a0c620b4c57102d306640b4c3d304b5053e566814f820a053e2a6814f9662053e187814f911a053e1c4814f8ffe053e317814f8752053e2d7814f818a053e2c7814f940a053e15b814f84aa053e31b814f807e053e15c814f829e05a60e88169839e0d1a0a7cac3029f1ae40a7c5ad029f068c0a7ca3f0ab901b604f806d95aa01b6187806d891e01b601d806d8f6a01b655e806d957e01b60db806d837e01b6087806d959a01b6082806d833201b6026806d90c601b62d8806d93f201b6458806d884201b60a7806d827a01b6099806d98ee01b601f806d857201b60b4806d8f4e01b66d5806d8ac201b60368187899a061e2da818795ae061e2b8818784b60b52036cabf00db00ec036c56100db360c036cac300db0524036c0db00db027c036c48f00db33a4036c7b500db2af4036cacd00db0414036c1b700db3134036c08d00db0254036c6e700db06fc036cf4300db346c036c0c500db01b40c3c173030f378c0c3c20304f105a60268169957e05a65668169820a05a656a81698b6205a64468169833205a60468169812605a60b48187899a061e2da818795ae061e0de81878ae2061e4e68187947a061e196818781ce061e118864082d32b340b4c10502d32cc40b4c30f02d322340b4c38902d31ffc0b4c62f02d30ea40b4c5af02d3163c0b4ca4902d309540b4c2e902d314b40b4c2c302d316b40b4c61702d32b0c0b4c1d1068d053e56a814f813e053e187814f93f2053e026814f8076053e3da814f957a053e55f814f959a053e082814f8b62053e431814f9162053e247814f99d2053e446814f836e053e626814f811a053e04a814f8dce053e0df814f9e86053e68d814f830a053e6f1814f98ee053e0a781698f4e05a66d5816981b605a60a481698ac205a656181699b0605a60368169899a05a62da816995ae05a60de8169909a05a62b8816994421142036c3bd00db399c036ce3700db35ac036c01f00db35ec036c64d00db1abc036c6b300db1af4036c86b00db0c14036cd0f00db0d0c036cd7700db190c036c6ad00db1eec036ce2f00db391c036c0eb00db0044036c2ef00db33c4036cd0b00db1d5c036cd7300db18ec036c36900db1d04036ce2b00db390c036ce6100db10b4036c00f00db1aa4036c6ab00db1b84036c00100db09ec036cad500db2af4036cacd00db2234036cf7100db0134036ceef00db0e24036c5af00db163c036c76700db1284036c2b100db3894036c2cd00db20d4036ce3f00db0bf4036ce5d00db08e4036c29500db01b40b4c7c902d30cfc0b4c6d502d30ec40b4cef102d33bd40b4cef702d3129c0b4c2fb02d30af40b4c63902d309740b4c1bd1495053e56a814f957a053e566814f820a053e026814f865a053e2b8814f95ae053e2da814f899a053e3ff8a4a821f0134087c37f021f019c087c01d021f019c087c37f021f15bc087c189021f05cc087c2130195027e55f809f95aa027e01d809f813e043e026810f960e043e072810f884a043e343810f9372043e0db810f837e043e25d810f8312043e566810f812a043e246810f819e043e32e810f9596043e2b8810f8616043e10a810f87c6043e16784ac813f2b5404fc03b010f1a1c043c9b9010f06fc043c4bb010f2b34043c157010f0dfc043c213019500ee01d8087958a021e072866a80b7156c3ad404391aa))) (q (q (ReplayFast.packedGroup 6 0x5c07bc38101ef005407bc0a101ef11d407bc7a901ef0c3c07bc48f01ef2afc07bc17701ef116407bc0ef01ef176407bc24501ef10d407bc43b01ef06dc07bc18b01ef025407bc08d01ef1e6c07bc675104103be01480168143005c22f4015802a028656280a181ca19aa00ac1ff002b013400ac109002b109400ac0a1002b2afc00ac017002b0054077c38101df063c077c7b501df06fc077c1b701df2af4077c09301df0254077c0c101df03dc077c63f01df2b34077c03f01df2234077c63701df03bc089418f802e117a0c1c31f0aad04260508109802a04260268109802e04261c085ea81432b2c050c98101432afc050c1ff010f005c043c45f010f2b2c043c381010f122c043c7b5010f1234043cabd010f0094043c525010f0f94043c43f0925005600b80158702005600a808781ca021e0fd8087830a021e04380a184f2028628780a19052028608480a18ab6028656b80a19586028622f80a19442028603c80a1837e028641080a1840e028621d8524810f005c043c45f010f0c3c043c087091d00560c18015802a028605081fe82ab052c16c40a18616028656680a19372028655f80a1814205560db81558f6a055604981558182055655e8155911a0552050c01708bd00560ff8015830600561858015959a00565988015862200561848015957e005600a80a1831e028656180a1809a028600b80a18702028626680a188be028624580a18f6a02860df80a18126028604a80a18b6a028655e80a18142071625a81c588660716426811c831f005c0c7c56108bd00560c18015809a005600b80158702005626680158616005656680159372005618880158612005600a818f957e063e187818f93f2063e2ca818f957a063e446818f831e071656181c5839e071604a81c58b6a071656b81c588de071651081c58f96071642681c594fe10c20c7c017031f15840c7c515031f11ac0c7c503031f103c0c7c53b031f091c0c7c38f031f0e5c42c4183957e060e5658183838a060e2128183891a060e2ea81839586060e0c78183959a060e0c181c7831607fa0c7c017031f0e040c7c45f031d071608481fe837b005c0dec381037b04140decabd037b117c0dec08f037b01840dec85f0371060e0c4886282132b2c084cabf02130c3c084c0170213062c084c18902132604084c45f0213021c4fc4015837a00561878015830a005600b80158cfe00565668015911e00560de801581ca00560c28015802e00560fd801584f2005633f8015959a005655f80158316005618480158622005609e8015802a04265618109809a042600b81098702042626681098b2a04260e78109957a04264468182802b08ec00ac109002b072c00ac015038b14542eb418b802e062e33f818b959a062a0dec7a7037b2afc0dec1bd038b2b340e2c30f038b223c0e2c7a7038b005c0e2c1c5038f10940e3c3b5038f0f0c0e3c269038f09840e3c367038f14fc0e3cac3038f07c40e3c385038f140c0e3c4b9038f187c0e3c1190aa107163d381c5957e07160de81c5959a071602681c5802e07161c081c5838e071656581c59662071626681c5838a07462ca81d1957a074644681d1830607460e781fe830702540c1c5b503072b5c0c1ca210305073e0db845e838b01340e2c017038b0e040e2c4cd038b2b0c0e2c1f1038b07440e2cad7038b09cc0e2c53f038b06240e2c54d038b00940e2c595038b2af40e2c88d038b075c0e2c095038b21340e2c06d038b11fc0e2c45f038b06fc0e2c525038b07140e7c1cf047310ec11cc43503c5075e0f8848a83a301340e8c38103a316d40e8c4b303a31b5c30241c783fe071e3d381c7957e071e0de81c7959a071e43181c78312071e0c581c78592071e16581328317005c0c5c105031506f600b81bd870206f621f81bd83fa06f622f81bd877e06f601285248317117c1a24183909a01b20b4c4230779056e14083bc823f09741de411d8f960476510884a8107007c041cd7b01071934041c6af01071acc041c2f10107047c041ccd301073344041ce3f0107041c04140ed910203b639089f881bb0374076c0ed023b0fbc08ec6c3023b04740adc7e5098103ee0a180fb829603ee14e80fb81f617820a7c7a706cd043e432865c813f0fb4112407d809a01f61bd807d869e0f62036ca5f00db1f0c2184053861e223a00bc1ff002f005c029cac500a70394335403b940a060a00bc03b002f2afc00bcad5002f1ec400bc01700a7039403e4017957e005e01d8017802e014e56a80538f62014e03e80538f62014e38d80539006014e11f8053830a09e201dc03b00a72b14029c1850aa500ee56a803b8076014e3da8053957a014e55f805380da014e087805381ee014e5668053911a014e0df8053884a014e24680539596014e0608053812a014e0268053960e014e04f805380a6053e077814f87c6053e2da814f819e053e56b814f8c6e053e2b8814f837a053e0a7815b909a056e01f815b8862056e51f862081df024c077c42501df0d24077c35901df1964077c64501df0014077c5ad01df0f4c561405395aa014e01d80538f6a014e55e8053957e014e0368053821e014e07b8053959a014e4468053884a014e24680539596014e06080538126014e071805381c2014e04f805382aa014e1878053891e014e184805382b6014e0b98053827a) (ReplayFast.packedGroup 6 0x5e5278017810e005e0c48017809a005e00a801786b2005e00b80c38702030e06180ef81de03ee07d810989ce0426089810995ae0426084811d958a04762a9811d81ca04760f7811d87be0476138811d958604760de811d847e19c2084cad70213005c084c4e702130054084cabf02132354084cacb02132324084c08f02132af4084c09302130624084c71b02131c7c084c71702131c84084c025021319fc084c44502130474084c0c1021305ac084c17302131ea4084c43b021304240bbcac302ef0fdc0bbc51d02ef28840bbc9f102ef10c40bbc88702ef1d640bbc53102ef04040bbc03f02ef04e40bbc41707d9047656b811d802e0476273811d802a047655f811d91aa0476565811d809a04761ac811d870204761ec811d87be04760de811d823a05de561817787ee19c208ec1f1023b031c08ec109023b0a7408ec43b023b0fec08ec2bf0265044e07d811389c2005a07dc08701f7062407dc0fb02272b14089c1fb0aa503ee07d811395ae044e0778113802e044e1c081138a4a044e00a8113957e044e46a81139596044e04381138312044e38f81138876044e21a81138212044e56181139442044e3e58113904207fa07dc0ef01f7013407dc01701f70e0407dc52501f71ea407dc45901f7005407dc0c301f72afc07dc8d501f72b2c07dc08d01f7025407dc08701f7062407dc35901f716d407dc39b01f71e6c07dc3e301f7109407dc0e501f7038407dc0e301f7030407dc30f01f72b1407dc1ed01f7123c07dc43b01f710d407dc17301f7042407dcac301f7053c07dc0a101f503be00b845e8187030c077c1b703fd030e00b845e81430654050c14701431adc3c74087810e028607280a1958a028621280a1802e028632e80a181de028605080c387ee030e56180c3831a175a050c04d0143021c050c0e501432b14050c01501431094050c65d0143156c050c87701430f0c050c0c3014302dc050c09501430d64050c01701430e04050c0a10227044c11440c3810e030e07280c3958a030e21280c3802e030e32e80c3818604761fb811d8bce2b0a061c08701870394061cac501871094061c65d0187156c061c87701870f0c061c01701870e04061c0ef01871164061c52501872a2c061c9ff018710ec061c1b7018706e4061c5710187030c25740ef802e117a043c08701df0134077c01501df0d64077c01701df0e04077c3d901df0c3c077c7b313f1021e5628087802e021e04380ef8e7603be56280ef8cba03be0128abe810f021c077c04d01df0054077c35901df005c077c38101df0f64050c30f014305e4050c9f901432a2c28f4087958a021e0268087802a021e1ac8087802e021e1c0808787be021e04380a1812a02862da80a1957e028656b80a19076028623780a1865a02861df80a18ab602863e180a18ae202860128174810f2b14043c04d010f0054043c359010f005c043c381010f0f64043c30f010f0f7c043c5e7010f2b0c043c46f010f2b5c043c32d010f0fdc043c07d010f15ac043c46b010f1494043c7a913f100a60308516802b0054014cac5005303943354015805200560728015884a005600b8015810e005600a80a18702028638d80a1877e028632e80a18f62028639d845880530054014c71b0053021c014c01700532afc014c0a1005303bc014cad700530054014c381005305ec014c18b005307ec014c1bf005315c4014c1bd00530474014c17700531164014c4e7005310c4014ca2100510476050811d810e047655f811d82f604760de811d81de047656b811d802a04760c5811d83f604760df811d811e047655e811d809a04764dd811d831e0476561811d896a047608e81c5911a071656681c58ade071603384a4837b0e440dec3990cb1063e0fd856083170f4c0c5cac303171f2c0c5c46f031719740c5c7b102ed05ee00a817b809a05ee00b817b870205ee1ee817b899a05ee565817b891a05ee0bd817681df0234077c09501df0054077c04d01df005c077c38101df16d4077c79b01df0f74077cacb01df1234077c17b02ed028604380a1836e07fa03ec55b00f9021e00b845e80fb1ef42e4401580fa00560728015958a005600b80158702005600a80878142021e22c8087884a021e04380ef8e3e03be39d865c810f005c043c07d010f1094043c0e5010f2b14043c015010f0e04043c0a1010f1164043c4e7010f03bc043c5d9010f1974043c087031727bc0c5c4e10a39021e00b80878702021e00a80878142021e22c8087810e062e2708ad6810f0284043c017010f0e04043c015010f01f4043c0e5010f2b14043c475010f1094043c459010f03bc043c5d9010f2afc043c18b010f10d4043c43b010f2884043c1ff010f2084043418b8e760912050c01708bd01f6026807d802e01f61c0807d814201f6192807d87ba01f600a807d831601f622c807d81a601f632c807d904a01f6566807d8cd601f62d3807d957e01f6561807d804a01f62ec807d848a01f60de807d80fa17f20c5c01708bd04260f886ee81430284084cac50213039433540a1814207fa07bc05d01ef05cc07bc0230191028605080f7802e03de1c080f7802a03de22c80f7957e03de0bb80f781de03de2ec80f781ee042607281098cba04261228109836e04260c581098126042606081098c7e042601f863681ef07fc07bc04d01ef)) (q (ReplayFast.packedGroup 6 0x524038c01f00e335ec038c64d00e31abc038c00b00e3036c038c6bd00e3117c038cf7100e32b54038cb1f00e31184038c46500e3378c038c6b300e331dc038c59500e301c405fc86b017f2af405fc6e7017f0b0405fc65b017f16cc05fc005017f024c05fc1a9017f019c05fcc4d017f089405fcacd017f399c05fc011017f053405fc157017f0bbc05fc6e9017f18cc05fc2b3017f018c05fcd0f017f33cc05fc343017f342c05fcd77017f1d5c05fc643017f35cc05fc6ad017f18ec05fc7bb017f0da405fce2f017f1d0405fc6bb017f02fc0c1c35903070d5c0c1c52d03072b2c0c1c5ad02b723f43ed40bf9e8602fe00a80bf9ec202fe02680bf9dde02fe1ef80bf874a02fe05f815b8fca056a0bdc01502f7117c0bdcad502f72c7c0bdc46102f701340bdc32502f70d2c0bdc30f02f70f7c0bdc11702f7025c26840bd81e602f607d80bd957e02f66d580bd80fa02f600a80bd88be02f656a80bd963e02f623080bd88ca02f602680bd871202f61b980bd86fe02f63ff80bd959a02f64dc80bd817a05ee0d4817b833205ee0cb817b830605ee2d7817b87a205ee0c5817b830a05ee3f5817b82f6063e08b818f84f2063e428818f8ed6063e56b818f8f6e063e10d818f80d2063e55e818f8bb6063e389818f902616b205ec373017b005405ec45f017b2b5405ecb1f017b118405ec1c1017b023405ec0bd031f19640c7c3d1031f062c0c7c225031f045c0c7c78b07d9060e6f18183802a060e22f818395aa060e026818388ca060e63b818386fe060e56681839372060e733818386e6060e1c48183957e060e7b88183963e060e231818388c2060e7a181839ec2060e0cc8183832e060e37381838b5e060e1e8818382f6060e56b818382b6060e3e58183909e060e32e81838cc6060e0c58183822e060e4fc81838306063e3db818f99d2063e4bd82d0831700540c5c04d03170dcc0c5c3d1031716bc0c5c30f03171bec0c5c3db03172b2c0c5c097085d060e22f818395aa060e4dc818388ca060e4528183909e060e6c181839ad6060e68d81838292060e00f81839af6060e32681838d5e060e359818381b6060e58f818388c2060e02681839dde060e08b818393f2060e4fe81838f6e060e4ed81838bb6060e31681838c6a060e2d68183989a060e388818385e2060e133883482f7208c0bdc52b0ba103ee03e80fb81e603ee22f80fb95aa03ee58f80fb88ca03ee02680fb8f4e03ee3de80fb8ffe03ee55f80fb912e03ee40180fb8f6603ee0c280fb8b2a03ee38180fb87e203ee13c80fb957a03ee11780fb94be03ee53280fb95ae03ee12080fb81f605ee0b3817b811a05ee2da817b84c605ee266817b861e05ee2448aca82cf064c0b3c86702cf2b340b3c61102cf23f40b3c40702cd03ee22f80fb95aa03ee23280fb8f4e03ee1f880fb94be03ee56b80fb963e03ee23080fb809a03ee04380fb811a03ee2da80fb852603ee13180fb896e03ee24f80fb826603ee09d80fb8aae03ee01380fb824603ee03580fb80b203ee02e8172810f117c043cad5010f1194043c7a7010f0fc4043ca5f010f2b5c043cb1f010f118c043c461010f0704043c0cd010f00cc043c293010f15ac043c4b7010f127c0c1407d81e601f603e8087810e03ee00a80fb963e03ee23080fb88c603ee0c680fb82ee03ee21780fb959603ee2f380fb88be03ee56a80fb8a5203ee08b80fb89a203ee1a580fb81f605ee08e867c822f174408bc415022d03ee0c680fb963e03ee23180fb88c203ee1a580fb896e03ee2b380fb8b6603ee44d80fb82ae0892043c45f010f2b54043c465010f1e9c043c883010f1ecc043c08701f71c3c1f840f3958603ce07980fb830a20a2079c01501e73d84079c45f01e73dc4079cf4301e72b0c079c07d01e703ec079c15b01e72b5c079c10d01e72afc079cd8501e7346c079cad501e72c7c079c46301e71184079c04d01e7378c079c27301e731dc079c59501e701c4079c14901e707cc079c18d01e72af4079c6e701e73134079c0f302f733a40bdc11302f705d40bdc17702f710bc0bdcacb02f714a408e4177890605de242817787da1cb208ec987023b228408ec9f9023b2b3408ec4bb023b019c4194113899a044e1ef81139596044e1a581139142044e0d88acc82130634084c32d02131004084c10b0bfd03ce6d580f39ad603ce00f80f39af603ce32680f38d5e03ce35980f3801e03ce35480f38d5603ce06d80f38d7a03ce43580f381e604266878109868604266bb81098c86042635681098f76042671781098d76042666d8109812604260c6810988be042656a810988c604262328109809a0426777810999e2042668581098eae04266b981098c7604261b481098e82042671581099c92042641c810985da04261ae8109867a04261b1810980c6042618b810980220426039810985c2042661b81098922042633e81099026042647e810983b6042631a871081f72b0c07dc45f01f72b5407dcb1f01f7118c07dc47d01f7092407dc7a701f7021c07dc0c301df16d4077c6c10ad5030e1ff832c810f0614225407d802a01f622f807d95aa01f658f807d88ca01f61b9807d8ffe01f63d3807d8e3a01f6046807d835201f632c807d817a01f61e8807d890a01f6112807d89a201f60a6807d828e1dda00bc07d002f1f2c1864015802a) (q (ReplayFast.packedGroup 6 0x54024cf6100930134024ceef00932b5c024c11f00931b0c024c6cd00931304024c83900930bb4024c35d00930cf4024c3630093018c024ccd300931ba4024c3eb00930374024c7971ccd011e0728047884a011e15d804784c2011e38a804795ae011e3dc8047802e0b3a015c1c100572b54015c7a70057053c015c3f100572b0c015ca5f00571a9c015c15d00570644015cad700570b14015c56b005704641e64021800e008638f80218e3600860c48021802a008658f802188c600862308021804200ae01580478126011e04680478352011e55f80479156011e02380498fe2012631f804986b20126024807d8b5e01f6062807d8f1e01f60b9807d829a01f61f6807d8eee1e2a023c04700fb06a403ec45f00fb2b5403ec68700fb2c7c03ec46300fb118403ec46500fb1ffc03ec3f100fb204403ec22f00fb2afc03ec09300fb012403ec35900fb0d2c03ec52d00fb16cc03ec5ad00fb019c3ec4049809a01261ec804987be01260328049809201f6114807d844a01f6065807d808201f60a6807d829601f60a3807d80be01f63bb82f680930054024c3e90093159c024c22b00931a0c024c09700930534024c77709a1011e0d48047963e011e23080479586011e03e80478d4e011e1f4809e80570054015c45f00572b54015c00700570624015c71b00571a1c015c72100571c5c015cb1f0057118c015c46500570134015c1c10057179c015c19700572b0c015cabf005722ac015c04700571fcc015c7f100571f9c015c10f00571b1c015c77500572144015cabd00572b34015c2e9005701cc015c34b005701a4015c04900570334015c26d00570f7c015c29700570814015c0b3005720bc015c09700572294015c42f00571344015c02b010f2b2c043c421010f2024043ca01010f0604043c32b010f0ff4043c555010f231c043c5d3010f15b4043c57305b90126566804995aa01263438049871201260c580498b1e01261a980498e26012612a80499026012601580498b5a14c2023c007008f1c6c023c5e7008f2b0c023c189008f2afc023cb1f008f0704023c199008f117c023cad5008f1a1c023c463008f1194023c04d008f1ffc023c3f1008f2044023c85f008f08bc023c067008f2b34023c8fd008f0334023c65b008f16b4023c205008f20bc023c325008f0d2c023c7cb008f0c3c023c5db008f1edc023ca9d0c19008622f802195aa008600380218e3e00860c480218e3600863438021963e0086230802188ca008602680218f4e008655f80218ffe00861f880219156008652f802195ae00860108047811a011e04780478b6a011e149804784c6011e2668047896e011e24f80478276011e09980478aae011e0068047804e011e03580478246011e023804982e60126024808780ce021e12c83148043117c010cad500431194010c71f00430624010c71b00431a1c010c7a700431ffc043400788be001e56a80078042001e3d88007800e02f607283c4800f001c05ec45f017b119405ec021017b04a405ec389017b05ec05ec463017b159c05ec0cd017b06a405ec225017b057c06540078042001e22f800795aa001e4dd800788ca001e37a800795ae001e09480078712001e58f800788c2001e2ca8007957a001e05e8007811a001e0d280078b6a001e14980079596001e24f8007800e14d205ec45f017b119405ec021017b04a405ec389017b2b5405ec0bd01872b0c061c7bd01872afc061c59501872af4061cb1f0187225c061c185018709e4061c7b10187200c061c9bb01871bd4061cad701870bd4061ca65018708bc061c46301871184061c04d0187059c061c0cd01870704061c03301870a4c061c263018715ac061c4b70187127c061c30f0187155c061c28f02c102f622f80bd95aa02f64dd80bd88ca02f637a80bd95ae02f63d880bd963e02f623180bd817a030e2da80c38ad6030e0c881c0817b2b5c05ec47d017b08f4061407d802a01f658f807d88c601f6230807d958601f60c6807d82ee01f633e807d845601f60f4807d8b9601f607a83ec8043008403ec0e500fb109403ec46300fb118403ec07d017b02f4077c65d01df156c077c01701df1f2c077c3cb017f1ee456b40bd804202f603e80bd884a02f658f80bd88c602f623080bd958602f60c680bd82ee02f60ed858880fb039403ec42500fb117c03ecad500fb2c7c03ec46300fb1e9c03ec14f00fb226403ec32d00fb2b0c03ecad700fb1df403ec0ef07fd01c61ec807187be01c618780718ad601c616a8ad6804303cc010c45f00432b54010cb1f0043118c010c461004303ec010cabf004302f4010c17b0043159c010c07100431ecc010c185004309e4010c235004308cc010c5950043161c010c65b004316cc010cabd00430014010c093004306a4010c067004318cc010c22500432b34010c14d00430fb4010c14700431ddc010c02100fb0d6403ec63f00fb14b403ec7f500fb16b403ec8fd102100860bd80218b6600860338021959a008602e802180be008600a802188c600862c3802188be008656a8021963e00860268021852e00861ef802189a200861c58021822a008656c80218276008609f8021823a0082038c46300e303ec038c0bd00e305ec038c56700e303cc038cabf00e303ac038c07d00e3360c038cd6b00e3003c038cdab00e31aa4038cd1b00e3) (ReplayFast.packedGroup 6 0x11e20d80be802f001c00bc5a5002f005400bc017008f0624023c71b008f1c7c023c1ff008f2afc023c1bf008f22ac023c199008f011c039c3c100e72b2c039c7e100e72b0c039c073010b2b5c042c7cb010b021c042c5290109021e56b80879586021e0c480878842021e3a6808793de021e4bc80878276021e2b480878bda021e52d86b8810b1f84042cac3010b0054042c3c1010b2b2c042c1b7010b0234042c093010b1ed4042cabd010b2afc042c085010f0d64043c3d1010f14b4043c725010f0014043c80d0b5902163f080859586021632a8085809a021600a8085878202165658085808e02160df8085833202163da8085957a021655f8085836e0216267808589aa02161ef80858d7e021623f80858962021656680858bb60216002808590160602039cabf00e71c6c039c7e100e70054039c1ff00e71954039c04d00e70f04039cacb00e70624039c04700e706fc039c19900e722ac039c1b700e70234039c09300e71ed4039cabd00e7229c039c5a500e71a1c039c26300e705bc039c4f100e70e94039c30f00e701cc042c0b1010b0db4042c359010b18fc042c7ed010b130c042c5b3010b0a94042c067010b0b9c042c77700b1020e3a68602808f06fc023c1b7008f0234023c015008f0dcc023c5af008f0314023c3d1008f0214023c481008f106c1d7402b930e00ae15687fc802f001c00bc5a5002f005400bc04d002f07fc00bc8a7002f1ed400bc1b7002f2afc00bc1bf002f2af400bc08d002f066400bc02b002f054400bc7b1002f021c00bc047002f1f8400bcac3002f027c00bc01701070124041c0690107019c041cacd010701ac02c4047800e011e0ff8047836e011e2d28047837e011e0108047830a011e104827880570054015c1ff0057001c015c1bf00570664015c1b700570234015c7b500572af4015cabf0057229c015c5a500570134015c7e1005700ac023c0470107021c041c049010701a4041c06701072b34041c06b0107133c041c7f701070164041c35701071fa4041c329159501ae210806b883e0dba02ccacd00b32b0c02cc1ff00b3211402cc4d700b3133c02cc2c100b311fc02cc35700b3001402cc5db00b32b2c02cc5ad00b314a402cc809115901260ff80498b66012600e8049810a012618785d0808f26e4023c687008f012425d402b800e00ae55f802b8b4a00ae023802b8fc200ae561802b802a00ae0ff802b837e00ae0cc802b836e00ae046802b812600ae3da802b957a00ae041802b810e00ae04f802b8c6600ae00b802b865a00ae073802b905a00ae101802b959600ae0b9802b8056016629480598606016626b805993f2016608e805984d6016613a813a802f001c00bcabf002f1f8400bcac3002f07fc00bc7b5002f2af400bc633002f06dc00bc08d002f021c00bc093002f229c00bc04d002f156c00bc01700b31f2c02cc3dd00b3133402cc3df00b30b3c02cc55100b320bc02cc30f00b32b2c02cc35900b312a402cc06b00b3032c02cc9f900b314b402cc05f00b3017402cc98700b3189402cc0df00b1027e453809f830a027e12f809f865a027e3e5809f905e027e3b980ca810f0054043c1ff010f16bc043c18b010f174404240839372020e343808389760126566804982ae0126109804986fe032a023c1ff008f001c023c1bf008f06dc023c021008f0614023c20904f100ae210802b882a00ae3f1802b8f2e2b32010c7a700430cb4010c89900431df4010c7f907fd001e00a800788c2001e58f8007800e00860c480218e36008638f8021804200ae212802b957e00ae455802b8056011e04980478182011e0b9804787da011e36280478c7e011e09d804786b2011e08a84d08057001c015c71f00571c6c015cb1f00570084015cabf005722ac015c0e50057378c015cc4d0057038c015c0e100572c1c015c4250057117c015cad500570624015c687005733a4015cd1b00571c84015c71700573dc4015c46300571184015c46500573d0c015cd6b0057003c015c1c1005700ac023cdab008f0284023c0db008f0524023c5e7008f065c023c6bd008f007c023cac3008f360c023c6e7008f35ec023c0eb008f1aa4023c64d008f0044023c6ab008f1abc023c217008f1acc023c305008f343c023c343008f35dc023c643008f1ab4023c7bb008f38bc023c6bb008f011c024c7e70093043c024cc77009303dc024cabd00930bbc024ccf10093342c024c757009335cc024c63b00930da4024c741009338ac024ce4900930004024c049010701f4041c8730107019c041cacd01072294041c27f0107021c041c3590105021e55f80878aaa09fa041cd8301072b0c041c199010733a4041cd1b01070054041cf6101070134041ceef010735ac041cacb010738dc041c41f010710bc041c13d0107390c041c13301071edc041c11501073984041c03701071d3c041c7970107041c041cacd0107399c041cad90107020c043c39b02d101f655f807d8c2a01f63008530809335ac024cd1b00930524024c01f009335ec024c64d00931abc024c6b3009333a4024c0db00931af4024c21700930c14024cd0f00930d0c024cd770093190c024c6ad00931eec024ce2f00930bbc024ccf10093342c024c757009335cc024c63b00930da4024c741009338ac024ce490093003c024c6a900931aac024c6bb0093))))) (q (q (q (ReplayFast.packedGroup 6 0xb61e9802d842a00b6042802d958600b625d802d95ae00b63e5802d804200b6212802d898600b60d88058801f003c016c04f005b06a4016cb1f005b117c016c461005b1194016c007005b139c016c71f005b02cc016c087005b1e9c016c02d01270054049c0070127013c049c08d01270254049c08501272b5c049c08f01272af4049cabf0127170c049c093013f109404fc0e5013f0ecc04fc531013f197404fc359013f01bc04fc55b013f1f2c04fc4d1013f196404fc375013f21e45614087800e021e273808788ca021e00a808788be021e02680878166021e0278087963e021e17f80878af6021e00b8087959a021e32c808780ce0362016c04f005b001c016c015005b0134016c017005b20c4089400f809e003e047800f957a003e00a800f957e003e58f800f801e00b60c4802d8c6600b609d802d88be00b6230802d88ca00b6003802d89ce00b6046802d812a00b638d802d813e00b6343802d80ee00b6080802d87e200b6043802d8fe200b6566802d805a02d603380a1822a03c2007c45f001f1194007c007001f139c007c2f5001d021e561808789ce021e55f80878126021e2bd808786a6021e479808791fa021e2d680878aba021e2988087810a021e1ac80878fd2021e56b80878f6e1d62007c04d001f001c007c4e7001f1194007c015001f117c007c0b3001f1184007c09f001f1ba4007cce9001f2c7c007c04f001f023c007cabd001f2afc007c08d001f021c007c00f01430394050c7b301430c6c050c01701430ee4050c65901431fd4050c0d3014300841ef400f809e003e626800f957e003e075800f86be003e6b5800f9a36003e096800f86ca003e6bd800f802a003e22f800f9ee2003e58f800f811a003e04a800f800e003e7b0800f801e02866f180a19106028663b80a19b56028643580a181b6028604280a18292028635880a199b6028600880a195ae02860b480a19a1e028635580a199e2028603180a18f9602861a180a19a1602861b180a18cba02866bb80a18eae028619e80a1884a028632780a19ae602861b580a18d5e028632480a1874e02861b480a18d6602863dd80a18e82028671780a18d760282059c38901670dfc059c66d06a5027e00a809f963e027e027809f800e027e026809f824a027e08d809f82da027e062809f8182027e00b809f89de1962043c015010f001c043c461010f2b0c043c077010f0614043cde3010f3614043cd6b010f346c043cce9010f0434043c12d010f0d94043cd7b010f1934043c04f010f3134043c095010f02d4043cc77010f21ac043ccdb010f33c4043cd11010f0d0c043cd77010f190c043c3ab010f1acc043c00f010f0eb4043c6ab010f117c043cf71010f06a4043cb1f010f1194043c4e7010f024c043cf61010f03f4043c137010f00fc043c087013f027c059cad7016705a4059c273016736ac059c1490167051c059c6ad0167342c059c4bb01671eec059c75701670d4c059ce2f016735cc059c38901671aec059c63b01670da4059c74101670284059c425016702dc059c1db0459028602780a1812a028602680a1811a028637380a1800e028600a80a19dde028600b80a18cb202860d880a181ae1f5a04fcac3013f11f404fc249013f07a404fc7a704bd021e561808788c2021e07e8087963e021e2328087957e021e0a28087858a021e2ad80878906021e122808789a2021e217808783ca021e212808786b2021e1a580879596021e0d880878a5a021e566808782b6167203bc445058d013e027807795aa01de22f807783fe06da027c321009f021c027c04f00ef1ec403bc00700ef01dc04fcb1f013f1dc404fcb07013f070404fc219013f032404fc067013f2b3404fc777013f01ac04fc1890889021e58f80878382021e03b808788c2021e003808789ce021e20a808787e6021e25d8087824a1fea03bc01500ef2c7c03bc46300ef013c03bc0e500ef109403bc00700ef070403bc077010f065c043c085010f2b5c043c571010f1c7c32e4077802a01de58f8077838201de0cc807788c601de2308077809e01de55f8077960e01de2128077800e01de03b80878f62021e38e80879586021e0cb80878432021e064808780c2021e55e8087810a021e56b80878ae2021e12280878276021e22280878c66021e332808780421eda042c8230b5501de003807789ce01de027807787e601de134868680e70dfc039cacd00e726e4317404f8642013e22f804f800e013e56a804f963e013e0e0804f809e01ce10a84ba809f139c027c465009f2244144404787da02e2016cabf005b0054016c1ff005b10bc016c4d1005b2b2c016c3590651008655f802186b200861e880218c7e0086002881c80032b2c000c78900030004010ce35004338ac010c1d90043390c010c02d0043398403b40178696005e2688017812e0f7a003c017000f2afc003c425000f001c010c015004307fc010c7b500432af4010c021008f0624023c71b008f0d34023c1b7008f06fc023c0c1008f05cc023c04f008f0484023c777008f1fdc0a04021800e008600b8021802a00860ff80218f6a008655e8021957e00861e08021959600862e2802181ca008621280218b4a00864538021836e00860df80218126008601080478fc2011e56180478c7e011e06780478cba011e3fb80478ab6011e3e58047859e) (ReplayFast.packedGroup 6 0x5e00380178f5e005e03a80178ffe005e1ec8017861e005e2e8801783fe005e0588017815a005e56580178c7a005e1088017905a005e00b80b3836a02ce231865a815b001c056c7af015b01d4056c71b015b26ec056c00f015b1ffc056c3d9015b0c3c056c5d1015b0f7c056c0a1015902c600380b1803202c63d780b180ea02c63b080b18e3602c64dd80b1801e02c63ff80b187b202c618780b18ba202c61ef80b1877e02c619680b18ab602c605680b180d202c642a80b1833e02c627380b1804a0bd2056c007015b145c056c09f015b06d421c40a1800e028600c80a180d2028603380a180c20cd203ac00700eb1c6c03ac7af00eb0f0c03ac0750143001c050ca09014326ec050c71b01430284039c46500e5021e04f80868143001c050c7af01431c6c050c12b077d027e1b9809f8162032a043c061010f13d44074075800e01d638d80758f5e01d61e1800f957e003e1ab800f9596003e33c800f9376003e1a5800f86a2003e027800f8ace003a039c20100e71944039c60f0d25003e299800f8196003e1c4800f8df6003e1bf800f86e6003e007807389ea2af2026c4091585000e55f80039596000e001804d8cf20136026804f9596013e003804f8032013e034804f80ce013e030804f959a013e55e804f9372013e43e804f8b8a013e404804f8bba013e296804f8e26013e1fe804f8e5e013e111804f91fa069a026c34b009b0d44026c5670a65000e001804d88420136565804d90820136003804d957e013600c804d809e0136034804d80ce0136030804d959a013655e804d9372013615a804d8b8a0136404804d940201362ee804d809a1c9a027c003009f2c54027c421009f2afc027c04f00e7027c039c51700e72b2c039c84100e7001c039c7af00e71ffc039c07300eb0dec03ac53300eb139c03ac00700eb285c03ac06b00eb2b2c03ac01900eb1ebc03ac075010f02e4043c279010f1a24043c5ad010f02cc33440758256001a027c003009f106c027cb15009f2b0c027c517009f001c027c7af009f0e24027c7ff009f01cc027c381009f0dec027c465009f2824027c3f5009f139c027ca75009f01d4027c47d009f16bc027cad7009f1de4027c19d02ed000e56580039082000e55f8003800e000e00c8003810e000e050800380d2000e033800380ba000e030800380be000e02780038bba000e5668003957a000e15a8003820a000e2e2800385a6000e34b80039012000e34880038e26000e1c480038446000e47e8003819a000e01a800387be000e056800383fe000e1ec800387be000e0328003899e000e00b8003817a000e56180038376000e1618003800620da05ec103017b02a405ec13b017b2b5c05ec18905a902860ff80a081731c5405cc2bb0173156c41740b58c8a02ce5ad85308143001c050c7af01430214050c7ff0a2d027e003809f8f5e027e4dc809f959a027e033809f86fa027e2fd86868127019c049c37d012717ec049c0a10275021e00380878f5e021e4dc8087912a021a042c4650109021e2fd8686810b2824267407d8d2e04ca036c3a500db0dcc036cad700db0f7c036c39100d901ae0c489f8809b0a64026405984aa163a010c7af0043097c010404f80c2013e55e804f80d2013e39186fe809b0ac433d40218a2e00860ab819e802b11b456b4007800e0056562801581ca19aa007cacd001f17a43714007809a001e003800f802a003e010800f95aa003e1c0800f8f9e003e08d800f8f52003e027800f957e003e012800f88be003e0078059884201660478059957a01660c480598e36016633f8059959a01660ff8059915601660df80598782016620a80598eee016656580598df20166063805990fa0166404805980d201665618059830201660ef805980fa0732026c015009b0084026cad5009b0e04026c7cf009b1ea4026c45f009b003c026c1ff009b0f04026c5d1009b0f94565402180b200860078021800e00860ff8021882a008620d8021837e0086010804d8312013638d804d888a01360ca82c48043013c010c08f00432af4010cabf00430134010c01500430164010c1ff00430f04010cacb00431714010c00f004306fc010c41b00431054010c42100430234010c095004301ac010cacd00430dfc010c08500432b0c010c08700431094010c0c100430f0c010c0cf00430084049c7b101270f8c049c1790f05021e0268087801e021e0358087959a021e1bf80878836021e0278087811a021e003808782c6021e1878116810b0f4c02cc00f00b312dc02cc45f00b3118402cc46500b3001c02cc4e700b3013c02cc04d00b30bd402cc0b300b30164042c189010b1114042c793010b1b14042c0c1010b019c042c3df010b111c042c5b5010b034c042c449010b125c19b4059801e016620a8059809e01660d4805988c2016602c8085884a02160728085816e021643b808584de197202cc00700b3139c02cc45f00b3119402cc00f00b302cc02cc41f00b32b2c02cc4b700b3118402cc521022d00b61fb865c801f001c007c015001f003c016cad5005b013c016cabf005b0094016c45f005b07fc016c3c1005b1fdc016c3291595003e027800f811e003e55e800f957e003e00a800f801e00b60ff802d878200b6565802d8b8a00b60df802d833200b6046802d908a00b62d7802d899e00b604a802d800e)) (q (ReplayFast.packedGroup 6 0x5c002c021000b2b5c002c09b000b1a0c002c5c9000b00d4002c18d000b06b4002cac3000b001401bcacb006f235401bc4cf006f105401bc41b006f011c1d7400595ae00161ac8005883e00162a680058782001626d800582220016464800588f600162d68005800a00de13b8037858200de03c803788820b1201ac1c3006b08a401ac463105d008600380218f5e00862b8802180de00860e1802187720d0200bc007002f06ac0244009804200260078009800e00263d78009957e00263ff80098e9200260ff800980aa00260018009814e00261ab8009883e00263d08009899a00261ec8009861e002602b800980b600262e48009802e002656b80098ad60026172800988c600261508009866200261e0800989b600265618009850a00261418009857e0026247800988fe002655e8009826e0026351800980b2002600481a2802f18f400bc357002f0f6400bc311002f133400bc065002f107c00bc0a7002f07fc00bc017006b062401ac71f006b153401ac133006b00dc01ac07b006b00d4066407b820601ee56c807b958601ee083807b8f9601ee3db874e802f07fc00bc32d002f005c03dc57100f70fcc0e1405b86ae016e1ec805b861e016e20f805b83fe016e3d7805b84be016e038805b80f6016e02d8ad680e30f64038c31100e31c7c038c54d00e304cc038c0370081016e03a805b8d2205f202ac1ff00ab008402ac00700ab1ebc02acabf00ab1ffc02ac08f00ab06ac02acabd00ab1a5c02ac6a300ab1a4402ac05b00ab0f7c02ac5b500ab2b5c02ac50d00ab0154038c63d00e30244038c01500e31564038c09700e1015602d805587be01562da8055812a01560468055800e01563d780558ab6015612f805580aa02be27380af81a602be136858480ab016c02ac3d900ab0c3c02ac3df00ab001c02ac1ab00ab07fc02ac07100ab0154057c5d10159015e273805787e2015e01280578a0e015e06680578bf6015e10e81708083015c02040a780ba029e05780d080b32b3402cc8f300b3016454d409789ce025e01283f080e3003c038c71f00e30624038c05500e30074038c17300e30534038c14700e3050c038c14b00e31ddc038c13300e304ec038c02700e30034038c071012f08a404bc593012f029c04bc747012d01c60c4807080ab02ec02ac05f00ab017402ac22900ab089402ac05501630534058c14701631ddc058c133016304ec058c00d01630104058c35701630d64027404187be01061ec804180ca01060208ad88137139c04dc4e107e101ee2ad807b846e0cb203ac5a100eb0b5403ac3b700eb0c3c03ac5eb1595005e00b80758ae20cb2038c3e9019500ee033803b82e600ee40b816a8043001c010c7af00432afc010c01900431ffc010c761004307fc010c199004300ec010c1c300430ee4010c8110043118c010c46100430fcc010c22f00430084038c26100e3158c038c22900e3067c038c82f00e3042c1f6402183fe00860cc8021838600862318021800e008600c80218672008601080718b2a01c632d8071957a01c617480718c6601d201dc00700772afc01dc01900771ebc01dc7610077066401dc00f00771ffc01dc08f007700ec038c26900e30984024c0b700930304024c229009305ac024c4e70093141c1f8403b957a00ee0cc803b809200ee02d803b87be00ee01d87f880b70d5c02dc35900b70d2c02dc04f0b6500ee007803b83fe00ee455803b831200ee003803b836a00ee00c803b87b200ee187803b8076016e565805b8142016e362805b80e2016e267805b939a01ea01dc3d900770c3c01dc3df007716d401dc007007706d401dc199007707fc01dc41f0077148c01dc7a100770f0401dc4db00772b3401dc05b0077273401d4049800e01260da804983fe012600c8049802a01260c280498c7a01263198049842201261e080498496012200ac08d002b001c00ac7af002b0cb400ac55b002b025c00ac5b5002b0054048409787be025e266809787a2025e1ac8097809e027a048c095012305d4048c09b106101d62d4807583a6054a038cabd00e3003c038c1ff00e322ac038c71f00e30624038c00700e30064038c0a100e30b4c038c16b00e31b14038c13b00e301c403acacd00eb04c403ac43d00eb2b0c03ac2eb0a3101c643e807189be01c60bf877a80772af401dc4df007700ec038c17f030d016e04a805b88fe016e04b805b8cb2016e33e805b8722016a00bc1ff002f0f0c00bc32d002f11b400bc55b002f2a8c00bcac3002f27f400bc109002f0c3c00bc461002f0f8400bc0ff002f02540ba400f8e36003e003800f8f5e003e1e1800f957e003e003800f8f5e003e00780178a4e005e33380178de6005e2ad863c801f001c007c00f002f01d400bc9bb002f1c6c00bc7af002f1ffc00bc3d9002f0f7c00bc30f002f174400bc01700e30244038c69f00e31a34038c69d00e301c455e4091800e024600c80918f5e02463b0809183fe024639480919586024604880b1815a02c60b280b1846209e2056c007015b145c056c0cb015b06d4056c0d5087102461968091824e022e3c8808b87e6136a038c0ad00e30244038c08b00e102b60308516802f001c00bc7af002f005c056c075015b1ffc056c007015b1a74056cabd015b023c056c007015b1a74056cabd015b018428b40178e36005e4dd8017801e) (q (ReplayFast.packedGroup 6 0x8e42981e680430034010c71f0043004c010c0290043001c010c7af0043005c010c0050043009c010c1ff0043003c010c7bd00431ffc010c3d900430f7c010c06500430624010c0230043001c010c7ff00432b5c010ca5f00430fcc010c59500432af4010c51300431a8c010c78100431434010c021005f18a426a4029800e00a600c8abe804f2b0c013c007004f1ebc013c017004f1ffc013c3d9004f0f7c013c065004f0034013c71f004f0624013c00f004f009c011c47d004716d4011c39f0047000c011c41f0045009e00380278f5e009e00b8027801a009e561802783f2009e00980278ffe009e1ec8027861e009e002802795ae009e52f802787e6009e04180278b2a009e55e80278a26009e35180278a1a2802011c1f900471a9c011c4db00471404011c13b0047009c00ac0f1002b01740814013802e004e0028013800e004e00a80138e52004a00ac007002b1ebc00ac761002b006455f4013800a004e00380138e6a004e00680139586004e0fc80138f5e004e00b80138ffe004e1ef80138312004e00780138026005656b801594be00561f8801587e6005600a80238cfe008e0e180238106008e39b8023959a008e0478023902a2af2009cac3002707e4009c3df00270624009c47d002716d4009c395002703fc009c0030027004c011c0cd0047118c011c41f004701c40174015800a005600380158e6a005600780158f5e00561f88015953600561f980158cfe00560e18015959a00562da801591fa005200bc007002f001400bc023002f2b0c00bc729002f1ef400bc00d002f00d400bc47f002f176c00bc029002f285c00bca15002f1c8400bc717002f062400bc00f002f1ebc00bcabf002f005c01bcad7006f187401bc5ad006f186401bc479006f299c01bc62f006f0f6401bc3df006f0c3c01bc3a1006f00dc01cc03b159900de533803791e600de3ee80378b3600de13e873c806b282401ac465006b01241fa4029800e00a6504802988ca00a609580348047001c011ca0900471194011c00500471ebc011c1f900470fd4011c3c1004711fc011c47d004701b4011cad70047297c011c62f00470f7c011c00700472824011c465004712c4001402195ae00860038021890a008615180218a1a00863488021957a00860238028802b2b5c00aca5f002b1f0c00ac731002b1ccc00ac50d002b144400ac0e90b090036002800d800e00363d7800d802a00363ff800d87b20036187800d8ba200361ef800d957e003600c800d80420036561800d91060036394800d8c7a0036100800d830a00363b0800d815a00362ca800d80be003602e800d957a003634b800d80fa003609d800d801a0102010c00700430014010c7af00430054010c7ff00430f64010c30f00431744010c02100472b34011c7a1004715bc011c003004706d42fc402183f200860078021800e00863d78021800a008655f8021802a008600c80218ffe00861ec8021861e00862e8802187be008603280218042008e01b802380a6008e011803980c200e602f803980ba00e655e80398a2600e634b8039827600e6081803980ea13e2011c06500470c3c011c0cb004705cc011c0390047008c02ac48f00ab218c02ac13b00ab04cc02ac8491595014e2e880538f5e014e12f8053830a014e4fe80539162014e1398053865a014e56b80538efa014e26d80538772014e1ea80538a5e014e227805388a6014e171805388c20b1201bc007006f001401bc015006f1ebc01bc7ff006f0f6401bc30f006f174401bcabf006f006401bc021006f07e401bc3df006f019401bc761006f00dc029c32d00a718f4029c18500a702b4029c23b00a7017c029c05d00a70284029c10300a72b2c029c053027900de3be808a80431ebc010c5f9004302a4010cad70043117c3aa4015800e00563d78015941200560398015910600561968015958600563be801583f20fd2002c007000b1ebc002c005002b1ea400ac9b9002b2b3400ac015004307f41e14015800a00564dc8015959a00561bf801580ce005600a8021869600861a880218ace032a00ac005002b26e400acacd002b1ea400ac1fd002b001c00acabf002b008400ac003002b001400ac9b9002b2b3400ac37f002b1ecc00ac1ff002b06ac00a4021800a00864dc8021959a1e82002c007000b1ebc002c037000b1094002c3c3000b2afc002c019000b0014010c359004318fc010c1ff115500160038005806e001655f80058f5e00161348005800a008602a8021959600863ae8021800e00860078021814200860ff80218f1e00860428021804205ca02cc0b5157d015e36285f880ab001c02ac00500ab282402ac46500ab07fc1e040179586005e23f8017800e005e3d780178f96005e2c880178bb6005e30a80178b5a005e1328017802e015631783de806f001c01bc005006f1d7401b4049962a1362023c061008f027c27a4037800e00de0028037941200de2328037825600d60078035957e00d600380358f5e00d60ff80358bf600d61e08035959600d60018035814200d619480358f1e00d60b980358fee00860a68776802f11fc00bc547002f1f2c21340098ace032a002c007000b2afc002c019000b1ebc002c7ff000b003c002c009000b1094002c3c3000b09a4002c261000b158c002c1ff000b22ac002c63f000b14c4002c359000b) (ReplayFast.packedGroup 6 0xe656a8039870200e656b803989c200e622f84f6806f000c01bcad5006f0e0401bcad7006f138401bc4f708bd00d60228136804f03f4013c7cb004f156c013c1f9004f00cc013c45d004f04dc013c099004d008e001802395aa008e0118035870200d622f84f68047000c011cad50047008c01ac43b006b2b5401ac381006b117c23a402d877e00b61e1861a804f00fc29840238006008e56a8023805a008e270802395ae008e010802389c6008e07e802389ca008e01380238702008e0038023957e008e00c802383f2008e00a80238312008e0c28023848a008e014802383b6008e0198023804600d601a8037959600de20f8037826e00de01f8037808a00de01e80378a6200de5278037957a00de04c80378d4600de3488037888610aa01acad5006b016401ac673006b10ac04c402383f2008e001802395aa008e1c08023800e008e55f80238032008e01780239596008e21780238782008e0118035890a00d60ea803588ba0c9a017c059005f00bc04c403383f200ce0f180338a9211ca017c1f9005f2b54017c42b005f0d44017c45d005f1ea4017c3e5067500560fc80158006005656a801589c2005656b801589c6005633f801580ee00563778015959a00563c980158eee0056565801590fa00563d4801585c60052016c027005b001c016c003005b2b54016c7d5005b1384016cad7005b1514015c0e51051009e0018027957e009e56a80278702009e012802788be13da00ac1f9002b001c00ac027002b09ac00ac6a3002b01ac00acabd002b1a9c00a402785aa009e28680278312009e500802788420b1a010c021004f000c013cad5004f117c0d7402389060fb2010c0230043000c010cad50043117c010c00300432b54010c38100431c7c010c47500430084013c41f1595008e566802383fe008e001802395aa008e01380238056008e22f80239306008e001802395aa008e38f80238702008e0038023957e008e00c802389ee008e23a802380fe008e012802389c2008e3d4802382f2008e002802395ae008e076802387b2008e4ed802393b2008e07280238cba008e011802d8a8200b655e802d814a00b62e1802d851a00b656d802d89be00b62ba850c8057001c015c00300572b54015c38100572afc015c0190057117c015cad500572afc015c4f7005700ac2674027800e009e566802783fe009e3a980268057009400240278006009e56a802788be009e001802795aa009e38f80278702009e23a80278056009e3d480268053009401640278702009e1e18027810227e2011c98300471c7c011c00300472b54011c381004713dc011c061004711d4011c673004705e4011cacb00470f8c011c2ab00471394011c089004713d4011c6df0047094c2b34021930e16fa00bcabf002f23343e9400f957e003e022800f807a010a004c061010d00161ac80058b9a18fa001cabf00070014001c00f0007000c004c4250013001c004c7af001309a4004c1ff00131a1c004c009002f004c00bc8cd002f2b2c00bc41f002f233c00bc35b002f006400bc023002f1a0400bc811002f06d400bc0930d31004e0038013957e004e00c80138c7e004e02280139156004a004c00700131ebc004c2ff0007001c001cabf00070064001c7af00070014001c017000717ec001c68700070084001c1ff00070024001c0230007107c001cacb000720040014023957e008e0998023844e0112010c00700432044010c1b50e45002638f8009877600260048802802f001400bc667157d005603085b8802714e4099400d800e003600c800d915618fa004c55b0c7900160078005800e00163d780058012001617f8005800a00362b1800d84d200361e1800d8f7a0036561800d8f86003656b800d8ab60036071800d81c20036583800d884a00363be800d83fe0036353800d801a004e1ac80139586004e0038013957e004e00c80139156004e29880138026005646a80159596005620f8015873600562a68015802a136a009c35900272b0c009c42f00271354009cacb002706b4009c4630027231c32f400d800e003655f800d803200360ff800d87860036212800d915618fa004c00700131ebc004c00d00130d64004c35700130d2c004c35100132afc004c04f0013004c004c7ff0011004e006801386b2004e1ab8013957e004e5658013800e004e09580138652000a006c005001b0034009c013002f26e400bcacd002f1ea400bc7b3002f07f44414013801a004e4dc8013959a004e1bf80138f42004e1ef8013802e004e1d28013872a004a00bcac3002f003400bc9b9002f2b3400bc37f002f1e8400bc3df002f001400bcad7002f1f0c00bca5f002f005c010c58500430e64010c3910025005e4f5801784e6005e0c2882880271964001400d800a0036007800d800e00363d7800d801a004e0c480138e3e004e00b80138ffe004e1ec801387be004e00980218052008601380218f7a0086394802183fe008655f80218042008e011802f95ae00be1d2802f8b6a00be001802f883e00be305802f827a00be099802f957a00be15f802f8d4600be017803394ca00ce32080338cf600ce23f8033944e10ba017c3f1005f0fcc017c379005f070c017c0cd005f00cc2784023800e008e394802394be008e1f880239536008e1f980238cfe008e566802391fa008e47980238b5a)))) (q (q (ReplayFast.packedGroup 6 0x463a18011941a004652680118c8200460228138801700b4005ca2100170084005c00700172afc005c02f00170914005c7a900170074005c0190017013c005c8d500170a44005c4cb001707e4005c04500172964005c187001704e4005c74304b50006001800195aa000622f8001807a00060038001805e000655f80018032000600e8001805a0006001800195aa00061c0800188b2000623a8001835e00062ec80018f5200065668001848a0006000800b81ca002e3f9800b905a002e100800b84f2002e040800b9596002e107800b8ba2002e066800b8196002e197800b808e002e03482b48003001c000c02f00031e8c000cdab00031eb4000cd1b00030524000c01f00030084000cce900033134000cabf000300b4000c0eb00030d7c000cc77000321ac000c3050003343c000c343000335f4000c0db00030044000c2ef000333c4000cd0b00031d5c000cd790003193c000c6af00030064000c00300032b54000c38100031c14000c475000310ec000c6e90003018c000c36300030cf4000cd7500031924000c6ad00030be4000c03d00031764000c45900031384000cad700030914000cf6100033dcc000c169000306bc000ce6700032b34000c6dd00031ac4000c00b00033bbc000cde3000300a4000c7bb00031c5c000c72100030104000ce2f0003360c000c6bb000318ec000c36900031d04000c745000307fc000c03900030f04000c8ab00031864000c61500032b2c000c63f00030004029c8c7074500f655f803d800600f656a803d870200f6012803d88be1162017c02d005f2afc017c02f007b00f4029c00300a72b54029c38100a717ec029c45f00a713dc029c5d900a7139c029c4e100a71394029c71500a7158c029cad700a72884029c1fb00a710c4029c27900a7081c029c1c300a71234029c65900a72b2c029c399099900f6017803d800600f656a803d957e00f600e803d88be00f6016803d870200f627b803d8bb200f6270803d95ae00f615d803d8bf600f62b1803d905a00f6100803d84f200f6565803d841e00f605080ca805f000c017cad5005f2afc017c45f005f0e04017c02509ed00b6001802d95aa00b655f802d805e00b622f802d958600b6001802d95aa00b61c0802d88b200b6012802c806f03f401bcabf006f1bbc01bc49b006f1a84565402f800600be56a802f88be00be01b802f805e00f6010803d958600f60fc803d800600f656a803d803a00f61c0803d800e00f655f803d803200f622c803d88ea00f60d7803d804a00f63d4803d887600f621a803d959a00f607e803d809e00f6565803d86ae00f620f803d809200f626d803d826e00f60c4803d848a00f60ac803d890600f601f803d807a014e022805383b6014e3e880538066014e162805389be014e55e8053814a014e527805383aa014e07c80538aee014e4ff805381da1c32027c003009f2b54027cabf009f2354027c00d0ce501260fc86ee805f000c017cad5005f117c01740439586010e0fc81c8805f00dc017cac3005f07e4017c003005f2b54017c381005f001c017cabf005f0064017c459005f11d4017c023005f0f04017c025005f10ec017c435005f2b2c017c4e5005f0104017c1db005f00bc021c0e50c79010600380418082010e001804395aa010e1c0804383f2010e1e080439596010e23a8043886a010e55f804388b2010e012804389ce010e00e80438032010e0c480438fce010e006804386b2010e2fc804389aa010e3bb80438d8a010e151804385c6010e034804380c2010e2cf850c805f2b0c017c65d005f00bc021c1db0065010655f80418006010656a80418702010622c8041804a01062fd80418082010e072882a8083000c020cad5008307e4020c3c100832b2c020c38100830074020cabf00830284020c45900830094020c5fb00830efc020c00d00830d6402b4037800600de56a8037870200de56b8037806e01062708458806f000c01bc45f15a9008e561802388fa008e0fc802395aa008e22c802388ea008e26e80238366008e1b8802389aa008e01280238876008e3bb802386b2008e1a8802387a2008e07e80238146008e0d086fc803b008c00ec007003b1a7400ecabd003b1a3400ec69f003b1c0400ec061003b00dc00ec71b003b001c00ec7ad003b0f0c00ec003003b2b5400ec381003b0074020c30f05a900b638d802d800e00b63d6802d8de600b62fd802d8ab600b201dc4e70be1008e001802395aa008e1c08023804600ee22f84f6807314c401cc751007300fc10540238006008e56a8023800e008e55f8023804600e65618039807200ee3e5803b8076010612280418cfe010656680418702010600c804189ce010627080418082010e021804981ca012610080498c7a012604080499156012610680498c7e0126298804982e201260b9804985b601261ac804983ba012630a80498f5201260348049957a01261ef8049839a012635180498d22012640980498a1a01260f0858c8087008c021cac3008700e4021c007008700ec021c7530ab10106001804195aa010633f8041959a01061c08041800e0106014804181ca010631e804181020106106804182e201060b980418f520106030804193fa01064fc8041957a010613d8041939a19ea01dcabf0077000c01dcad500770e0401dc0250077117c27b40398006) (ReplayFast.packedGroup 6 0x24005c00f001707d4005c0030017001c005cabf00170004005c01900170014005c2df001700fc005c7ab001712e4005400f800e003e55f800f8002003e333800f800a003e467800f801a003e1eb800f8006003e56a800f87ee003e273800f8cba003e270800f8076003e56b800f9442003e218800f850e003e507800f93de2962006c007001b000c006cad5001b2afc006c001001b0014006c4e3001b2b0c006c019001b0b7c006c03f001b0034007c7a9001f10ec007c43f001f03f4007cacd001f21fc007c00f002301ac008c1f108e1003e001800f95aa003e006800f8876003e003800f957e003e000800f800a003e271800f9586003e00c800f8012003e333800f801e0046210801189da004601b801183e22b0a007c007001f2afc007c001001f2b0c007c019001f0b7c007c03f0a010036001800d95aa003622f87aa8013000c004cad500130e04004c7cf00130014004c98300131c7c004c0010013000c004c4ed15a90016001800595aa001600280098012117a002c003000b2b54002c45f0009002e0c28132800b0014005c00d00170004005cabf00171134005c00b001f1ea4007c005001f0804007c001001f2afc007c667001f0614009400d8006003656a800d88be0036006800f801e00463e580118002004600380118006004656a80118e3e004600880158f5200562768015887e0056210801592f60056566801590fe005609780158afa00563958015802a005e1ad80178bf2005e04e84d8802b000400ac007002b2afc00ac667002b006400ac6d30c7d0046001851a801f000c007cad5001f117c007cac3001f0004007c007001f2afc007c019001f199c007c017001f2b2c007c005001f07dc007c21f001f0034007c003001f2b54007c71f001f003c008c4e300231394008c011002b005400ec7fd09d90056561801584620056241801583ee00560008015800e005655f8015803200563338015802e005656580158006005656a801586b600561e8801586aa00560558015833a00560518015845a00560f580158096005621d82c4801f1e8c2dd400d8006003656a800d801a003e22f8008801b2b5c006c003001b138456a400995aa00261c08458800b000c002cad5000b117c002c0050013000c004cad500130e0422c40058006001656a800588be00160078005957e001600280098006002656a800987ee0026273800980020026333800980520026270800989c6002600e800988760026004800d883e003658a800c80132b5c004c00700132afc004c01900130054004c009003f0d6c00fc8c3003f22ec00fc4d9003f11fc00fc8610099002612b8009800e00261ab8009869600261e7800995960026004839c802b03f400a401d80061eaa007cabf001f000c007cad5001f0014007c71f005100165618005957e001600080058cce0016003800580320016001800595aa00162718005801e00163d4800589fe001621f800588760016566800590fe0016002801d83f2007607e801d803a007e00a801f883e0036565800d919a003200ac1f9002b00542fc401d83f2007619d801d8ba200561ad8034800b2afc002c667000b1c7c002c4ed000b1084002c0050bf1003e001800f95aa003e003800f89c6003e55f800f8002003e269800f9586003e333800f8032003e008800f88b6003e00780158312005638f801583f2005607e801587de005620a80158906005609a801590ae0112007c003001f2b54007cac3001f001c007c00f002b1e8c00ac4e3002b138400acad7002b004400ac45b002b139400ac001002b2afc00ac667002b006400ac65d002b076c00ac015003b009c00ec1f9003b03f400ec49d003b066c3bb40158006005656a8015800e005655f80159586005600080158cce00560ed801589c60056270801595ae0056008801588ba005622d801589ca005600c8015802e0056565801583f200560198015883e005642d8015806200560ea80158ace010a008c0030f55003e000800f957e003e003800f89a6003e561800f8cce003e00c800f8006003e56a800f8776003e1df800f8e2a003e0c4800f8ab6003e271800f83f2003e00780118016004628280118876004607e80118022005600a801d831a0076021801d843a00760b9801d827a00760508aca80232afc008c5450023008c56b400f8006003e22f8ad48017000c3d540018006000656a800188be00060038001805e0006001800195aa00061c080018002002e55f800b8032002e016800b88b2002e23a800b8bb2002e273800b804a002e270800b89ca002e122800b8b32002e56b800b9442002e218800b8016003e072800f8fe6003e015800f8ce6003e565800f899a003e1cc800f922e003e026800f85ca161a005cabf001700b4005c00300172b54005c38100171164005c0290017000c005cad5001700b4005c007001700bc005c38100170004005cabf00170064005c45900171764005c03b001727bc005c9f100171384005c4e700172b5c005ca21001710c4005c9cd00170084005c02500170914005c1af00172b34005c475001710ec005c7a900171c14005c00b001f2b2c007c357001f107c007c049001f0044007ca59001f102c007c24d001f0884007c917001f163c007c6d9001f0f8c007cabd001f0384007c0e3001f0c24007c00f003b055416d40119442)) (q (ReplayFast.packedGroup 3 0xf5c004c01900131664004c3f700130b7c004c009002300fc008c6f300230614008c43f00232b34008c87f002312ac008c93d00230044009ca0f002713ec009c71100271a3c009cabd00272b2c009c06100270a2c009c1730027006c009c013002b014414e401382660802008c2870023138456b400b80160046001801195aa00460078011801a00461fb8011800e004655f80118002004600c8011800a004616f80118012004601f8011919e00461c080118f56004623b8011897200460c2801189c2004601d801195ae004651080118402004652c8011826a00464f7801193da00464f4801192ee004620682d48017) (q (ReplayFast.packedGroup 1 0x1656a80058702001622f84588003002c000c11b0003000c000cad50003003c000c00700032afc000c001000b199c002c0050013233c004c00d0013) (ReplayFast.packedGroup 0 0xac10003000c000c0e5000300043354003958a000600080038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002000000000000010000001000000102010002000000001820221001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000000000000010000001000000102010002000000001820221001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002000000000000010000001000000102010002000000001820221001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 36, 41, 45, 53, 59, 60, 97, 112, 121, 128, 156, 184, 241, 256] 0x10002000000000000010000001000000102010002000000001820221001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
