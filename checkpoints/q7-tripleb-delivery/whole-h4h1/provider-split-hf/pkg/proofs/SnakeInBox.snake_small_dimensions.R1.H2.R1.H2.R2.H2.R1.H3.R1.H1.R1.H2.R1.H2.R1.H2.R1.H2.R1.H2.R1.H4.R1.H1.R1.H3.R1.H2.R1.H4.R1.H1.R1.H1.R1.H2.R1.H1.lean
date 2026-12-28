import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b7)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x104a07) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c632c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e634c59873)) (.fork (leaf 0x10f19b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239464869)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16e2d459893)) (.fork (leaf 0xbe1642b847) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12622c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722d44c839)) (.fork (leaf 0xba1542681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e2444788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4f01e)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61ac33863) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1101ef)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3d877) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10f1a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b21842c857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822844f89d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e851) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc33857) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19224444809) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a25449815) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf617c2d84b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4780f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x72064)) (.fork (leaf 0x15629451883) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20238440861)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d83d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d81d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c678c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x202384688a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f4768bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39857) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x18624c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1111c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x109145) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d857) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf617c2e85b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6604c)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1da2b45282d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3603c0600b115c2b054030)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1c22844f899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x110197) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1121ab) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x112a23)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x11018f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446784f)) (.fork (leaf 0x108a0f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2402803004003004)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a631461883)) (.fork (leaf 0xde1a433827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e440879)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bb)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea1642a845) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021f43d86d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c434851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xb215c2a849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x116a2b)) (.fork (leaf 0x19626c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d42a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe1642b817) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x18622c41803) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61b435863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d638c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1541a815)) (.fork (leaf 0x1131a7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642a819) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5b036)) (.fork (leaf 0x1c22844f821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1131ef)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc48831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16625449883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1161a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc598a7)) (.fork (leaf 0x1b21642b849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0x10716d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ee1dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1151dd)) (.fork (leaf 0x19226444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf617c2d81b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x15629c51883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x18e31461883)) (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xea15422815) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744681d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2d452835)) (.fork (leaf 0xc21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f851) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62d4598a3)) (.fork (leaf 0xbe15c23817) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13224444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0x128820))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2d81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be344678cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x6a054)) (.fork (leaf 0x1c22844e821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x12581a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1b23542c855)) (.fork (leaf 0x1da2f45682d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642a849) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e63ac71863)) (.fork (leaf 0x10f18d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235462895)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12223c46889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c31827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x102a03) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b9)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1a214426811) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be35c63857)) (.fork (leaf 0x1021f43d875) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c634c61883)) (.fork (leaf 0xde19c23827) (leaf 0x12689c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15626c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xee17c2c857) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x14622c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xfa1742a81d) (leaf 0x120810))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5702e)) (.fork (leaf 0x1822844f821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1121ef)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2b45288d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13a2544681d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2681d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1111a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f89d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba35469855)) (.fork (leaf 0xee1cc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae15c23817) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa25449815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2581b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x79072)) (.fork (leaf 0x16629451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023045e8a1)) (.fork (leaf 0xee1a433863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x63e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d452895)) (.fork (leaf 0x1b21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d633c6588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10aa13) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc5582b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(finish h)⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x18628c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc53837)) (.fork (leaf 0xf61742d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x1822844e821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1722844c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e434839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10e1b1)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac5786f)) (.fork (leaf 0x114197) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee19c2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2d84f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a472869)) (.fork (leaf 0x11318f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x10a16f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10114b) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c69857)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bd)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215422815) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021f43d85d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1101e9)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c434831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642b855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1962ac45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61b435863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe1742d84b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15e27c4788b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x114a27)) (.fork (leaf 0x1722644a889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2b45282d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1622b448831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744681d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d81d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc59897)) (.fork (leaf 0xf21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e6394718a3)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc59833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b234464889)) (.fork (leaf 0xf61ac3182b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13e25c4781f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf616c2581b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19631461883)) (.fork (leaf 0xde1a433847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x19222424809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2d44a835)) (.fork (leaf 0xc21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f821) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e62d459893)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x15224444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762cc5589b)) (.fork (leaf 0xc217c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf61742d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de344678cb)) (.fork (leaf 0xde19c2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6d05a)) (.fork (leaf 0x14e29451883) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10a163) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438841) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4d88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21642a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x11518d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613425843) (leaf 0x87)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc2a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x14224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x1021c437869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0xce18c23827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e638c59873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee35c69857)) (.fork (leaf 0x10317b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc362d98bd10b510c2e4c1897b12c50c2648b8b70860f1bc4352430588f62dba181cb6912c230cc4af43019fb206c47ed42ff958a24fc3df8aac85fb20fc41e819c85f72cbc5bf42f9822e067217bcaad0f7e2d9a111c22316c50bd65b2887f185221da179c47916dd0bc64d089a316fd05ce0b981a085df2654619899285d3245458a8a6c85c32d9c3df88b885b7142c5f0850c85af20d45b942d5836217ba169c5ad16e50b3e5b181950ac60762166c1950a09087610e8b62858b26944cf81a085832da432989a512c90afe2e985a8857b283450881a08573174c2ea887a856f05340a7819e856b2f5442942b38bae16a2158c9c1138a0672157cffb201507760ee8e68852b0774733429383ba3992147c1dd1cc50a260ee8e60839307246bd4287839235e2142c1c91aed09be0e48d7484db07246b94199833235b2134c1991ad5099e0cc8d6884c706646b3425b833235920e6c1cd1a9d09560e68d4c849307346a5423d839a352211bc1cd1a8d08660058d3e842f07dc674421583ee339a109c1f719c908460fb8ce2841f075466341df83be32da105c1df196907860f08ca883ff078465341d1993207fc0e88c8a841307fc643420796be19da101cb5b0cb107ee5b784b508f1078e3ae875f16fd018e031819a8287050c5b041dd9cba000472f41d984322d8a0e9cb61027e009c0a241cf94b2296c0ce40bf8da602fc5b241cd9a86069c6a241999ac2358c0cbc1970f3e06645b24197832e2d8a0e5cd51177e354a0e4cd6f035635c2096cd2f1a5a2ee4681411b9a2e046c68c400b801634a468b8d190392002c0fa81f71a5204b466c8ce919f6002c0fb81d51a5204b46958d0f1a22340c67b8ce70406335a0e4cced176e33ba096cd191a2e333c5d58cd08017081c09681f719d607d466e81e3199a077c65e81cd0396073c0e981d90392002c80490071899002e0058c5a8393072463441d983b231ca0e9c1d31901073e0e78c908397072c65041cd83ba32ba096c1f703ea07540ef81e119fe34046768cef19d2336466d8ccf19a2332465b8ca9025a07440e68c891916321463c80cb18ed04b664c8c93192a04b40fd420783ee07d40ea8d131a2a340c1008cfb19d2336c101ccc7197e2e8c66042019a0633b45d98cee83ff07fc63a81a318ed07fe0e68c7883f71cac5b041f799be06a467041f583aa078c66541d583ea07dc0ea81d1039a326c64e8c951912322c6428c79019231da0fbc1e1195507d60ef8cb883c7078c0f081dd1959078e0ef8cba83c3328c0018ca483bf32c40d28cb283bb072c0ea8c9e8397073c0e58c8e839f074c0e78c7e83a707640e98c7083b307640ee9007200a312a0eec00b18b107660e48c6683ab072c0e88c8c8397073c0e58c7c839f074c0e78c6e83a7074c0ea9005200631220eac00b18ad074e0e48c6483a3072c0e68c7a8397073c0e58c6c839f073c0e890032002311a0e8c00b18a9073e0e48c62839b072c63581cd039e3ffc7fe8c42839f002c62841cd8392317a0e5c1cb039a40047ff8c44839b002c62941cb98c207265ae8c5c80172d64627400980122ff400541c580122fec00541b180122fe400541af80122fdc00541ad80122fc4005400780122f640054005800a2e3c00341ab800a2e3400341a9800a2e2c0034003800a2e24003400180022e1c00141a780022e1400141a580022e0c00141a380022e0400141a196be2d6c5bd419f96ba2d645bc419d96b62d7c5bb419b96b22d745ba418d80162d5c004417f96a6002a0bccb4f001505de59e800a82eb2ba400541739276001a0b8c939000d05be49b800682db24c4003416b925e001a0b1c90300050586480800282b723fc001415991fa000a0abc8f3001504f63d9800682771ebc00341358f56001a099c77b000504c63b78002825f1bb4003412b8dd6001a094c6e9000d049e3738006824b1b9400341238dc6001a090c6e1000d047e36e8006823b1a8c00141178d42000a084c69f0005041e34d800282031a6400140f78d2a000a07ac691000503ce345800681e31a1c00340ef8d0a001a076c683000d03ae33f800681a719f400340d18c8a000a067c63f0005033631e8002819718ec00140c98c72000a063c0070c6e0012062c0070c6a0012061c0070c660012060c0070c620012054c0070c5e0012053c0030c560002052c0030c520002050c0030c4e000204fc0030c4a000204ec0030c46000204cc0030c42000204bc6130011024e3028008812317ac004408b8bd20022044c4d50011021e1aa8004810b0d4c0024083869a0012040c349000901f61a3800480f70d0c0024079861a000203bc301001101d617f800880e706c40024071835e0012037c1ad000901b60d5800480d706a40024069834e0012033c1a5000901960d1800480c705dc000406182ea000202fc0d300090176068800480ab033c002404f819a0012025c0cb0009011e06480048087031c0024041818a001201fc0c3000900ee060800480730224000403180f20012017c077000900b603a8004805701cc002402980de0012013c06d000900960358004804700c400040218056000200fc029000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0xee652184c916c10e3e4408b69110a221c44181a1071a0e3a0bdc1a70382063c0bd43839e263c541c183b8891f2db458a83c8891b069435486a488ff069435986a4811b069404a808c875717441d5435788fe12fc1ab4481834a035c05a808c8647069c1914361834a0d821aecb6f147e28f41ae84808917290c18b4307834a0c1a17bc5f905ed121e40982331a5e34b43ad815f078110f621d8be10879120e027803b087111f601f805d087111e621f8ba9087111ce0f48bbd03d511a62d68b7281ab06a406a44658b522dca231c5b316e5118643e8b6488bf21dc5b2445d80022412225ca6f16e111262418b6e888f12045b7444588fe2dba221c8b716cd10de4598b66886306a4377442b93da2db2214c9e916d90c3e000830e884f27ac5b64423835a292a210c96916d1107e4b38b68883b069c0bd441b835a136220cc1a5011900ce0d18032843f087c5b141b3835606ca10dc21b16c501fe001807e882f069c3bf429b85362d9214ec29d16c90a6614c8b64853f0a7c5b2441594e22dc2209ca7316e1104653a8b70881f25845b4440d838a2d32205c96516d110265848b72880f2c0c5b9440591722d9a201ca6b16e110065858b7287ff2c1c5b943fd960a2dca0a0c14116c104fe09f8b6087f716ac5b943f98e8a2d821fbc1a50d490fd63a48b6087e31cfc5b043ed8e8e2d821f3c74116c10f9645d8b6687c71d0c5b043d3916a2d9a124c8b116cd0026004861a83c3144c28c8b7c81bb092406e8d371a7234bc696812d02aa345c68e8d0703c2084e6768cef01c7038c5b740dd8426345c1f183d301ba07846848cf104220e4c1cd820b03fe0ea41048c83172a32121f1c2131a2e0f4c6818d0703c2037667680dd19dd039e2ed81950331039607380e503350f865b18189044e088a1efcb6105ca014c09f43dd9b6220446d942e985d22dc20a2c14516c10f6e06d8153021d0f5e5588c3515510ea61d48c968427084c690436986d23f3a1eac3691f990f4e1098d2287370e6c66143938726334a1e8cb6501760b9414b43cf96da245451589e6879b258c5b443cb8ad615645be43c996da12645b4891513dd0f1e70188891c090f167898a131e290f0e0e9819e8783205411d81a1000a067a1dfce4303ea39021dece111c26380c7028df717ae37ba1ddced3134e3b521dcca1716fd0ede05e80b9076b21d45b243b396de11e45d8848287632dcc54c8b04875f04345d7810a875b239c45843ab867e143a186c1950a19016e02d867116c10bb65608388857f0b141c781a0844308845b1421995b20d7c5544215941e282c5bf420f93860afc5b942018bb60a5a0fbc7bb0f8206720facb6703ea0bb44748b6283eb23b45b041d58da21cfa0e6c30d16e5072e0c282d103cd07263e887d3033906662b783788293068c324411b8f9a1f140ce411996d224fc55f896881d32d840a18ba90291002e0e583ab039206640ef8d5f039a0854107800b03aa07d40fb8d3f1a5a35046768201023233b469680e9197d04666638cdb023633bc6768d2f1a5a333c66881190e3a2d8208dcce919ae339c67e8d0f02363492107c20f19ee08640968d0a842b086409682151a1e349c0058d4087570e646c441cb9b3636641d581cb1b150eae0ef8d5b04d20a1c12ac3991b0d077e12a83ab0426349c0ef82151a210eae69e82131a42345c68c8d3b1a5e2eec696421383be3434685820103c3074467941df83a2083c67c41d184260eac1d681df03c20ea40e843ad873633121d5c39319a90ea61d48b61192619c464a43a99926016c64a43a79c9e001c72843a59d16001474643a39d322da44a18e9a87430e845b08f4109923cfa1d0cf3f14863d021cfcb6916e23e845668f9e86d32dc47e583691f910e767f581c51fd9085e7f980091fe908561078cfd042e0e4c0fa8cd8841f08541ce839b041d0e761c98cd6873732fc0518cc0873335f45b387d51afd0e5e73f83411cf90a5e14b8b64872b062c11382208593380c1648e048727333c05e8cd087233b3476f8ee11da63b547638beb1d790e3e4878968871b289c5108b7e8717221444182c487132ac461b8aaa870f24fc55f8aae825f3e0c28b8f8482472d84091812f0e810e164f28b6c86972d8c477879d069501965b280650166067a1c1cf131e2a28745b6438196e62c0c61d8b0885430a845b2437f95563084559437d86d22dc21bdc5af16e501f621a807d08750de619f850486e7293c528819c86e324fc5b44369963217045b943678e9e06821b2c1b906c7060c11381ec86c30904046435f9292252c0ce435d81b62d8202dc67300b62d8a1adc4eb09d2066a1acc5450a8e2df21abca4316c10d564f38b6c86a729b45b84065852e0a7403283518552067a1a7ca19143e06821a6cabf128a2aaa13cc279173e09f21a5c80516c50d262878bc30a110d1e5b388e3106a22da1a2cbc1043d0d0e44a8b7e867325144b043339b6e3732197ce03055a3812196cc050e91051e0a38b60865727bc5b64329896a2dba17dcb2905f50c9e5b1822317860872192c2f112c50c8e3c2877e835f3ecc0d78fb48643048c0b9431f921e27ba05fcb29165e0bc205ec0bd017e2d8218eceef1dfd0c6e7a581ad1e990c6656c8ab486233f54188430b86162da218bc47916dd0c5626d85a8862721fc5b2430186023f7a188c3011fb9)) (q (ReplayFast.packedGroup 6 0x1abc0ce4611856e052a307cd2f1a5a18360af8165033d182e20b819c8c130cf41a44607910e2dfa302cf0b1e39023e047841880af015c2b54603858a068448f899c83ef07dc555460189f63d7c12a85ff9ed63dec7c545fd89720eca143cfa90ae63eaa12ac50307420c04253825506220a1a079c0ed01e60f9a2fdc045060517be44281a08bdb2dbc2228be7060917ae6f08df68bd30f34615840a8bcf1abc1fb413b86a604ec20845e58c9605222f1c13d026a11822f0cb69157e177e48a80f1881e03c421045d596da245459283548b972da432a8acb081d171636683f68b872d942ed819507a117064d989af16fd16fe145828d03b10f3e5b68b25079d16ee06f80e1033516de5688ab715650a7614d8bc1053916ce06f80e10aa116c6127824d0a7916be3c58a83080516b62828435032e02f417a45ab8682281c21a453595a22ae45594169858a224429a416782d2059c5be45a984923074221459f8496091c29e45998c9a05222c8cb65054e0624150458f8f8e1f0c0ce458d837a066a2c5c907123611722c4c7bd0f7206722c3c64f0291161652e84e716e5160e52685d1039916060c0857f832210721b0c0df06c115f60c081b5083915ee3e48ad9155104ae5b282a901660a6a090c12102560fe22bccb710822104c488878b034115de485845c857f0afc5b445758d7e1232270c4e109b62dc458b83fc8ae307d422142a196ca0a7c5d682a0868b2d8c1a2821c85bf0b7c1738b7c8ad700dc07081b7006515a619e830e8acb093c126819a8abb0b4404a810c8ab307d4124455591ba22fc22145538376092216ec2dd0885154627284e3033507960f28bc703cd153e0f7854d844e08ac0cf454b8f7e2b141c44361817202541b042ed8f7e0bb22a4cb73162a29341fe45478df60fda2a2ca2b16d914f61ba8377033514de52a8a57033914d6178888b058914b6490845c8a4b3c7c7838ef11ded09be5b387b5118a101211ec49d0992383c25181dd1c4608f41d184cf1bf609bc75984b709ae38441d38edd0a120c747138eeb1df2098c1428eb51d963b7c7768efb09d63c342798f1d09ea3cac27d82950a063d7c1808f6b04d23dec10b8f8b06220e8425345239eca3dd2149cf5b1e6e0a4a28ccf171e4d144e77a8f088a233bd478245099dae3ba225bcead1d850e9e7568ec884df0e9c13743a3874e0e8a251ce091c3d12867048e24893f0f046f9449d9bba37ca24dcddd1bf10e661cc8dcc846f08dc6d444959b1e36a21cbc2371b450a266c78da284cf08442518ed8842308442508ec484230e5c1088267051239ca1cbc3971d5d084624a8211093e38da24ac493093a3882249c4910936382a248c3c1092a37d21e0c3c10926377a1e0c3990922373a1ccc26d073236e2136c23704da369211bc25b046e36421cfc81304660f021cecb670f8e239c37e88b0838b235c0e28a27159e2c8c5a64369968e19e20e8c1d1096d08260e88d1d04120e7c69a425b83a2096c1ce8d1e835f06bc1b444a5894a0da2255c1af0955140e25284aa8a033e047c844ff9efe3e4227ecf811f1d13ee7bf8f8e89f33d847b844f59ec23dba279cf2f072513be7888f2289db3c3c79144eb9e223c82274cf0f1e4113667778f0089af3b3c77144d59da23b8a269cecf1dc913467688ee4899f0a3c75c41dd9c560772266ce2d03b9132e7008e14899337fc70a44c59c02385a260cdd51bd112fe6eb8dea8017002c6e244bb8016370a25bcd1d04b5074625b81d119e912de6788d08842f3f8c10b42879fc2085a134cfe31fcd09567f08fe681bb03746d6420b81ba36aa005c0dd001636ba0efc20b1b25037625b8255050e09a406e81df1ab912de1058d96895f082c6ca42179fca085a180cfd706010da67e3836889573f141b443d59f860f52253cfc107a906be7ce81ae894b3e6c0d743a99f320ea21d0cf9707510e6e7ca839a87273cf41c942959e760a5218dcf3906360e847a2431b86363d42251cec109430e5c755428f9cf60a3a142ce79050909be73b826e874b39d413743a39ce2099a1cbc28907460e9473783971d010e961d28e8e87470e8c74e41dd9c7e0772131ce3d04c508f671d823c877f38e411e43a79c6a0842144c49f05120e9c71983bf1c890e9e1d38e52893f387424ece07093737c424acddb0927372c248cdb507333684136c2371b19096e6998208846f0e7c1cc826d04b63554698823687330e646c0439f9a360e766788d0483ff32140ff42af990607fa10bc2af042e0e747f84217842e3fe2157c2af073e0e747f7439f842e3fda0d7c1af1f620e7c7d341af835e3eea1d4c3a91f5e0e7c7d243a9835e3ee21cdc39b1f5a0e7c7d1439b835e3eda1c9c39307423d221c9c31b1ea90a5614a83a11e8d0a5618d8f5285270a4c1d08f4285270c6c7a7428f851e0a4c1cb8e8885270e9474b428f87463a92142c285051e0e5c743428f874a3a52142c3a31d4509be1378285072e3a12142c3a51d2509be1d18ea084cf099c13783971d0509be1d28e9084cf0e8c74f41dd83ba099c1df8e4c84cf0e9c72d4263852a098c1df8e4a84c70e9c72c423d852608f41df8e48847b0e9c72b4211851e08441df8e4684230e9c72a420b84160a1406e8d5904cd082e1cc8d84841308241378263047a355a104c3991b0507fe10883930736082c0ff82090751) (ReplayFast.packedGroup 6 0x13d23b5c0d9036e00ca3b4c26d07320ccc1178d9c8ecf00ec020827a8dbf3c6418dc6df1e520c6a14ec29d16c91d96027805f04f51d8e023805504f51d7e419883103391a8e00d80190c1d14067b18f671efa140428183010d120c4425386a307411d764718b608eb32c7c206475587a6309c21b445d86e6243422e475387762da228cced317d63b52149c51905251d465b388d91186110a3a7c93f0cb62aca3a6cb670492304c20247498562179a13ec94316d1012e13b804b04f91d1e5b28ded078e1d166fb8e0c8a17158c2858be10e551a2e681868a8bff133c71384d704c60c7414284e91d6a12bc76584f51dbe13ec77685031df60c0478586891e3a0c4479584a7052a0e8436e85fe872b0e545b141d383a615321a8c2a706a1143628280810a191d0e5b8878906a51d065b985d3048611a239fc15102a6078415b43bd9c260ef46f68df68e7b13742b4473b83a218c40d046b58a3a2df211cce030d6a381211ac23504722df220cc0b708311ce678e8f8b1e563dec14a87378dba3daa39ac8c915921032396c5630a091cae2b1850c8e5304fc5d781408e4f07042bf4725830a100a391cb3116190c261848b688e2b1c545b8471f8d02000c0cf47158896305c2084713800611540cf471183221412385c04d033d1c1e58b8b0c85372d9414f8ba705351c0e5b1821f17320882380c9250a091bfe5628ab48de32afc339402d805a009410f45a996ce07d417286ab0b5119de5b8819d0a6e19da137c26f16cd1bbe17281d884df238413742f9830a07aa0e9c143007e04fa0adc6e903a601f40cf40d181a2056c17c46ed87763aa425b46eb8f922d8a0b7c42101e205bc0d046e996c20534058814484770434023810e846736c46d982330476067a373c0bb08690d9e3a6836680d3079c03481e88dcb05440a98b7c8d1b021c0cf468b825a096c33d8d168b0f1bf43de86690b0d186e5b1818b044e087a279c1ab0341107e29b857687cb1bd41f24287850e186c3468ee11dda3b6c20f41df8d16367c5b18d8b045e077c6d38dba84ab0a1c12a44a5850e1292257c61b09e50a4e346861b05250e6e143839a8637186c18d44938d1612ba1d1c61d07450e9630e83a483ff1a2c0ff84931c490a1630e8284899f1874267420b8d16082a371c68b03bd08de0ff868b046d037634580dc84231a2c30e81ff0421127e34581ff093d124634581ff0921099e0ff868b0c3a099c774439783fe1a2c1cb46e183fe1a2c2498e1e87331a2c0ff839884db1a2c0ff826c84b71a2c0ff825a825b1a2c0ff812c847b1a3430e82870c3608f21e0c68b03fe0f046fc44c18016130225fc00b097d140e1438502835f0a1c0d744ab850e12aa1d4c28707510e8614383a089f31a3427c44f58d1a13d214ac61b05290e4e30d8f3107251b7e3468f5c8dbb1a347af46db8dee1be40ce46d9945e103236bc14f007a04520c9c19308391b560cd86d3867a10d2363cb67073a239c3e4819d0df6092235fc1e7005a07b21d6c3ad16cd1af60ca829e8d6f0cbc70846b59142227c0d0411382262e440884427885230ac21346b3938e27240ce46b196c2036c0a244579c060b1c702444f889e115c5be46ab906a2d92353cd2f0eaa34b2352cb650bb6065414c434796ce20d45b3834711c6307445846a39f1a3dcc7bb46a19f061a047c2469f81460d5234ec10f173e044a34dc09b055209fa34cc19504411a5e5b383d3080a1bf417e46959d8e3a9c75846938602129c18886888d232dbc1dc83570892037c29e468f927a25040ce44bb957e2aca005c68b0976002c1178d9c8017082c005468d9eae16147ac468b9aa206146a942879f560a1c32f461d8c3a2da230dc61b16d11a267f482168d0f00fc01d81108d0b0f746c5468396da1ae450f83848d032a0c54081a08ae715cc2b18aac8cff02f436884388b5f16bc5b8467d8ae6158c559467b9a5e0554696467996e21e2c33bc90b06a519d619f84b1087d00ce01b80328193032c06483f081d70fe407583f08ce72dc45b481a10af224440b884208ce32cc42ee843e8cdf2d843a686c507f100d601a8049006519ae2b185428ccf1b2c183466396d22dc43158abf0bc20fa230bc4b115b2185a32fcad916c5196e5668b708cb32b64336899282db0f340b6840e8caf0cec187408f815a023a325cb6f06da192625883b28c8f1414286833700e2067a300c197043d107e7758efd1e1618021f4cb69058a06844888420855f107c210428387d2067a055c0ab011d08261be808d012a0a0c13d4125832e143208fc125023e0f9a0e8ce0311263812096c1d1025a08220ffc2af008a07fa322c2c50bd1190e7588ec68c833e0c5418f8480570444015810c845f36c41178db288b73c4c22d8f148c7f176c19f843517de110231ecf671eed18ee5b080bb027d18e644b81a08c6f36c440a8db287ff17742e883fe8c6b37646f0463394b2189a318ce03112e38121a7cf13069e3c52317cac5155518b6195812906a918ae5b88a4d122a2afc09d4629867a1412313c90908b918962b98b628c470dbc1b5819a8c43265c61889988c3f19944cb461d9cd60c24736461b9e66151479a461996e2293455f878b05d11806277852509e63cac27a82950c01181e4408606883f300420f4617877212d44cb866d16c10c7e50c831e8c2b2da448a81188c27))) (q (q (ReplayFast.packedGroup 6 0x2c941e783c90d5e1ff409448898f2e2202443c19d11071b343b5488191ce0eb461283d290ff245455f8b2506a521f63c58a7690f712dc28448799422109a3bdcb7316361dea2c8cb61147a1b441fc40658b2201922e0ced30b823b5237fc93f0dfd21d6419887490ef047421b479d8f8a1e743f0452d86be14b243ac6cf07ed21c6418883306be1d7c1b9886e8a5b2434527852c90df2434296486d87521a4a42ac6bb10a921ae5148915081d115622d819f1e26115478a4869957e24fc55a4863848e218a389ca29058a18521a7cf131e2a116c389834e8ccf1ab43334867922a0d523d5c16b0ed119be0c087aa86cf0314061836707ea301433748659c060b0c70248638302107215fc5e90ca20afa404c3b900851da64cc8c0513391a2e3348598894f129c188426784ce2dba344c8090d1512fe25f86888bff3b9c25f85fe885310a440487688a0312fc28042879dce12fc1434255897e0952284cee70a1107fe404842903fd136677384d8863b3b9c18e4237901208da24fc8090852127a248c809085212421cbc809072d1b8640484290dc10e664048429073109b6404826c825b2024096423d897e3b9c11e433388520cca1e0c42910120f02260c4290981002e214800b1baa37aa180c4bf06010c4625f831090c33b9c775485f8852374a42ec4291ba1216e7738eec85970b2c11481ec86331f2455f8a4d127e0c6242bc35f08b9215651485d4865b0cb41fc446396e6118c5e983fa8e371bd41b3871a88930c145da84488bdf220c2f7431781c6110a133c4b5062d08462148ee71012084428487cf04cd1a4e25f84ab0d2521461978dec909f1f640d48680909b12fc7b185131e3e1dcc39b87930a01112e0c2844b187e1c92425ce0f1bb21272012c02507b1211e38b840e908b196c0f44843957e2da2420c7d90a0d20fe2ed87b890771e1c36e4661885220241cb822f0665179633085e4894312841d24837808a042a417cb73162e1dea416cabf149a2aaa018c08700e6067a013c02700620c9a150cb65032a0a82415ca4d0975208e038806d03dd061e0c3817d0839206e2e885db0d562dca3e7cebd0a3112fe7e885dd1fa50ef62148dd3097d0b1e6fe83bc85870b1c161819e8d6f1f3c0dd8b628853371c08e8dc8848b2d946f78dfb0d6d04765b38837048a2d9207bc11d01ee10a240cc54516d1205e39b8f7a8b1b06fc2c6481589460e8a409cde10e891a6e168869a90232dbc2238be90889203e5b784b9101b036c223480b90122d8468c867b04d90f462eb83d084b7202412d868a901333b40718cee8f8f378c6fb87c6900f1dc4765480581b61112400c5f916dd1ff64a2894703391fee0cd80b908691fde5b88abf08211a9e41288270339096e12d812d0d4e34623fac0a308511fc62a8833f0e21105e3e884168fdf06141a944f388aa286427946e78bb61b9a30ec3a51c1a388a037c06f033d0e9630e83a4874718741d142638c3a098a266c61d0999077630e81dc8423187410842678c3a099a11ec61d047913ce279819e8cb7196c5b447e9867e0eac03385048bff18746f384c51bf6077431a85fe808710fc02184348fcb17442ee84088fc329443b747df849602dc04646899dee3c3427784f509f6140c18086890622129c1d08f8b1ef61cdc3b98f1d0a4a0b261e28f0280eb380c164807516f918d670883bd078e18d23eeca5105d904a609489dd13b205ba3ecc51f0a42067a3ebcb6511c21d7c0ce879d06251f566d888171b651f3676989b51da91f1e1978e0c8e3f148438f47c38cb62da23e0c8c1119e2dfa38fc51f0e3d1ef6033850e8f77084c14447b9832a1cb2155c2ab054a2df23dbc6250f3d1b0e361848c8f6b15bc3cf47b3817612d421a461d9c620b6471740dd8c3a03743d88da681bb03746df47b19b6236cc6cf8bcd1b391ebe37c85988c1714dc305475b8eb61d840d047ad8dea2d823d5c23f09be064a3d4c7c90e991e9e02282d103dd1e965268b708f471b440754485890a125c2448b7c861f0cc418747a1903a20a44158b6516e6174c2fc83148f3f174c166441396e2112c61684128f2f1bec37e819c8ecf08b41148b7c87ef1ab41fb47658ec61d943b380d48f2b362c24a8dbb1b7a08bc6ce82888f270c6c3c8cf191e360f1478185108f1f1acc22e44e79c060b0c70244af962a12ba265c8e3049106662e884e7033107de56081f6898b132c2628e031c0a37ec6f78bd71bd91b765b88b1706a513e61be8b150e8112be5b983fd18521002109cd17042604b21e1cb61096a01f41e143bf895e13e21c9c39309f10e961df83a48417082c6df461d81ba370227cc6dd09f10a3e36e8f6c850b0a1430e828f1d751e261428eb68ee30a1475a42959e5a0a52312cadd0c490046008877088bb029422e474981421d2220fc0a5083d160e2c285828e47270c39143e596ce239c1f24633928a18ca2d5c5dd0b5515562aa8b668ed7209c35785468b0306d42c0430d8ba60c3235ac0530ed504be7c18f85025e1ad2393c4df0e4d109e2138b6c8bd317a45b44495892612523c1cb61015e05123bfc915157e103a3bec4dd09be066a3bdc82907f91de658a8b728eef245459289f08eeb24545b447739e560a523b8c5510cad1dbe3c38416860f1ab418347239636208c39145cb922a172a3b6cb61028a2e640a344f5895e) (ReplayFast.packedGroup 6 0x112c5b847df81ae1f7a2c3c9410b0d18ce4e38632874b0e94425488b91162db2018c05f00611f1e3e3884a92873bc4426493d807a24ee0a7822b009a01fa49cc1c90ffa2ab2492c7c9124909de125809504ed24de04a8480926b2c943fe860f8f0e248a2ffcd2f1a5a17fc3074933830a248a498c8e301d524be36785e68eb328b43ac46e1836e06d60da819a87471b841d148ef9e3a3c1c477492d9c32227a495c81d117924a614b8041053d249e1fb8b6e924b238440e82488caf383425043a58cae1f1a0ffc1ff0749248e5b88abf122a0d4a490c33309350c4639b8f671ef63ddc7c58f8707420c42108c91711e907b6681821083d707b45c881ea83bf077c42e491f8682010a3cac79510b924662028c15086d218676e8860922f2afc3e887d30ffa245a488c6f511c60b7a482c1f50809240e37a888087bf17445b087b3067a12d405d83d1049a093c07283df0da9215e3e988570391199e75882128caf199c706436b8bb60cfc258865706d61fea23cc33708f1237625a813908691b0652684ba890f0ccc2438db287ab34bc69686c10c1d0c460d7839b06020f541348311042d130e26188dc92031ae450f842691d3188c324480d8392201640e84ca8ebb231c36d843689971e5c26547298d961daa369c7d103921ff43134667878e37ba243cd8b090d0ef61de83a28bff00143ad457583de06141a9456d88562d82279c4b51019128e172813e885702ec172872887ef12d440243f5851e3dea103c05b040d0f6e1af88f4877b234425143af9b162d8c6cf822f11d100ae5b4802b01122dc2109cec711d900ae0158b690c4a096449f402b96d200ac5b38b7316ca3efc1978d8b0dc603741de8def0992217c3e48b631b3e077c2b7822f1206217475e82131bce09141dd8289099a3c9419987c71c52098c14284d71de2386418e8e23074a1e247658edf10b63bec48288611db63b1c7588ea685ab16142b6425991ea2dc2015cb69005602245b8423d846a036c3ae423581c609220a8c84b065e3832044c625149a12ec49f402b96d224443d58b6900561adc3128b7111ea24fa03ac54d0ece12a4021402b96e6025c5b48b67122217447df8f031b161b8c06e885f077a18947c98b711ec62afc48a891316de17c470c891916c6367c0ef855b0ade2f0c117885d1d7a218c6f3893f07762acc47a8f73149e1f4c3af88f9034a199c14483331bc63c94044802b096a0b541688b731c3217c42e88fbf1b161b8c06e83bd0d6a00dc2358ef1075e0f6c753869d00ea1b940a885b9025e11a43a0825904be37b40f78dd91bee08f4113823485ab066c369833d0c1215a405880bb08f2022c2358ded0dca3a9c34e8045007a17a42128ef1134a0fdc2ff402b85a22dcc0d28f251ee624fc55f85d116c2238c37d86cb0aea11fc01582d1077624fc5b98e190be22afc7df8f031b161b8c06e885f077a3e4c01b8ea71de2043408a8a2b08d617842b580350d420fa402d81ab07ea11540b385ff0b721d046f6402b83360cf4304856908d611c4086802b0d1a011416a43f789e63c5216ac1ab0c8902260d287d30ebe156c2f8809714521bdc48086ad07ee0b545b080bd0da61db421e8053011204fc1718b7d08b210aa48cc7c911ea24fa48bc3731565244e31280e316de11dc2b4891316c62f0c43185ba92271f2447083d711ea09240b089470ebd2446312858516e22afc559893e921f12d446e42879d7a0eec14347ab96e617440e6417182e21eaa243c3330852121c6d84909807a07ba483c11b07ad24167c98f7309dd236e2c2856d89762dc2278ce2704c510967c187d91f090b7e40e88c708850b5625a8b610dea12a43e9856d0ab617440e488db16ca090c155829d054202f421282df07ee16e416a82fd09e211a2481cb650486170a480c8db03921d7c47fc8e30e9923f6470875f0e9923ee25a844691f307241b98ab08da71744369819a91ef36ec42e48f5955a30fc55446378c6e1cea257cb73149a12ba479c5b90b6913be7b18f031e1613bc27a8b711dee149478387731ec612fc39b8f831f0a1904280852111e30d3c36f48ef8ee63c6439b831b0a01195e19f86570ff50e7e1cf8db2802300440cd48ed9db62182360c1ab0eb51236360848c91d71b8c06e885f1bce0914163875f1bc6199c474c2890665237e13e86488d13091c125819a8ccf04b434486671a31023e06f808e8c9319245b74451808a103a11acf131e2a115422c84510469237605b8434857f28a415f48db9066199a14ccbcf0531235e072841891ab0ccc6f148d186661272465c84b1c1a0ccc22b823291773c4c78a845b09e50d9e362836691730e6c45bc3d5062122d67598ec689e7287c27948b39d623c647638f0711633b6c4308ef690cf2c5443348af922a1fda455c865000a1cea143cec7050d212e6f1884a914b04741218b650f532d9c47087a891470e946f18e23109737b43a38df71095228658a8b0c913f388c1d2489d8032007427382331c1a0ccc6f18df68d1b10fc021868c91373c2c277852509ea1dcc27d87371ef63e2c1d08692912f02ec1ef408b8b92022c21f42bf858a0afa44ac38716e111ee23d8b6e9123245458a862c911f3e0c4278f8491173be478387911de121f6058876c8dff1e5c0ce8669029119763df86fe8793245455f887c86d30da432e4129957e)) (q (ReplayFast.packedGroup 6 0x1b8c06e800b05a22dc410888f5122a2afc43a8f7316de3c940d289c51066045c0dd87c90b0a2f0c1b18d9f10c638642e88da711ee379c6fd84c50c6a13c414284d708e209746ec8de11bee09847018e0d04e2227c1d78789093a20547658edf09b20d2c16883631e063d8c5b88eb307223b1c32088ed069e1404778447183ce1afc01b819b067a15a430484710d1909c6096825b1a32340c4718a2908861c5c207426184a20984169425d84e209741694799825a096c68c88551a051e063128b6716e6214c298800f1392271c0e488f516e1003e429800f10b50fa63b883e88c171e643c0860a8f1702a43c585b890eb2afc49f8ab290e31bd416f40c996c2238c06448538c4a214c4388b7110ea2da455f8583156521d649f8b68909b27244e381c910991fd64e489c703921fd2438c563069521be24484a91021214e4298b7316e202245b4485b96ca12bc5b848538ac60d2a405cd031015213657e8aa88feb2bf41eb47939dbe1362376cef10a211b0649f86c087233acc1c88ec709b21bb40d547758746127c3ba46ed91da1bb4430478f87763aa23bac3c710290a1e5b48ea707763ac476f84d9050d1cc63ba840e8d5b3af41dd887a86971ab41a58b6316ce18945b785f90f92096449f8b68873f18c422b839e8b1f1b6c16f434b86962da43568b6716c617440e6862517e61f24299c58511290d5635c838486972da41aa86ad16c62d945b388e10c4a2c044e489c715fa163c48382490696038c5b0853303f50d2e5b1866d0696132a356cb6916e62d8c5b3831916e1071e0e381148a033d8c42f8f0b09da13d4280466f96d224fc15f40059bb237b45b2885d0bd60012297c4b501b620421aacb6706aa2dcc5b18b6906322dc2243c6c5062509a65b08d17090d085e1348216828f02c40a3425589f63bdc12a8f0d0e710a4e22d829286ab2dc41aa856306aa14bc33746a98d960fc2333cb250ccd19be0078b6316d22d9c18c87aa8ccf1ae443c44278246047c213416f8c5a05bc195463794221aa421345e786ea235c29e45c78f123b2a239c03d08e512061278480837b303c18941b1837a19ba06bcb6101ae06c22dcc81d0bde214a284c747113d13e6697875b1a5903265b086d1147a032437f448d8d721b2421843fb97ea0fea23fca4f10dd0f9646383e488df04b414443e99d96054676f885e800b05444658e0d0666001431b43bf8cce3bda1aac62516d224fc16a8089001e1eaa198c5d108c908e647688610f9a12dc11c8814801f14c4007430f9d4e055a14dc5130f2506c605b81468357253444d41679bb2378424d8150801f003c5b841619e1a3c720abc3a711da0eea019c4cb0e620d2a007cb6916ce00ac312809716de022455f81610be213e43e989170f9202945b18bc30ab624fc46d80330d4e1abc1e7888316c2036c16885b9008a17a414d899f134a220c5b086af164a2454367838b0bce229c429878b057a003c3fa878e806700ac5b38b690c4a3a9c27c89170f922d8c2b78f251d7a0eec6c587d302c2340c12d8495045e23dc6cf80a511d61b8c06e800b1bce131470c84f1050a135c3b88ecb1dbe13641d78de301120f147c98dd906aa00ac1e28b6716d23a9c27c87c916c615bc75e83bb1b161f4c312891716de0584681825b092a08bc47b8d9f014a23ac37180dd0016379c2628e1909e20a1426b87711d963b7c26c83af1bc6376424d8151113e3ac476388ed129a13ac49f88db17861adc43182d10ab606940448fbf0be2245455f8f93012e21c436783bf147a1bec4718547091a11fc2218033034a17c448a80db066211ac2a286b501e211440cd83e9022a0c3c2e3403381d60fc41fc860300b6055c0d5816708d611bc2a28033122211440cd8115061e1ab20b3c913021a0444228804502ce289c4ec85e9036225d41788b3514110efe1dd822f1c32340c7538d8b16c2346433d8f25074612dc2848ef91e1a3c743b983bf1de221321aac49b16ca37bc0a8832f093a227c77888151d623d8c42f84b71d8e13ac284886106a90a6e5b285d304861d04132829a8f1f055408846ad82be067a2e3c1ab056d0e8e6ec8491102a21441d14331834a028c354810d022200dc02286e5033617a42e382c503561cfc15b8331069113e631288f5127d0d5627a878e82c328a448a862502c2245c3f886ad16ca24fc46d835482c328a448a8abf07ae2ab42c28161128e23e43f886ad16ca0d5627c83548b73036c168869d021a1b9412f85c70b7211a2296c7d10a5a072242cc85910a51fc637b88748f1f3efc77c8f0d12850e7e1cf8db08de73e0c38f8f848a033bdc477428f851e1402007c1a1057a10c2006c00f001a1fc21b3c36716c11a2e04f80a70f1d13364a086f30d150a16266828483bb077414244cf899a133a180c1dd099d09a6180826889b3216c26c494d90b63bf242fc85b1df5082e105885e81bb037442f42639c52098a42ecdbd10b90f7e1ef8b648997132c5b34805900a2d9a15fc2bf16d123f647e8b66911322245b348e991d22dba4a2c11d086d23ee47d8b6e9207240c5b3490192022db21fbc3f716dd219e4338b6c85bf0b7c5b3488191022d9a448c89116d921be4e0886e87a30f445b24911807a059408a445d813e11723a4c0990e91107e04f841e90ab24445b3479d903e1e72425c85516d911262248b6e8897) (q (ReplayFast.packedGroup 6 0xf4c6128248920f2f1c10d4743957e2da20aac3f102aa1d2a0b9c74302e61042482c55111f30cd43da462f8f7e18ba231c37d162e118a467c4b516dd1aae0fa82e516ce1aac3a6437f957e0dfa457c8f707ba1e523dec7bd0a09197615b873f0cb9210e2fc8b6e8f4b0b3c11080290c8d059e0b3889e862313ec18847079e360c6a381c8290e0d11ce239819e8d7f2d8c2a6819f03161c0a322c19505ca0a8a14ec7c30e3500c6018829c828f2d840a681468c6b14340cf43a5844e08ac2a683370749013e5b388bf11b2110a01dc04f007610ea305c05d007e10ea2b4c49316c6367c6d385688a7f37841228dfd0c690bce07182f287831aec51489f0864728ac5b4407f96e2293403f89c7139207241c48abf16d10b2e1af86fe8463027430541f3896207ae19f804283cf22bc5b840ad84fa20b45b4407f938e27240e48b6f106a14a42f985f70a7e14e403f84a9096a2d8426580ad16de20d44e389c9039201fc25a8b610996296c61d87e502c60b6404e84a90a7214fc2fb85f30a52065c0c58417030a0be40f383370a1e2dc40f083230595079e5b883230c16210c35f819f16d206a449f8644815b142c056878516d102b652d8c3b16d202b40988922815b2dc420b818505962da43a788ae80ff30ec29c89c3106a2da43d2807f002e0cdc1e083490fca29345b8407f8a7230ec5b789c71392072441a823d16d21e9429f85f70be614a44e181f3032e064411889a11346269c03f84cb02c6296c20b82d9119e1f940c28b29165e1f0435f81e703d6067c01b8229045a010c227833d015a10ea118cb6f138e27240e48835047a204424c861516e107ce29c8b6f138e27240e48835047a20445b487a506e21264118850a815b02b40cd407f96c221f415b819f009a03a40f9803d00fd0be60c282d9008a1f8c0f3423196d22dbc4e389c9039220d411e886f187614fc2fb85f30a522dc43318a4d0c2a2afc48a81a9119e248c2088303033e1d3c022800704620be43e680be8f4b30ec0c5850b16e2148452688ae87831a343d287e482832d84058843d00ba05021d2c68d0691059e12d84931b4e23dc6f183c1074a059a477c4df09ba16ea475c33d09ba20fa46dc5db06c206c436a48d78f860ba45b446e7867a1b9a349c3a10d25233e2fc8380919707243aa489b96c6088444ac50d0a9922365608aaa910f0d840d8853c8e3708ac01e85748ca33c4c78a8a1909f1184e515816e89231e1c309446d96c212d429e846d016e1db2224cb6f092211241ba80e481830304328871a90fb2d840a6887c89472d8405a84a290f32d8468c867b072d218e44681688d5b3a9c35648518b0a248a16ac4db05a91cb626d872c8aa720742a94305860a2dba250c22b00a20d12248cb6f096a20420ffcd0316c2346433d83a282cf096c2498da711ee0a2419981671bb212440ff88510941216e3fe845d033921665b48acb0e61197619a850e89ef2dcc58a84f68a6f073c32e420196ca065410044f78a6e0ff21f9cb6f0bf213da141c3f30505050e16c81428d0f1a1c3b6414396c201644828142864b2da449f832490a7238c495484781720e4234dc3510d351fa617580088fc3153411245e3827a06f42f147cd919e1032182c5bb060916e635c85b88bbf177c5b445cb96d228a42e58b688b8b277c2e2449d86a212740cf43e787da30541f340d58136035232aca290caa0c0a3c2cb7115961e1452b82e88f8f0b945b24781832a1caa3b7c6db086d1d965b88ac1149a0d4a206ca2708191d3e28e851716f91d162dd8446881b2c4c206413f920a04fa0e0c2b1110d01c60e181c080cf019c0388702855f0abc5b446bd918a101234dc189054517f65b282e50721160612385808ad308bc47b45318ba21fa220dc8d90809054e0a9841a8a03026c08a44f796de0db42fe44d3949e04863af84ca81d703ac0908680893b026c3b242d38486175c169447180b601641f8439196ca174c0ca829686c72d942e986bc869737843a2889e83ab238c0ea400d8ba20032188cf031116149418d8295062107060e0819a853f1a6c0cf427180b212e44d383d884c320a4462816284bb2c943c3876f0d76231c0cb82b5053d06ae5b080db16c20b9405d815b896a056a0b1c437182a1012099cebd09ae134c7698ed50f9a3b2c4d587710e76045e7068262801f003c49f8b68812f2c943c388590fc1003e1a5856f001d024e24e825b075d01d65148846801f2da41dd862516ce1e0400788530a6221347df8f931d7a0d2c1178ded16ca362c37180dd00160d8c32d874f155a16140b181330f921f4c0e4875f1b3e0ac479281171b4e3c0c47b8e191bce37ec262863509e20a1426b8b71122a3dcc2e88271075e1f1c44f87891d963b7c26c8f6300ea060c12e82611bb2380c24e88151d660e44763864111da0d3c2808ef080eb0d2c429800f0f020d8c31285310e9e196c55681bb02662d9c3e982b102c62dbc0e4809701262dc42e88f631d7a0eec1178d8b0dc61f246cf8da711ee2d946f680dd1bce37ec31a800b098a3864278828509ae24543af811704e20ebc3e3889f0f123b2c76f84d91ee63c0c792884d1f7e3e4c7538eb11d8e23b40d58f8309ee0b447c2851f0a3a01d40f787a7007a17a44d2888e86c70eec3128b670f02003c4298531109a3efc7c98ebd069608bc6f68b651b16) (ReplayFast.packedGroup 6 0x1841218b65023a1ea2030c3af025a23fc68c40058272386444f854f1a06096c3ca864707e6362c681867b085234645b3825b075e1f2c1218b6511c22da45b780db0496018431184b9101e0ecc24b859b0bea0014312856f00660f5c5278b70800b340c12d83af00c200140db820503360cec28240059a06096c1d78d8b092a1e541688ded1b3a0a24199889d000a36c432e825f038d04e609c83431bb2386444f812d1a32096c6818b670dea090c6f68b65023a220c38c8717056e077c6f08df71c1a0744318817e879b1b4451e874a82ff2da449f817f157e2dc21a1c6110272096c681812d1a3204741a18b670dea220a1a1c13904b6340c4638b66818f231c35d8b25018d041608280e884b304742214159823a09240198aa90e66056432c4033823a00cc124418d8be217d45be4169934626840c6834302d104e65b787950c8e0ebc5b387c9079a09f409c859f04b10f3609c879516ce191c1d78b69127e1f245b784b5076617e447a8b7082db0dd41bb8688827304e41218b6482732d9c09c8ad903be191c1d7812d1a32096c68186f511c61a2408e8e1905be220c44f8dd911a6230c38c870f0e2e090c6f08ded1bee38343a68e051c06226431881d10dea238c0008a8915360724365816c82ff2da41e682c482db2da40b683cd034226e44de80ed16fe05fc3a542b784b6229468141398272014c5b18ad8827304e456c4251856e145419b83488273153c0ef8b670c8e0ebc0968d1904b6340c4b085d101b200dc31285bf1bda233c37a88e3023a0b740ef8b6312c604e470c885500fa227c6ec82511025258e5b18327074a0534058814a92c32dc43688b630d6a09f45b38a3d12ca25ec5b48abf119624545b6454f8a9e25845b181df0c8e2d9c1d789628ddf2d8c0ca86ee92cb1bd408e88e30e961c3c2214963825a345c12d86b504fa346468186f500a616844b1812d04b6345c6818105124d258e06c8b6f096a2db45b4811d16e22afc48a80750886220c0fa8b650176052a4b0c4db16e216145b48abf12c22acc56c4961927e2da2308c24316c9153e1258550887f37641218de11c322d946f68df7113e22ac70643e196de14f41d942519c06115c128854e83f32d8c02983e105ca02ec30841d383f2074a03dc07b010610fa496cda711ed1aa65b087970d520672451ce1909e11d1e3a3892c8c8f090c70c88a2844300a43238220915f066455543db96ce22bc3ce8ad90f921bec1ed493396c214543b6452f8a5e2dba0d8c1b10335220e5b388e3088500362b7800c90d737ec708481b9d7a0eec109443b8082017c21d475991b222f233fc0870cfd0fb65b88b1503cd0f8e5b083e307da02f44a146d990361f9218ac31516e50ace1598b72880f0bc458886d880df2d940ca802906c60e44020806e852f2d940ca8391052e1774203471588961c54208865b03c915f64698758831f063c2be427b84f609fc1be89328e7f21ac5b446e580b6189440181d88a37220c5b944cd8fa61332147c77306360e4c14745158e7e145428d86e48de31bc45b84847908e2d921e8cb65031e0f424afcec7047323b411c8ed48f331e641d747a596c606542b188eb016601c43d246d58bb61b524aec7d90fed256e1dc881092ab036c5b74697833e0cdc5b8850f162a29343ec81e6823f048c08f838483ab2d8451e81d4859b2b645b1833d05990c562e8831488bf0c4c34b845e92a72da458b878d149a248a32ac65516d112362f782bd091a06824a8c6b90861253e5b387bf11c61af24a0c24304f11af640e86bc91072934441476f8ede2d9a037c06f0316067a27bcb73138e13da441cb17110524de02680e8925f0ddc35a461f934a187a492c6b70c4a308425043e196c606dc172805307c1118e2fc84628c4f1a3c313429985320a5a11cc8ed047226ac76948a19662228223fc94908fd0fee5b983fb06f522864e18a4d11410ed60cb8195076915c641488c70ae1218e5b984db0bf21eaa112c2e500b208922fbc5f710c51a665b185630d31232e5b489410841218e2598008903f2dcc359877a8cd706e433540c3818a030c33d84f916c1154e197863116c9082e1058db101ba1b8c6c58bcb1b65080e022820284bb209412e412982522db2185c30b16d1025e40f80968733238c2a942cb83920b2a0b3c39902cd1e2e4658b66818302a4060458f8b1e2d9a03ac07516d1031e063878a87932c941e447af81321eba0c6c18d10c512862508b62815b0db405645e3826a178a130c26116cd0b4e1698b7283ab07545b0486f90de2dba299c4db0a650f961f28b669223271449746378c6e2db2198c33116e5199e3338b6c915f24945b3419389ca09340c9488396e6102461e83fc88c324445b341bd96ca06f423047cd959e1f321f3c3e716c11d563aa8b6680af0dbc02b416382c62d9a120c241126d1fc64e287f08ad32714441435789320d5a119c8af0ad1005e00b801304650326064819c928707d44718296912f225c5b042cd8c4a176c1664079808a0432031ca4d06fd008e03c802300c521b6526882e861f0c3c5b44697823a177457d846480df0884014806e8b333e1c7de886c854f07d4172869716c106ce153822703650c2e37c85990c9a0c2a4a0cbff08151ebe4a381c90f5d21c64388b6692572d9c46386a702c5244e1a085068053088401481d89223))))) (q (q (q (ReplayFast.packedGroup 6 0x136c33540ff96ca37b41e3886a81a3002c6f384c4811b2d8468c867b046d01be471887080d3082c6ec800b1bca131200fcb71003e2d8c57e89c9138e2b6408d886916d1007e00f8b6718762bf436c401f81fe091c4e1801f16c201bc046884301a22bf4224806916d224fc5b088430c220adc5b8406983722dbc5b084b501b61ba41d983e1008a11b405b81030786089c03481ef030a235a07fc08d10862dbc00f8b61096a2bf461d89c9138e03fc0d386b316d21a3c1d98b61108618440dc852b0262032c15b8b7082632da45b083d10f1604c417c892282632d8430882b716e103fe5b7801f16c20234421844902622d8423680ff0bcd04c60468b6f003e2d8425a8843076502365b38afd138e27240e4838916e22afc5b4406f96ce27244e3806f03922da449f882d16e101be57e8c3b011a210c58081f500de09245b7801f16c212d4179827d01c61014222852b0a820be415b8b70811b248c5b4406f96ce27244e381c8803f2c044e489c716ce072400f879700de07d4124406f803e1acc0d189c906be2d9c4e381c916020e742658b6316ca01bc046856511d60b34426408d803e1acc0d18b67138e27240e48b0109960e745b1806f16ca0d7c2e8884707221e944268625059a06d409c406f8b4e211c2a8401f96ce271c4e481c915fa007c26d8b7107122afc5b4401f811a2d9c4e389c903922bf4580801f0cb60e245e48b6916e20c6403781f5049101be12488e316ca090c1eb401f811a2d9c4e389c903922c0400f83ad16c5007e00f808d034e2d9c4e389c9039217445808b6f16d201bc335853d026216c40ca80b912860922098cb6511c60922037c93f138e27245b381c9105a2dc200fc08d034e2d9c4e389c90392270c2e88b010b4a210c12483e503ea238c5b18b65072202cc00f808d16de0f945b18b671602271c4e481c90492238c5b281950b4a07d41c882a10be217d42e884a9085a14142ad82aa803f0e940988b6316ca065442385d10c4a0b34286821b003e01ba098c7f516d1007e00f819a811b2d9c4e389c903922bf4046884307122dc455f8b68811b2c045b389c71392072457c8afd18760dc40468b71105a2da208fc2d902c502361b88c1501c62dbc5b4811f16d2069c49181310119047e245826708f62dc424c8869122a198c30a897b023d034632386b301a208645b340d183ee191c35981a316c2270c5b784b501a202ec46d42198b0e2da2068c9c9138e07dc5b78b670b12191c57e89c304322d8c0ca80d107bd191e3c28b6883ef07dc3c28b6883ef2d94068cb6f138e2c044e48b670b12132c5b084b50d66191c4e389c916ce162457e884301a21fb455587fd16d1034642189c7160227245b3858915fa10dc06881f716e1191e1d983f704fa2da424c864f10b22dc22e4c5c911e518c63568b6884733af476382391d4d044640c811089472d8425c84a28c2f2dc4051886689472d8402c84a28b9f2dc455f86dc876f210c325408d8a7a167c1db808c80130bac2e785f5001109e60398278888b126422246118646249a289c5130f2117b658a8b708b372d843cb89308b031edc32f44d596c615bc0ca84d505ca0164483413d922a2da209ac135027a0c4a1bcc5d106f1157e40e88bf0eb110c635c8885142210c22abc22f16c5153e09d816e836323ac0d844b791da21843e784b6802f005c3ea88aa89ab2d8c02c856f0ddd0cee19d87b489a31264348443f868220fa1f9c1b9003a006400a85630d7d0f965b387c5107a0eb21ebcb6316ca158c09c42ad91260ab45b243d58c4a158c47a43af96ca189456c8b6305ca17f40ca813706ff241c0ec434380663a9c3b8433984fa0dfc5b4433383062502144c7190e2e2da449f8288856f1dfc5b4428996d22dc455f873116d909a6526838884a72d8c6ce83dd1259081629f84f083a32afc4858338838f2dbc24c85ec837f0b943a341b78aae157c5be416d8d1a143a0acc83b16e104e65b1830d0f3e0204037406189ca1602019c4d109aa1f3c76540059b1600145b08d17025a1e5432383af00c2184401940619bb2090c6f08e1916ca37b46fb889f1c1a074427385ff085222946814033800a345c09687950c8e0ebc0198b6107b62dc2019c0051a2e04b43ca8647075e2d9c6c58061006617e45b740338c22001468b812d0f2a191c1d78d8b16ce2d842a7811d16de05b40198b6116ce239c43840339a0610a45b48d2f1a5a030c5b783b30772192456c866d11ce24fc17786170682267c162838b07aa1e6c019871d107e0c4a019c3410cda239c019815480c3367414482691a061f245b0811d07c900ce2b185d10cfe143a002c00504862d92002c139000a06fc0ac40058cf6001409c8d8b0d6e0184681825b0f2a191c5b383af08522b644708d1902b206dc019417f84b60a220acc0611a06096c3ca8b670c8e0ebc470815902721adc08e867b1b1610a468c868900022464124839d0df61cbc12188490fad056609c86b7023a19ec6c58d0304b61e5432384291a320ebc5b780db1c32227c0028ad91bb2090c1688de11bda37dc7068e0304a61b5c21f8b69127e187c399824880c322940ef8647075e04b40308d18806700cc4a4815880c32d9c12d8d030dea04e435b811d04862d944718248800b00141218b65023a01843d481de80c304e435b800504862d945b3811d0c8e) (ReplayFast.packedGroup 6 0x4ec0b881a10352103c198421387763c947c9821308920dec778440f832e225437c4213877623b41098ec704223af40d283fb801a23a21bdcfbf1ee613ba1b4c01f0d821ca44c5885a85bb0b7408542038f7e1fcc0678b6f16c2249c24c837116da0adc30a8b6912ae25641014331910a121a076c0ed16d10c864b8897b11e90c5632f8b6082eb05fc46a40ed82ea2dba066c0cf019a22f2069c0ed01a509ae3408578840f293439141c188fe07020bac5d106f624fc55f805b040e20a45268b6d122a007c1f6862b0702248c0ac817702ea081c5268b6d122a17441bd8abf02b2248c00f893f062a081c5268b6d122a17441bd8abf02b218ac00f893f0cfa136c2a7861116c2238c39486690cca216c0ce8341123610fc28285ef04d6068218ac82d1566033c4c5868b10b612443948b610c22219a0bacb6505e60c544168ab3019e05d40bc898b0d16216c24887970ed615541c6866506421dda18ac195149a24fc55f867d00b6136c0dc850b063219941a2822b109d09ae0cb86c508bd081e5b68abf0662161449f8315156616cc1fd8abf12f618542f48545008a09aa101c5df081e081c1b48202892b04ec0e386750bbe1a0c24a46c396de016c36180e30dea1baa361c6c30c9e0b7a36ec05b0c4a200c1bf46c396ca2dbc36186f501c6016c37546c396ca193c46386c30e3220944138b690ffa2db4397858509b62dc4592887510a2079c4bd86dc8e5f20a4159471d92521f8238cc8c70c9e110a179c2f316c11be602d81970ff2087a378c9210d791bae5b084b50c751ba625b8ef68dcb369c2ad46dd94c6299446546d98376118231dcb6105ca18ea0eccdef03b22d9236bc22f11a91b0e08e8442842725ec4c8821289ef13dc1e3811689ef235427b464f81f220745b288a9104e20943ff81f500b606545b8835f07aa0dfa072cb6101ca128c0cd45cd8df21bdc1b944bd927e20b21b1cabf06e62aaa082cb650eba294408242139daa084a15ac2b504860d8a249c5cd097a1fa2229c5c709250a86758864e838319a40e041d991aa1b0a0a0c8d5124103e646380f9028206ec0b1414196d203e44718b6516e21ffc0fa805b032a0b3c0ec86e5011221d45b985850e82090c150413f88fe070207ccb7100b603e41e18b7316da231c35d89c71392072409f8b65012e1dba07ccb6d0dae033c07c8b6f0bea17c402d81f516e21ffc0dd8b61096a174419386dd0db2050422946dd810e2d8236cc7d10fe20ac429646d781f22dbc2fc8b71118e10dc37c86f706e60e2455f8b688d9306542b7837e84273af4109413f96c202ec09f843681f31ffc0fa805b16d203e44718b65032a176c1bf86250ac62dc404488750b0a073207cc1f500b603e2150c2650541193e218864e81f32d8407c89268d2713ec349425d95a22aec55641058486097207cc0f902091a5647189288653038401a413f96c2038c194813e8d1317442a8850e8cb71614293865b0711158631285610d110e061c0801f16190cbe5b28def065e0ef2249c69509250d2e197834a8d271ce434946c39bee1af6197861c8d7337642c44501829a1402356c3c51e063c1a20ec19b0aa21074106c20d05b51a4608a8111008a1cc2347c7d115551a262b786eb155119fe07f8dd90a7d10ae758842a874f3acc1d3466195f6058a069c0d30815144e2898b6c8cbf238c3d141eb8ba207aa32ec7930c8e11b232cc5950765094e0fe82531b15055e1d38157092612fa263cd9d098d193e0a884930c8f1f3c763402f911a2dc2012c02f0049189e1b0819a8bfb2d840a789368bcf26144be8420810f2d9405d85c3179e1a92042c087010907f60fe88f710ba1ec40bf45e396ce1f24440426b84d609cc08644bf9de22db47b984be86ff0dfc5b1437b86fa2c5c1bd458992421874214857b865e14aa2adc22f11ed155e11788d082970b9405d80db029511e63a28b6e88a7153423c844d8a9a113422987668a8f2d942b285fc8987174419f84c2868713c41a1415387e60912042c1e1010a054a295cded11a113de5b28def065e13666fb8116825b04b447b885d0f6211ba263c1391b4e21741298d8b08dd0f7612d88d51b160f742ab449b827207e468c806f1a05081626082048433002c1f984c501fe086224ac6f116d108de09c823689273b8442f448b9dc22532236cee109b1112676f894c80671e2401944318f123b32216c771006510ae3b88ecc84c7383c13144299c1e227a105c20b1bc9037606e8de487e703746f3400b81ba002a1f2c4290935096e2148de283fb096c24a41f984b6124a096c12d0929036606c81f8817302e43d241d383fa074a1f0c6bd16cd0f7e0538626846320e41184009898e002219cc36d06710f5e590873487a3029427b43c390da2dca1cec9c50d850cb61968b60870f1b2421841d183a22da2155c3f316c508fe36588330a8d063e11f818e8467027c3d741dd8bc62d92098c8211221034670c825b092603745b08d19011a19ec11980d10556077440e84f102620e1c214826f1b150e463e489028557034415543879b3e2d8c5b08d190cf619820dacd9f0416077c0688e1903ba13c40da879902610bce25a842a840b131410242ab83ba06d4278421b927e15ea10cc4f103b9081610281dc83ef2b641c341b59bce091209cc12d092504c66f38de3058d046e52682ec8207)) (q (ReplayFast.packedGroup 6 0xe042aa816a81eb12f45b4403196e200c425e8b68806304bc5b68b7107862c6c526808b0bb606543e880f5039206b41af858b068210e45b4862b011224040d085050a0e000c2d3803082d72da431583ed122e2afc0b5816e81eb2db40918b7110522c6c52683810df61dac07a855516d20fb449f85350d8217540b5c17715aa0e32097c08b16da048c5b88a4d0bb606540d7816b07b606340d681bf068202cc1488b6907da022409741bf96da20a458d8b71149a0e04597808b10e62ca409181af11c62dbc2ed804f0fa207240d6835f0b160d042d585b70f660ee41f383f1114e2da43158427157e068420681e2831b12f45b4412f80522102091cb7116da048c4e389c9039212f45b4412396da2dc41e1808b16c202ec1728829163629341c085db032a2dbc17984b501b606ac37380530b561ac411385650c8a01cc035841d034a10640d6810181fa03ec0f281ef0cb60832045cb6d16e22d94080812316e22d945b7810100ae29344148b170fca022c00483db02d604ba091cb61035e022c526801f16d212f4360898d0da5022e526877b138e27240e484bd16d1002619f890f01b60164258856f001a00242a886890c461ef4045868d07b217f41f583ef05c6063424240e994b629644064027809a009c0744101820229345b8410196da2d944148b1b07022cbc5948101118e2dc45b48a29127e2afc30a82b7080e1c143a8410196da040409187bf04c106be4e487288247048c5b8816b837612f45b441239c3204045b78b1b16ca20a45b88f63149a0f6c3f28d9f025e2da449f862b011212f455f891507da1f443e986b3103e1ca430986d303920d040b5800109f2048c241847d022616ec2d98710824704047928f031d7a340c0fc8d8b03fa0fcc07f84f1045e05fc46a85090b8e086401983bb0f26345c5b28ded0eea3acc763849f0472122c78584ed09ea1b0452684bd0fa61f4435987290da626244b9893f0a6a20a458d8381165e2ca44718f73009e3e4c30a86311442289c1c683110c0e1bcc36281230eae25420a3c8450ae904be4148b1b16e229341c087e516de2d9425a8b69127e18ac25e8abf122a1f443e981470d66207c3948613124e1b4c2d183410b560e9409741ad8fa2215a0a3cb1b10521f443e986b30e520ffc0e481cf123e0f7a097c8dd025d04de23e8483022504be09b832682032db45b88b6116de036c25a887d1d7a2d941e38ded1a0607e400584c9011a34642ad83f301fe3a9c2678b690776135c49f867b1f263c0c08d8a4d00c6022425e8d8b1b3e1f443e9822f04b6207c359849f1bee00241318657100e3ac43c98ec711da122c78584ed1ec618640948f25124e17c470c8f030a4a19ec6818f730eea18c4445829507260c447c184250a2a00f434e40f9917e106a027c829009e040407c88c70dea110a080c04f02021efc130410196e229340808389157e2da2080cb6d05a2013c5b881dd0fa61f440808b650cca0654526881f0b4606ec58b8b6903ce2afc04489150e36213c16d410196e21f4c3e88a4d0d66013c3948b6916e224fc25d898b0da5013e0278b71149a0e2455f8b68809f013c3e987d10d662db2027c04f16e2046a027c829009e03e43a6805b1052013c07c8b6f16c220a44638317096a18ec3e88b6516e20b7c2c787050e120742027cb71009e06ec25e8b68809f2d84080804f096a2dba080cb6101b62dba027cb6d16e2293412b822316e2293441785a310522c5c1ff805b028e0e9468c81391b1604b41f98b610cf6340c12d82c700161314405822f0ada37b46fb84f7050a16942e18f630f92367c19381bf1c3200cc3ba8eb3086219745b785f1061e0dc45268b6100b620a458b83ff028e0e943e4832705c60bac0fa856d0b861c0c7c985b7009e29342db805b0f920c9c0fa8703165e20a45b4824d0d822afc0448915039225ec06986f902020952027cf250b862ca45978f7310523c0c027844311920bec2e08383035a1124274812f1e1613d427d8f1d0ee61cdc7bd8f8b074206bc10b88b707363e1c7bb8f6706363c647838ef71de1095e1c4874284ab0e3c189424f834a066c0c0857e8447088c5b8884b16d1093625d85771315092e70282ad1c05088e5b881dc83630d840d8421382a21e3c15041dd83ba033c5b983c316da2934334813d0d661e1c2e78b6883bb2dbc0678b6103ba2db2101cb731052146a0eecb73078629344e389c903920fdc24c8b690c2a25ec43441c1964a190435082bd06a904360ee83c881db0c7415084eb09ea0952067cb6d01da090c0768b6f019e07042e88b6504062da402d825f0496095c0e685330b6615444bd80370ad6185408684670889080e5b48915157e19a400f8a4d0e5221a44c5815910b507065b780cf01da2d8406d892704ce12645b686150b3e0c82067c203019e1f440e08b6c819f03b4067824316c9033e5b68f030406199407687bf000a340c0fc87f303be0fcc1178d8b1b3e05fc46a82c7001613144518285006606ec7928f73023a016c5b48ea71d6210c432e8213127e2afc59288e30ba219943e887f3019e047402d801f149a0da4394867d10b607242df8341123619e439681a1032e0cc2109cfbf04260a34127824d051623a411182cf04563e4c4478f63050d084e48a893f157e2c9447185d10cca06ec109864b09b6158c5528a9f03ce) (q (ReplayFast.packedGroup 6 0x10240b1811f156a05e445f8ad102a6076c33181370e29054e443866a826f05dc1c6410387862dc2048c005037203a434c822d045206542b185db044202e45b785f70f0203042f9844f020610f4254876701222db403f86a4820700140dc80e90d32158c2ed819504422dc405c81a90786016e0608b6d003e00145b78b7101d2030458b80590bb61e043dc8341037204cc02d884316da04f449f8abf11d620a408181d70b5e064c162816f0b760d5c4cd4103820629342d882970e5201f40ac885a82672dbc00280e916c202ec25a892f11b504a617c82ca80b323ac2ed833f01ce137c02c41019d4e2da475e83bb07d103a65b780e916d903e60cf833702d903a60608b6916ca03e40d7807d01d22dc448a8abf02022da45b88abf122a030458d882901f22d940d780e90fca01f442a88e3000a158c00f84db0c321fdc0ac812910b606741a080010a0a143c0cb8191066216ec09b871e8203056440f40f981822c6c5b48101000a158c5b2882916c212d406d887d16e2293418c83810fca0aac5948b2f01f22da426d86110d2e04cc30a40f98a920fdc4e489c70a8a07241eb861501f20bc2099c9a71279040600280c11086158c5b28b6d16e201fc1e140fb90f2155a07aceb11035036606382be81832dcc060800509b617440e640c1800a2dcc2fc8b6e80b7016c33682ce810f269c4d2893d109d00e66f683bc80631f1c043400983360d6c0be817a800b00e4002803116e600242b7833f16ca1e7c2c28b7105d9002601c800500622dcc5b8894f16d22dbc2e8833f0ade2d84004836f16da03d4035c2710646185201cc03116e600e42eb800516de039c006833f09c6016625880570ff500e65b68031000a2dc45928b7316de0cfc2e884b1086a2da455f891500722da45b8806b16ca01f4080805903760e6437d836306e624d202ccd8b0dc600c40028e1900d62d940378d0303fa08641f980ff09e23a9c2168ef1063a2dcc5b785d10cea17d40f985f1089a2da47928f6316e20cfc2b78f7311c620741e38ded045e3efc7c98f031b3e03ec0bf88d50a123ac415080c10862055c78584f5102a036424f8d1700b2237410e403987f6237c06f803908ca161424a41018f921e7444480fd949e0d3207dcb650de6109419880510c01030678184ed1e163bc4150409d8892191c245407d813a027c3e9880480d700140188b7316de17445b08057001100165b48005006201f4099893f0f7e2314035858702c6209c1b18b7080d72dcc2a58585158a24fc3df8573061a2d8405d81ad01c601ac5b7407d96da00c40028b7116d21e3459288510f5501ae5b085f50be212d4499400596da2dc400286bb118e2dbc6c586e31c3204cc75e803116e601ac1c8806f1b3e077c0da815309e22da475383bb127e2afc5148915018210b44038793084211444d38f251d7a3a9c6c58b6907763efc7c98ef10dc6054c27888071ee63d8c1178f0302a23c2c07d84ed1d8e13d4758807d03b224ec3dd407d9ec601f45b840fb9ee613bc3a988ec80e71f2456c88f4800b362c1178b711a0600c45b9813316de01ac03986e3001607f41f984c51c3213c41428f731ec63af47df8f931e062db477880051a2e2da475383bb085a201c18e81511e1613b479284ef09ea23b406c8ec704da3ac40b381d907b6367a06ccf631a5e34b43518165031901f6447816a800b3bc45b68d8b045e2dc4681803116e604cc5b7806b00e61b8c00581fd07e6131470c84f1050a3dcc2eb8ebd1f7e3e4c05d84b500fa2da475383bb085a201c792831d02a213bc4768ec71d6200142e183db06c2018406c40738dc607f41f98245058e0f6c6cf817480d706542eb8b6105e606ac17280bb096a014c11386e70d621594322807300d6107424080fb01fa04040dd81ee835b21dc3aa85c281b302ec25a80d90da904ce5b8813316ca253c0998b6d16d200c449f85cb1a062d9440e8f251d7a38646f683c70936002c2648ea706020eec26b8ef1063a1efc7df8f931e0602342ad83f301fe13c440381511e1613b41f080f904de09740e288e51b3e0e0c43c8f1d0dae0a3c28488b282672da41dd8ea7026600c45b2881d1f262db47788f251d7a38646f68b65078e362c371800b09920c0426b831d045e3dcc7df87a910aa367c0ef8d1908de0fcc46a80ff0a1213c4758812f1d8e23b4277413396e22da45b28133157e0e245288a4f035a2da46c58d03045e24fc09988f515b2367c55f838914a2293c0188fbf1f2619ec7818b6907763af46f68b65078e1b8c00584c903fa0fcc07f8ea7099e135c0bf88d51bee045c40387931de2054478584ed103a386426585091a323ac424f877512be18c4292888b1e4a0a3a0d6c80516c104ce7788d8b0dc6340c0fe83f301fe37b411787c91b3e05fc46a8df716ca0f1c00584c9022e0a147538133063a2da41dd8ebd100e05445b680311ee63efc7c98f2509de23b47638eb11c3214220c6c761084a05ae45d8692825f3af42e3821282470b943d6857081eb13cc5b7408b96de036c47d404f91c61aa2018c03102362dc2018cb6d16e200c44e389c9039212f45b4403182462dc40458031017a02ec05980f516da1dac5b88a4d1636022c2ed8195009e06b41a0812f182a2da41f68089122e141c4c484270e3d04be5b88a4d16da1dac3e8835f0b6e072448688291636) (ReplayFast.packedGroup 6 0x2db440e88e30ad201f41b9810d013a1b440058abf00a6015c06281c900b6000448e80610b7611e40cd83b90aba025402281130bd21d6c079848c81472da449f8b6d16de2d8404e849900162da448a8abf00a615bc210833f04e10276029880f00172db4002809d0fa21f4c09f8b65013a1f240028b6d0fa21f4c15881bb16de014c5f3827d103a2da455f856f04062d8406d800b08d6028c01e8045172217a405786bf066a14b44be838b034a04c436782d50c4622b415c87108147036c006855d0c45002e68181f900162d941e38ded09923a9c004809d0f7e1f240ef83f301fe133c1178d8b1b3e05fc46a8123085a37dc68c8b610cf6127c32b8eb116de09f45b68005040e3efc5b48915078a3e4c70c8775061e034424c85e10382028a068c92716c102765b2809d00122da40028b6d0ad209f403e8362818b01f41b1409d80a609f40048b6d16d22afc04e80450bd223d44be40af96c20534343409d96de014c13e800916da2da448a8abf11ea027424c85e6813b002413e8b69157e2aac2c28b6516de2d8406d805317ce001440e856f040602742f885f5015e14541d540af8286043a051cef11e4a3dcc7b180ec813b249c5b04091800a2db42b48b6f00ae080c0738565032a174c59280df01c616cc2dd89050dc2178c07487b5034e064c0c38341030a067c04884610fa607241b982b1121a11745478352812307d434a408d839224343e983730da62574489405981b60242029c00516da0024101847f0146014c2b481c900b22da455f893f155615cc1b185850f3e068c37e846103ea10cc19e856504010166002800908fe15a40e4807d06e60e2455f8b6880a700141018b6f0146014c046800516da2da45b0847f00b21f443e981c905621abc1e7892680b300145b4800904062dbc051893f157e2d841ea8aab092616141868927092e0162046c5f50be22d8406d85d3096a170c02c88970b4218242b2405396d20eec75e8d03000a00241018b6f0146034426b8ea71c3207e4117808d11ee0fcc49f80731b3e21e446a82c709e2201c3c98abf16c20b9406d867b1a3206542e98b6d08fe2c947c982071e4a03142f885f505a2090c12080d90f7e1f443e981c91b160ac40b38eb11036027405785850aa204a402940af9ec63efc3a08265097e18dc15180af0de5036606d83d51556161418687410a2a09cc34840c5800a2db45b48b6108fe03143e887d303920ac435783cf124d03160028b690012080c5b780a3127e2afc5b083d5124e2aac24984970b0a016418640a396da0014004847f164a2dbc5b2881d018a15a447186d1147a072411a811f16d22afc48a893f04222aac1b18ad515a2294437e866901b20b2c2af81551192011408a8215021e028c24c8384818b00140048b6d078a2da41dd8ebd1a0607e40058ded16ca0f1c264822f011a23dc1f9886b1d4e133c26b893f00e6367c43c88d50246201c3c98b611c321424758881b013a13ac792867b1a32081c7df8f93026e2da4792893f122a2afc1038fbf164a3e4c462878d058203143508f63097d04de6c587750c623be47868f1d051e144c7784133863a13aa048c4e5012103d61d7870d07c5014e1c4867d03760dfc44d80530aa1039e271833a81b31e5c42940b996d23a9c07a400996de002400285f90405021e30f86028013002400284db04050026002820302662dbc2318b690f4200245b080e70372021c2b1879f06820c342e98abf032a001409b8a3d127e2b4454f8a9915aa2b6406c80b9117e23244d289a116fe09ac53f81a90822104c44d890b0f0e1e5c2ac40b580ae02d209bca3d05dd036654f81628013001410184db16de002425a83b2810f1b0c0ee400996de0db41ba81330b6209f45b48b6d027a24bc0dc8b2501b600142b181950ba62afc107879f061a14341a0800901b2199c0ee813705ca021c38f899b029a0ee451e8782826f16bc392816f058a064c268899a82672dbc5b68b65000a2074450886281b3036439f870d070d031606285b8825300dc28040b58aa20cec0cd400996ca0b942e981950372158c2a38565015e02d438e80090e15048e5b28ded078e1362066c8c70466193c06641038dee1d22074c56f00a2128436481f50db1033e2b4847f039224ac060c94b11e9025e46386bb0fe211fc0e484370e9a025c36d40b98c42266c1a08580812315bc5b084b911f20cec0ca84a309aa074c370822480b71f4415886d2800b00145b6405996c20b9405d80db00b10016060800512a62dc202cc4b50a2a0512002cb6916e20304002831880770b9c2fb400596d22db40608005105200ec270813316e206e409e89c9138e16144148abf0a4e21fc0e481590252058a01dc05b00762db40608829026603a400285db0f720d045b8813d149a2afc1e18633139207242ac81590f2d00ee07480c100b6048c0fa85db000a1ee41a0878116de01645b88843157e24fc067809100762db2048cb6d000a158c07481b9032a176c286854d068a0304099893f16e22afc3dc83410f0223ac09e801f083e2c5c4148a4d12ba012438d8565023e093c0e4403b83522c5c414813d003e16bc30982c5133617a41dc895b008a182c01d80e305b9016e5b68005037203a40ca856316de176c05c8699044206a402d8091020603044e389c916e204f449f8133162e20a45268abf0392)))) (q (q (ReplayFast.packedGroup 6 0xfcc0158a290a8a2dbc42184db10de204423d84b30bd2167c1ba80450b921a742ae82e90b1a1e9c0e5807706b100ae039882d16c6367c0dd822f000a05fc38d8dd9028205ac0b38159021e04bc0b78ef116da0b447818f731d4e17a432180ab008a1e9c45887730476089c7838393084a115436f8f6301c900965b88b6715ee2b2c176884316da24540128b6716da1f345978b29185226844d180bf0f8223643df8404804b17a4157861116c20ba43f187db0cc10046036827880072d9c00183b715ee2da42a5400395ee000c13e80110ac22d9a008cb6d0bba2bdc5768b31067e2dbc2588671185205e41688025000609f41b7807d16de000c1b7827d16622bb457b85dd185205e4168802516d20cfc25886710022168c42885510b2e071c0c2802a80232dbc0018b3115da2bdc2ee817905a22da425880f900222dc203ecb6905a2060c3de85a30aa2165c0e3802b80fa09da008c0ad06722afc48a86b70e362d8a001cb3115da2bdc5b785dd185205e41db82d1004a2da419f84b10ce22be432484470cb22db42f885a50b460c8c2448b67002204a45b682d1067e0c24041832b0c5a1a7c22c800303061ef414082bb0795000e0cf80030c560682008c21b16c6003402b8aed16620cfc5b784b115ee19c42ee8c2902f20edc168802516d22be45b68447064604a43248b670b46169400880bd00560dac04a8b610a62238c07c85ad000617bc09f827a804b12c419f80df01c216cc5b3823d0d6e1f245b1800d0ade0d241d28623002214c4184868d004a051a0bccb310bba07cc5b74005800a2d9a0b2c8b51d4e05920b0c13302c213d43b984fb102e02740bd817882b72d8406d815a82f3024410b40ab8c8602aa0bbc1631d4d04a618f8b6c80fb2db45b88abf122a1a0c03e4105820a340a055cf031de202ac09440bd8986004205dc46f02d500760b086ad0179005e30e801702d5005600e801504860b942eb80bb0d3505d6321816b82821af42958428819f1dcc1c980ce82c70e9c374415382d60b240ba40e5902e18f47c384ff01d20392081c1530f1e058a072c17902ee085a062cb631b3e0312067c3f509fe027410b809101ca03a2062c22f074501666ec8058812f3c1c08180bd002a00643b98425102e031404b817b019d040e78380bd0ee6205c27f809d042e02440bd80e90c8223c431e40d183f20344081417d898e04e437240e99f1a03a204bcf8b012d05ee7c580e882f33e4c45c409d9f260272052cf93014905de7c984a4815f1e4c057417588da02ba0b7c31d015d05b63c984ea82d711b4275416791aa0b1a0b2c4b70915058e25b8ef882a723b477c405982c60162098c16302a500be26d802e814304c45b0406f814201ba0b1c00907b9033614280cc82b313c410280cc82472d9c09185cd05d9055e3af888282271f24039894902262d9a004c0090205019e5b1818b00ce0b6a013cb61004e2d8a0a9c22f0d71050e0c48142829702ec2ed864481e30cfc2b7850680fb03c403e414994a21a3a0a2c7d3128e2aaa0a1c1830365013e0278b60827f0ab431c405196c608ac028821e8257004c5b2801b02562f0403241378dea220a01dc567007504c637a88e306cd04a678387531161048e46687bf0ea9047e5b6824b09ce0d3a08bc93f00e5044e039894b11f9043e08b857b04c502e605c8ef6821b1c4c5b4410596d224545658654818f3e2c0634059820a0434378868500b1043635e81059bda37dc5b2861d073e1622081c1f904a503fe31184b1088d031e062859881471c1c7b38f771f1a028c10b809f07523e1c0638293084903d67788100810f28f404340f396c212d443e40ed904618d2074cf93074103967b1863c805f161401740d983ea1012068c22f1259033e0488216801308bc00440cd9d7a135c3c7842c818f148c7c440c58e6e13f205ecf0d1e3d02be78584ec81573c2c78f40a789821312052cfbd0a05028e7de84aa813f3ef4253409d9f7e140a04bcfbf095502467df84a68077176401d408d814a0f7a037c0a70461016602c83e480b7027c1e8405983fa096a002c00516e1014e25a814a80170afc6814009846e23da002c00516da016c2b48009013a2da2004c00b00b61bd400480050406014c0378b6d0ad206542e988c708fe28f406781c900b2251433480f50291016e002820300a606542e98b6d00162d84172847f00b602344a586a7020a072408180bd053102360048b6d0016014c00282030ba606545b082e516d2001402d847f011a209c08180bd053102360e4821106c61b74119405b903a025a02cc6bb118e2c9400282030d4e0674221878703ea0ad2029c00b16da00140048b65103a1fc45b48abf122a033449f805306e61a3a029cb6914522c942f080c705620af41e0400b800a2db4592800904062dbc02980570ade2da455f800b032a039c2b280590ad202740488211115e1f443e982b10ba61f4c0e48925152e016c04687010156154204ec9470ffa0dcc3c3887e80fb04ec339405981ce015c5b0805901c9002e5b68b69122a002455f80530ade0014592820316ca2074051856911c6002c03e8373021a02743fe8787082e21440cb8378813b1a3c1588612801700145b280a316d22db42b4881d00a615bc592820300fa0dcc00587fd0f0e105c428819706f1002e5b780050012080c5b28b690146) (ReplayFast.packedGroup 6 0x2d8c5b4811716e1046e08d8b67000a2d8c3e48ad916d214cc065411b96ce00145b18b69017a2dc208acb651bde0d2a01ccdd910ca0d4401c4113902e3e0c04f41118f920eb207ac7c901e9043e0bf87f11a050296168822b1211020e0098082813b044c5b340038006027405240ff81fe2da2003c8e3000d01be023806e821704dc5b3405982620162082c53f040a0d0a07fc7f114520c2c0ce40599b3a2d8c1cb8058813f13ec04e817b0007000c10b40699b3e2d8c00280688123367c5b180051bb2082a001c09f0006024200fc01f16e501de03b8b72800300045b940f980060582013c02716e5033e00180ce813b000c04e40978006025a07ac26916e503ce25e8b7281db046c5b940eb80060aca072c00310c503861538b7280c7018c5b940df91ae2dca06cc76516e5035e00182d2811302245b940cb80061eaa063c89116e502fe00181cc817b0c645b940b78d662dca05ac63316e502161748b7280ff123c5b94065800611a201eca4d16e5004649f807316e1001e0fa88e700ca2d8a001c003149a2dc2001cb6716e200f405a85970b4e000c5b48b6704362d8c00282d1010a004403f80070a3e0fb45b6408596d22d9c001821b16c6065405a893f05aa18942cb859d0b4e001416881430a0e01fc19b8006807b2d940008835003e2db2003cb6916de2d9c001821b16c6065405a8b71157e051449f862f000e052416a862509c616cc2cb85a7000a018416880850a9a00f4014834503de01240c2819b034a082433b407f802601fa05acb6916ce000c10d8b63016a02dc5b68b6916ce000c10d8b63000a02d4121893f0c5e0b445b883ed157e001c58a89150a3e148438d87ef053d02de186808916e102d65b38b65000220d45b8801f16d902b608a8bb10215028e0ca85d301da0c3204ac18f0169000e5b6800316ca2d9c41a800116e2007e58a8a4d0701003e5b48acb0ca60c0a001cb6900062d8c5b3831916e1000e04a8b6f001e2da449f8b6f0486210c5b685ed16e2007c5b48abf110e160c4918003030a1c9c182409589b6210c5b685ed16e20c242b18b69157e24fc051830d16de2dc45b4884309b62db404a833d157e17b400f8a830c26221c0c7830481472dc42c18410812b174c26d87b8811b0bf45b9408586a20b44199849c8057038401540838a9a0b440dc829d05a206e41b2847280ff006c24e407d88de05d203dc0d1020a077a03ccb6907763af47538f03100e02bc07a40778f0a161c359406f80aa1d8c13f837d089501b607f8b6e80cf2dcc20083fd023a1774000812a80b72b641b88aae809f28a4088404b81ee0e7201ac1e1095a0212019c53f02b1000e24c800316d900b638386ec801f0dd439e400396e22da448a854e80032dc40078b6716de000c0008b31185217743a1802d00661f4c3e8802716d900ce5b181b90ac62d9c11e824903ea238c1ca815b16c203cc2fe8ba9016e24bc3be80f8805b2d9c526800118520e243e987d116da009e3598548801f2db40008b67001e2dc438487050dee2cbc5948c2900b607243a688d90e8615f4192400f96e22d9c2ee8c2916620004001802701c62da449f800f16c21bec68b8a4d16c62afc33e8e19000a37646cf820b03be14fc278822f1b16340c0bf816b1d4e10ac1dd820500660b447818b6d1de22c5402d891505421e5c0e480af029201bc0dc871b005a06a404d82c50c2a17a42a28078805b3bc4150800118522db42a48b311e4a08bc6c580051e063dcc2128f6300fe13d432584fb1d7a190c05588b10ee63c1c40b80a3018e144431e887b0dbe19441d1400f949a2d8c55f8b6f05a22db458a805b0a9224544e481c9105a06e4155852f125e1c6c24c800f08a20cdc280819e804f2dbc5b3802702362dc2013c02716ce30a45b0800116e22db45b485870f0a1acc2a4402b86ee070c01a402780062d8c2b1802700022d9c5b68b7100fe12ba013c02701b607ea013cb6d16ce00045978b29185209f45b487cd004e238c2c382e1068e230437d87210e6602fc29b8ad10f820e3421182af13a2276c1d8402781b6000c5b180f316ce2db45b487cd04fa12d42b18c290bba1efc29d8541158a019c34b8027029e013435580d90b52035c16c88c10a7a02fc0d381910bd200b4065869d022a1acc24c8616801f12d4021890f0f66067c3be807b001e03e2012c2d1021617ea001cb6916ce0c645b84001800224fc5b4400196d22d9c00180e315da2bdc57c8b31185217740128b6316e200044aa800280032d845b788e3047a16cc0308abf0b7619f43e887d300020cf4304879f0c5206740cb823f0d960bd4093802b0e3e2024075402b83ce2db2012cb670006038c61488e10f920922003c6b71059000e5b88b6d122a00941688b6715da2bdc57c85dd00062afc3f7802b15da2dc45b6891515ee2d9c0018abf13462dbc57c8b2f1652177442184db10de001c5b6891515da2bdc57c84990a9d001e408852f08f612cc5b0859f110e238c2da85c90a9e04ec20885bd144e0e341628169000e1b140db874f024a0bd2015c073105620b40a48089028a2d8c4bb897b12e606ec046871b009e00ac5b180050b4a168c2ca806700961a5a015c6110a9d000e5768b3115ee00945b88e1916ce000c55f8b6d122a10845b689150fde3c947788d8b0dc60b441dd8ebd1e0615145148d0303fa)) (q (ReplayFast.packedGroup 6 0x136026805280970394792813e80273bc40728f2516da18c400940118236376468b813901ba03945b880210a7e38640198b611ec63bc475e8b671e4a0bb43ee8f73149e004456c8073022e239c33686c700460d7c754804f020d004600d811b01ca2dc45b387dd16c20bb452787971ee60d8468b8021008e38646ec813901ba14fc278803301ae0df47b18ef11d7a3c940038b6d0022006c0728b7116ce2d8c0ca818f0fba2d841768a4f0f2e2b043df85d701ae0df41b0800716da18941668035061a1b840cd854d11360d140fa804907a61f643f38403122a2da2008c02300820bfc3a983731d52004478183c502523e143798a611422012a027ca3d12da3c0c76a8010808f046c6ec8e1916ce045402382cd15b22d8c021818f1b16066c3df82ed0fba068c269404796ce046c70c8dd9022a008c6c58043022e2da2021cb631b3e08bc05d40418fa60302011cb670f7e0bb43ee88f5149e252c09040219a2e2d9c0be8d9f00e60dc200dcef10236376475e8b6701ca3c940038b6d1c3216147b98b711ec6006c5b48ea7077621d43128ad916c6367c0488069032a0c0426b803f0a7e13c40208d8b045e0d842a880230042186c10f86ef0456345c212845508de05ac094404181ca2dc42c282ed16cd00fe6cf807a80372dc42c280e516da2da443a8ad91b3e01ec75e8b690776386475380e50b0a2d9c08d8b7110ea2b64034830109ae02446cf8b631ee63bc46ec8b6d0a7e13c4080880700320d842a882ed1b1608bc35a801b1a2e01f4458401b9ec62d9c0728f2509ea001c5b6801d0ee6205c04f83610036109201cc6e3125a38645b38115021e05aa01ac79f01020c32016c03509120782012cb6701fa048200dc4e30aa21b84194401196da13c44038151003213d4008401982660b24057401385360492003cb71000e2da2008c097022a0efa003cb6f008e00445b68915157e1744016858514a2293c3cb8007023624fc04d82d10196045c5b180610212238c009811d0b26090c12c84cb0fa62a5c0e486cb007204d4012801b00320ee425a847507f2183403a4025808201d408580db0b762ec413a832d067a112c3878043004a27142e2403985a2026c49f81a9010e0b143b4834108fa010c23a807480270044003802d0b0a046c08b8b630212238c03082d1127e294452787970ba206a4047803901321b2c4198121152e013c0b880130152187c33289a5010e0ee448f899880270b4404d893f0352004c4278609034216ec09a80750552052c01f404f805a161408d80cb022e2d8c08480110ba20b44030808f013600e4419809900ca0df449f8b6d122a2afc037872500ea09fc23a810a808f24fc55f803d028a2db43bc806302922d8c05b80668083053401fc15f065900e604d893f14a2293c3cb858516da2454009837303920b2c0d185e5099a01140cd8609109e01bc0564007805a29440088a4f0f2e16142e88b6d122a2afc0098041007e001c5b684b103d6004436689c5034a00b419f8a51149e1e5c48a8abf023a091c12186c7060e188c5b28b6311c606642b783b5140a11c41ec89a702320c8c0458140800f2db425881eb002215a4168809b0d9a02640d2802d00820cfc5288a4f0f2e16142e88915157e006c0098065000e09fc1be81810e4a188c01c81210ebe1f245b18199012a0d2409a884f0d9a2db44e2809902421d7c3e48aa116c6184c1da808b140a166a01fc7fd06e624e40e485e50c4a0eac427803f023a01941be81270e4a026c168827e807f1b1c265810916c500e65b28109016618fc5b180f7022100b670c80111ee62afc22d801900262db40278d170072015401f815f00ba011c70180b11d7a046c49f83bb022e0bb46ec814916c6367c0488d8b03be0b4429f8105045e0424237827b09e23c940b582430b8e37b4468881502ca22d40b6805f0276033c016403980722d8c3e481f680bf238c5b6847f0f2e1642020c04100be02c201cc04f1a2e04e455f81451c321744008845b0036004c5b68005045e01840848dd911c6115c04d82d101ba029c05f82a90586010402f8ded10d613c40588ebd019a24fc1dd811705da19f46cf8d8b03be11bc792816b0072171c0b288b502da042c0718f730032004c217813b019e00b2071c43908fe1d7c0de8075032e16cc28240bf800a0b4404d804f157e2db448a827b17a209d40c28415023a0b4404d810900c217440088013127e01d407185b30b762ec405f833d0c1211dc23a8043109e0d7418a410b8082017c49f85d100222db421d844108fe0cf43af85bb00e902c62e8833f0962110203acb6d122a2afc348810b00e9013e2e8801116da245455f814d096a036c08d893f022e2d8c168809b0062013c348830300ea04ac085847f023a10ec13d401196c2036c058814d096a1db45b1801082830b4404d801b003224fc2c881d512fe183441b840a824f00140938b62827f3dcc067413180ae189a055c45316c600146cf801d015604c40bb413b9e0611543024137854204ca098c7f103fd04ae5b686f500ea19340ab41298c8622c422980f882132d9412185d70255041e084810707e1049e5b387c90bc61bf437d8b6916da2dc407e8b2506e6183c44441259ee6033a081c1fd0512340a016cf030c62040c783802c8237046c092880116e22da40028b67017a2d8a092c00516ce) (q (ReplayFast.packedGroup 6 0x4c1918303008a002c5b38b6d16de2dc4002832316d22454013800f0022005c0b9400b8036149c0e5400196e22d9c5b680010016007a006cb6716da2dc4006802480372dc45b6800516ce00cc00485db0ac606540c781b9027a1cac3dc850d0682006c3e18529003a10445b4802f127e0054015808300521efc3f3802080572dc40168b6f16da2da41a0884f01a6177c4d284d11335006e5b68b7100662dbc00280090bb6158c0ca850d0e5606e409e82d1007606c4443802b006e150c1a887150be6147428b803503d207c40c2801a800b2dc40028b6c806b00cc114854d0ece02cc227815d01a900b65b8802d16c62d9c5b4802e805b2d9c01c803d16e200d4016403d96de00cc02b81b080732dbc019803900ae06c201ccb7100662d9c2b78195000e2db400280090bb603c401a8b69122a257402881bb071100d655f8b6880672db45b38b65001600045b8801f8006007a017c003017900b600180f4804f000c03b400180060002012c003004d008e00180ec8043000c070401d8006037a00dc00301b100660018088802f000c0634015800602d2009c00301090046001807e801b000c046400b80060b5a004c003007900163bc800396de2dc40728b69127e2d9c08b8b6300262d84001800516ce1efc004833f005e1ed2002c01516c9000e5b380e516d2045c5b180051bb22db401f893f157e38640088ded0bd6002c70c80e516da2d9c5b481170026345c5b180111bda000c5b1822f000a37646c58d9f08de23445b48abf002e20542a984e70496362c5b18005021a17fc68180c480073d8c75380690602024401f80051bb214fc278842d1de2002428c8f731e4a0a84215801909ea058c00e801b01ca2db470c8ea716ce2da408b80690602024401f8b63000a376429f84f1085a3bc40048519054210ac00c8f251ec613d40088ded16ca08bc6c5800d1ee6001c00e8773102e027c0018f85084a1bcc31e85210186154c14d802101b61f7c49e806d0506126430a402196c600146ec8d9f1c322d9c68b80a103d9006e3b98112802b2d9c2c387bf0fba0092009c0e516ce2da4004811716c600342b7833f16da036c3ef806d0c4601aa008c009001a039c098400996ce03947928b6d1c323af408d8dd91de200446f68b71001217ac00a8d8b0dc6037433f803309e2004c7818b691d4e040403c83bb127e2afc08b8f731ec613d400586431162025a005c61d0852092c2a9800b0125005e68c8dd908de234440a81ff0496154c337401396da0f1400a8d8b00222d9408d8b671c32005c5b08d190cf600843f88d031016016477880090236376470c80151b161b8c06e8033002219fc278812f0266006c1178b610cf6346470c80090022046c6ec80151b161b8c06e867f09e22dc45b28ef11d7a03945b68b6716d23a9c1dd81170c8602ac06288b10025008600b8d1901ca2db45b8847f078a386400480110236376400a8d8b0dc6037433f84f100662d947788b670392006c1178b69020224fc55f8117042204cc0a48d9f008603fc0ff80b9003a004a00dcb7101ca2d9c5b1837100e5005e0728b6d16e211fc5b380170dfa1bec0e4837307122afc5b4401786e200445b28b6701ca2db45b8847f078a046c6ec80151b16001c0398b631b3e08bc00b87d303921d7c1ce80390de63bc4004811b1bb2386400a8d8b0dc6037401980110cfe13c40978ebd01ca3c945b48ea70776190c4588f731ec603e200bcb6716e20394039801116ca1b4451e88e316da11fc1e28e190012046c6ec80151b161b8c06e867f09e200cc6f685eb1de23af41248755106220cc3af86ff019219a4022871701b60f340aa8d0301de1a74049849916d23a9c08084290c2a0eec09b8643133e22c439d801d102a004a00ac0e5002a2dc40088b6500462d9c3df82ed149e1f743cb87550242026461b87eb0dfd005600a8d9f16c6386400480110236376468c813901ba19fc278803301ca2dc46f685eb16ca3bc475e8b6d0246340c43c80fb002e04bc2e380211c320024008811b1bb204e406e867f09e23bc40978f7300662dc45b380e51e4a001c2a98753023e1bcc00d8f6301f1008640a80b9116a00740a9801280373af445886431d4d00565b88ac115b200541b882f6802b00542c280ca802b03945b88ac116ce1efc02d400996e200445b280e5001203945b8801500222d9400d80e516e200540088b650245006e68180d11b3e2b64011400996c2346433d817d0012367c04e8d02802b00445b28b671b16077c09681fd0f92238468c8d030dea040c1e9400389fe03a4001401180362dc412180eb0be217d42eb8b6701ca001c008837100e62d8c00a802c8023046c168801b01ae0df47b18b7106c23bc46ec8ebd16ce0394792800716da38645b08d170272037401080330a7e13c4023812f0b8e00446c5803516e22d9c072811716d100d65b18d9f045e11bc0208b63031e2d9c07280070c4a0b3401a86e1033615341a280370092028a020c041009603940268b6116ce1bec4198ef11d7a03947928b6d16d23a9c1dd86431ee6006445884f5003a025c3b98f03102e28f418a839d0d42027a026cb6700820dcc43a8b6880971d4c1978019017213d400e877300960a6c43d8ea9127e21d47b98097102e3c0c04f86f3042229441588636805b052c12882a5009a067c19b802d0691) (ReplayFast.packedGroup 3 0x2007c5b4400196c6006c5b4800b0002005c00c86b7002600740018009000a1fba001c00300220292001c00d000e00541a0800e800300045b8800301e5007e0008b71022e2d9a003c009000e00144ae4019800200645b84015802a2db200ec7d316cd003e0078506803706540194017957e2dc2009c7d116cd00460008b7116ce008a003c001000e2d9a000c00116c62da45b3802f16e1003e2ed803280172db448a8b70801300245b84001803614e40198b7116de2db400d84df09ba23bc000858506c200c4038853d16c22da455f847b122a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084004008000000000000000000000000090009410000420200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084004008000000000000000000000000090009410000420200020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084004008000000000000000000000000090009410000420200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 58, 76, 82, 84, 87, 100, 103, 207, 218, 230, 235, 250] 0x400084004008000000000000000000000000090009410000420200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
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
