import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6604c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x15229c52889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744c821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1422741081d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394718c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ba36c668cb)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x1822c457891) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20230440841)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb4561234)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19631461883)) (.fork (leaf 0x1ca1d432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e25c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45b8a9) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x15629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac3182b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1822844f899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44888d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c43786d) (leaf 0x124898))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2022043c861) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622a452889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x10c177) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d81b) (leaf 0x13783e))) (.fork (.fork (leaf 0x10815d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x1622b454831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2ac4582b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2944a835) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622bc4782f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722dc54839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1131cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3345686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2d459835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2844e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10815f) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c22844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61d439863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x85)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca1d432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1de39c718c7)) (.fork (leaf 0x14227c4781f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1722a453889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6985b)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x106a0b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea39471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762bc5588b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xda19426845)) (.fork (leaf 0x1722d44a835) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2544681d) (leaf 0x139842))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c63867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b839) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1422744a88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb155b2b4)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xd618c2582b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438861) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c460881)) (.fork (leaf 0x17e2bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb956b236)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d436865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43b859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1d239c728e3)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43582b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822c456831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec578ab)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3346584d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc59837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f861) (leaf 0x12b826))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646b899)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc32835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2cc4a835) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb355f2bc)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c54869)) (.fork (leaf 0x1822844e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45288d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b62744d81b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0xee1cc31853) (leaf 0x12581a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x114195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c69897)) (.fork (leaf 0x18622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4b88f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1c61cc35863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x6704e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc31853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1622a453889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1822844e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f63746d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d459893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c69853)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b44682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x118629450))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a899) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023c4778ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a895) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ca31452865)) (.fork (leaf 0x17a2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b899) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x1662ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17a2744d895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca35462845)) (.fork (leaf 0xde1ac3182b) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c22844f899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2b45582d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c437851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc4b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e460881)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb8d6a236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1a432825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4d897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3284d) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844e821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc6d8d3)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c456891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc32855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f22e45b899) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2cc52835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a86d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c63847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c48821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61d439853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4d897) (leaf 0x125643484))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbbd702de)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de39c71867)) (.fork (leaf 0x17e2844f81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227448821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc59893) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x108177) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2b45282d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d42a835) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2c45788f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1a433827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f636c6585b)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d459835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x17a2844e895) (leaf 0x138840))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1822844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc33863)) (.fork (leaf 0x16e29c4b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x20220430841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x17e27c4b88f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722c454889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc5a839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16629451883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e43b839) (leaf 0x129822))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469893)) (.fork (leaf 0xea1942a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c4684d)) (.fork (leaf 0x108a0f) (leaf 0x124818))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20238440861)) (.fork (leaf 0x1722dc53897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043e879) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc2a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45b839) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc5388f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1422744681d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11a804)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1e23a472869)) (.fork (leaf 0x1c22844e899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45282d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be35c63897)) (.fork (leaf 0x14624c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5b036)) (.fork (leaf 0x15e29c4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbcd722e2)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103e57f814d03b910361148218881720e4481440992162efc48443d98d2e0f62203c7a30e5a2032202c7db0fc22c4a201cb07151e2f2c54543f5937226ec13c43f3957e2c1a1f5c3f7097212121f4c99313322c4a1f3c4bd159e2bfa1f0c35506ae09da1efc2d104ed0f7604c81d487b319e44dd865687af1c3c5d28708879b12e425d877e822f045c08c827a87932bfc0ee8b4d03b10f1e1a7834b04ed0f0e1a9835104ed0ee6194832f04f50ede7cd8faa85eb0bd46f843b385ea37ba1d8c2f51bd90ea617a8dea874b0bd46f442b7856e341a1d1c2b71a090e8615b8d02873b0adc6804399856e33fa160c2c119f10e561608cf687270b0467a4381858233ca1b9c2c119e10b5616a8cda86e30b5466c436f85aa335a1b6c2d519a90dae16a8cd286cb002c665436385ca31e21b0c2e518ed0d7e1728c7486bb0b946394359857a315a161c2c3188d0cf61618c44858b0b1461c42e7858a30da15ccc2905ce0ae460d433985ce305a19acaf90af50abe57d82ae853b2bdc14e414195ee0502199c2cb087d0c562e38ae50f910c3e23482fd8ce61c3217dc7110cc61b5217cc6370c722c4a17bce051076381a17acde50002379a179c08300f100ae580830100560c22178c6d517021b4a175cc4f18a202460488b0485ab333c1458cd0858333b433f8cee857f33745a38cde8577342434e8d0a856f33ec1498cfc856732f465d8b4119250a8e0798ca68017002c65b8ca70562002c17182e5196e0a8c6348c791916002c17282bd196e0a8c65c8c9f1942324c6438c7705d6319a158cc7d167e31fa151cca718be2cdc630400b85e20acc1728c7b05c631b416a8c5d0586313416082b1056e0aec15f82a300163ea47d38bdc8017002c5f542a385462fe215fc2bf18050aee15d8c10856f0adc61042b1856230c2160c2c1187d0ace17282e3057a0b0c1628c8f192231fc63c8c6918d6318462c8c4718720bcc15c82b31832306c60a8c090252301a179cc290c123092178c2e505c60af46518ca519260ba46458c7918d60bae62b8c4f16623142174cc9318fa2cec63f42e785ce30141408c0685cf0acc60442e598de0a3463842e3857a0b5462d42bd85c60b9415e82b9056630ac6168c251832306c60a8c090242301a172c2c518750b8e1618c4885ab0b5416282c118790b561618c4a858b30cc0018c34858731041428c4285830ac415e8c2e85630adc1588c1e856f0aec15b8c0e85770afc15d8c00857f0afc1608fa71f4a2f6a160c00b17d10afe1518bf6857b0ac415c8c1c85630adc1588c0c856f0aec15b8bfe85770aec15e8fa51f462f6215ec00b17cd0aee1518bf485730ac41598c0a85630adc1588bfc856f0adc15c8fa31f422f5a15cc00b17c90ade1518bf285670ac45fd82b3056e3e7c7ce8bd2856f002c5f042b385462fba158c2b105663e847cf8bd48567002c5f142b197e20a8e57d8bec80172bdc5ef400980122dfc00542a180122df4005429f80122dec005429b80122de4005429980122dbc005400780122d840054005800a2c8c0034293800a2c84003428d800a2c7c0034003800a2c74003400180022c6c001428b80022c64001428580022c5c001428180022c54001427d95fa2be4587427b95f62bdc586427995f22bf4585427795ee2bec584427580162bd4004427380162bcc004427180162bc4004426d95d2002a135cad5001509a6569800a84cf269c0054263934a002a12ec84f000d09664248006848f211c0034241908a001a11fc843000d08f64208006847320f400342239032000a105c815000507fe408800283eb202c00541ed8d26001a0f5c691000d074e347800683971a2c00341c98d12001a0e3c687000d0716342800683831a0c00341bf8d02001a0dbc651000506a63278002834b193400141938b4e001a0c8c5a5000d06362d180068317168400341898b36001a0b8c599000d05b62cb800682d3165400341678abe000a0b2c55b0005058e2ac800282c3154c003415f8aa2001a0aec54f000d056e2a6800682b3152c00341578a92001a0a3c547000d050e2a28006827f150c00341318a3e000a097c51b000504b628c80028257145400141298a26000a090c511000503fe003850f000903f6003850d000903de003850b000903d60038509000903b60038507000903ae00385050009039e00185030001039600185010001038e00184ff0001038600184fd0001037e00184fb0001037600484f50015036e271800881a7134c00440c9899a0022062c471001102d61ef800881670b0400240b1857e0012057c2bd000902b615d800481570ae400240a9856e0012053c27b0001029613a8000814309cc000409f84d6002204ec1670009023e0b280048113058c002407782c2001203ac15f000901ce0ae800480e304bc000406d825a0002035c12b000101a6094800080cf02d4002406581620012031c0af0009013e0568004809b02ac002404b8152001201cc0a7000900d60528004806701dc000402f80e60002016c071000100ae0358004805300bc000402780560002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa6e14d8a66853f0a7c56b46118542137a04dc59315f6026a13fc00104fd155e00185568c1f0a2c099437586ea2c121bcc37916090dee1bd8b0486ff0dfc58243e385320f8a1bec37d1609183614986948c170a1403c430186022c02304c28100610bfe17f8b0088eb0a6c23a406f800601ba301c28b0cad075e0eb8afe83b3076457f426f800e09ba0edc1db15fd0c7618e8b0286130c245804307860e2c02181c303160118061508aea864b0c9458145fb86362c0a2f6ca8b160d179e0048aee8b9f2a1c583456395222c1a275ca8d160d121e5448b0686df121c583435f850a158a162c00909d501260248b0081830dbc0608cc5197618bc65e42b198fa172c63f40c18b9e0d7c65382b106be329c2e780c1058a3264640835d0ae60bac19e82e70b320ce46098b2718290ac66498c9705620b12060cc7d018231fa2f2c24d043d178e755850b1d59176e69d87191a79175e1f882768ba7002427542fd8e220bf22aac3d70aaa1c5413e45998b32309a1afc35f195d15e62bc8f6e8ba315e47b645cf86be32c2175c2eb18a515ce2b98c628adf035c2b745cd835e2d240d945b79cb20cc472d456f850a0d3c2b745b39b161e3c6c645a99b161e546c645a796020c040578302833f1c940cf827d000a09ea2d2cdcb04a237222d1cd991b36362c6c68d7f16ba35da2d0c77915fd0c161828b0088d311a4581459f96020c2459283048b3b0a541bb459b87f61486231843c89772a7c54c8b12887b10f45b4843686cb0b4c2a3436182ee089c10d435995fe1644209425184a21ffc57f4341845e0852190c5910c310ba633e870485cb05dc10a42e38cd6144a16ac38916090b062a082bf86422c0a15ec2810a410ade25d8afe854739641a08e5a80170afc2cd82b705820b0c67582d506c20d6400582bd05c60b946658cbb199a31f417482a318fe32f42e88c508547315c63582a318fe32f42fd8c60854731e46338c77191a327c1518cb286b30d6464383650566326a1b0c36505660d8464f8cb5001633322cdc2bb1a290afe6938d250b360afc68b459b8586339c1ca83a306e30aec68942c386e2166c1af8cb505860d84650459b99920d7c6578ca7198e32f45a18cba86bf0b0c64e8c9b05d20b1615c8c8285870ae41ac8c8885730d7c2cd859d05860b142cc82b88b3b0bac62a459b8ae631922cccc250a82308a2cbcdd7000e37622cace13000a38522c5ce2105c2388a2c1cee1133a3b7a2bdcf3f14aa3d022bccf6b09423da22bbcf8b05423e321b1cf9300123e521b0c359191a0d8c2b982e318d10d661b0857705d60d622bbc57318cd07560ea8afe8aeb2bfc33e87f10f0115ce62f859318c115be04280788adb149c2f745698a5a1b5a2b2c6730e15158600082cf051209fa2afc5710ed515762d585270a41156e33f85930eee07522acc5a90b5609e22aac70503821c220a7caff029e147a0eec1dd15fd154e033806303590cce23083328913122458345518b8e153e3fa861889432a942508b068a9b18740b6854b8c5209f22a4c445089e2c422a3c45302e610e22a2cb330361150e0f0813b036514de08b827b008603c2253c4a703ca06ba299c15303a914c65808445068a0c22297c0c3018e09da295c40107fe09da170c2e1160505b630e816d0c3114a61dc83028a4b085410f8b5f0f9110a648684291205147e0f081da80eb07540ec80750a3b078c13d451b8c8619145894519946228b45158a2f04fa18f431f8b128a2f3c8c5198f248a2b25945cd89668a2706b459781b08a2310f45b5843883df362c0f78d8c884b231c212450f947228d4589450d8e1a2e1c385450b9252248c13e4509895e0dda01bc03716010c7e18f8b0289c3267c27045079a823552282cd8b03ce363226ec62b0c5a1372281c90d1722241a280c3f708c210da0d4ca5f09f505960b281a904f1125657f87fb0b161d3424a4427907209e20dbc565084d06960db81a489ff1a7c27ec65f0cad138640084e089f710dc5b8843a861f119c18744f99ea60a6c7aa4429831210a227bc839143913d67918f25147628f413e44358faa092c21a44578faa115a279c99b081113c673e8e9289df3bac14c8eec89cf3dd427344ed96da122a274c78315fd11be1f68486856b11bc15a44d99606119c18f44d78ba6175c26c84d6898313047bf44e789823df2272ca2d14562c4a271c5af0be1104634b86790821138656f8aee89bb2aec55a8b1289b7187c26ccb870c41135e2e985d70c3d072636881c90d9d125624a8afe89ab16a42b144d39606119c19044d18e76195a267c49f0911123e564848e83172afc204823d031609f2266c5bb15ca258a265c6990fce1c4c38644c98e261c5c58944c5924a2c4a260cf79053e3dea25ec67d143912ee3fd849489571b9c3718476894b1d443a78278892b2b04247c67d0ef110b638b8711085a08f413e44778c322e5430d44738e9a1d2c13c44718faa16b42f741a5834a1b3a22fcaff0f062ed43bd44578fca0852221c70517521c1a157c83b055d10d63f2821c8867064413e442f8d9e2ea4366442d956e2af4589442984ba09f20f4cd8b03d23632213c8c70e9a16d42b14425918a09e2210cb0306462d9c18f432386462c0a20bc749160d105616682c704ed0f7e16b83de847b240c11e890888272bfc561877888230a2c3a0865d0cad) (ReplayFast.packedGroup 6 0xa5c6fa47e784a61f760c082128fb7118421f42ad855a09fa0acc159027e186a3ecc24d0425056e367815b0da91f4e78d8f2a8f9b0b5413d47c78d8e160c260868306e2139c1d147c18cd21b323dec78b04f9095612a8b108f6b1a5c34d82788f6335a46bf44338b22242411e84330c3d1ebe2b5835e83db2bfc33887890c71071e0f681c70c711eae3118b910c391ea60bb844d889a14423d3c6270b0e187a3d2cb070f43127c1b747978b1a0d7a3c9c181086d1e460c0878f88ce10da3c1c225048608623c0caff0cfa164456485a08eff1f543ba415d82c205742f8477d8c4e15c42f9477b8cd229544f64297852e2c12272c96f12fe13923bccb0108a6011c18047778f9e1dd634c87c88edb11a421d476b8b0a189c31247698d4a1a8c13c476582e609da3b1cb1309ca29244f547618496087a34fc6a10d3e09e23aaca5500551d4e0b8818d0c3d1cc634f84fc8e5f27b412c89e68e5b26bc4d882788e5728bc518827c8e53127c25084868e4f10e45aa843e8baf0fbc2eb4723850e09fa390cb07093e122238ecb05093e02141bb471b807a060c30447098b7e0d7a382c9b5136e09e2380cb01077e2c1237cc20b04462872375c44b07ca0cca372c33116011b867828f1487533bec76b83a88db73ac476146d987023a82344ce871d411a067438e9a8cdf397c73a465985ee392232bce351c91165e71a8e4e8b17165c2c546559b223692329cd911b5519461cc8d7a8c9b35946bd464b9aca36021b9c3731aa9067e0cf8d328c93346c6994647833e34b2322cd1b1a59190e2bd86811d8915ee1d2866f1d650e961c086591d390e061c086571d110e0619e86551ced0cf619e86531cc10cf617b86511c950bde17b833d07020e946fd42f785ee38da19ec579067a19346de45798aee192c6d34577885a19246c9442d8732191c6be4399873219146b344078e261c54216439986e6190c6ab437385e60e646a142f3833e0dcc69742bb850a004c1e182f2833f0dac15d8d1c8063003c006828100ba10540184079850a030c0418078800f1f6c0038406833b1c7c0ce819e89a31a8c4d8828b0cf2198426844d5918215ac14287430b1a13520dbc2850b0206da27fc28b136e1d3c27f43db94c22162152c3db0549028e1ed80a285730ae434442eb857232ac175857b19850dae15c836b0aee32b227cc4f90af116662cc85788d0b13e434246c78b321a12362cf1f1e611b0e7908f2e8d833c7c79746bf9e023c4235ecf011e1d1aee76783b28d6f3aa475f46b59d4e3afa359cea91d791ac67538ebc8d5f39f474a46ad9caa39aa355ce571cd51aa672b8e6c8d4f0e8472045958b2a390217acdb105e91a566d982f48c9f36cc32746939b123672348cd871b391a3e6c48d9e8d1b35746b8400b8016353a345c00b1a991a26655836a85731a2415c8c848d13320464c43639f060d8a1d1cf8106c50e567c18f8686e33e047c340c1818234da19cc0c11a69002e060800b1a710b0e19c8d1e81831a241b883a3072a03041618ce88d130ce46914687867234821b1cf8506c513067bb84c08af33d9c2bc46859eca15e22e8cf630ba11a0e7b085d089f33cf427c45999e7613e22c1cf370b3115ce79a857287673b741d943b19db60ec2277ced909de160c77244ef89de3bc2340ceaf0cdf3a6432cce850caf39cc32ace5d0ca7391c328c2f71c650e8670083a08b2b380c1d0439d9bfe0e721c9cdfd0725162e6fc838085ef0e942c585951bee0bdc70445958b2a385a2c5c58b1c490bd66e282f48c9f371c17a436d9b860db22d2cdc106d90d766df835c8b2f36ec19e43a58c9a0e942cb8db90b4a37322cbc5971bb519366d1864b9b1e19266bc86479ac619166a986439a7e0e666958373857634621b5ccc105d50aee2bd82bb07320dcc6708cbf06d50aee15d8d0c8af732a42bbcc8119290b9e60a82e6876f304c1734363876e0d8c2bb8f9086c70d8c7cc43b7876e15ec2bb8f8e8af70d8c7cb44f989f23d442bd8f4689f313e47ad45998b323d3c2bd8f448b3313e47ac45738ae63d342bd8f428ae713e47ab43b38766160c77443b389de3bd21d8c3b10b063b9a1d8c4ef1de50ea61d485831dc50ea62778eee87430e841d482f71c210ea62ca8e1e8743162c716439d873a0e8417b8e0e8743165470e439d8b1638aa1c9c393073a0bdc706439d8b2a386a1c9c58b1c510e061c0839305ee382a1c9c5951c310e062c58e2685eb0bd41c085a51ba90e062cb8de286db0ecc1b685a51ba50db62cb8de086bb0ec41ae85a51ba10d762cb8dde867b0ea419e85a51b9d0cf62cb8ddc86730ce41d080c119ca0e4a19cc2bb1a210bae175839d07020db467142eb8576343a173c35d0ae60bac19e82e7067216622b6cf4908d23d2a116c229045a15b203ac07515fd1906142809900f104ce145817d02a204ca2b4c1770681159638885648abb0a1404080788a8b1c542b44543850a02e404c80788a3f078409d85450a85146e140855c89fb0a2c27e451995fe053428f44e1945628b428d851880130024270463b85962c0a130c25104c1137e114821c87b30a2c1ec43eb87d62c1a1d6c21516a60862150c3ad0542113c26f44119376104205bc28d016d122e2458b06890b121458346398f022bfa31bc77d15fd18d63bf8afe8c2f1dec57f437786ee2c12309c0011035))) (q (ReplayFast.packedGroup 6 0x245e1fc8828922b3b2c1d8491380be1822488c22b04422c42485c0d904ed2406395866713d11986330860291ff28bc41b8a2091fb08a40d7489d8e72227247cc3d3073d23d606b860a91e70334068827691e31aec35e48ef9c6238e2470c8e1160900d601a8039035d0a7614b829c91db3ad4475c8731d8e13ba474ca3f1e4901960318067035d01360268065035d239e010801915fe093403a48e58be62e042fa481f8e2a207a471c7470e8a09e20f5c1eb04f92026010801f0032147440448e19d560e3c756433f9cb20cfc72d48df8e5a2084309433b9cb6396419d8b02867f0cfc58146db8db60ea246ec5b71601154e059855304f5236e31a8ba30c6d23662de8c7f0566329c43280bd19260daa466c5b50ad61cdc46648d795fe35d42d988d59afe36520f7c967172e25720f4c1ef03d22c42404c117101114760f0851c91a70d3424f848c91a32bfc41981c50865123e2478afe88272bfc2c7874d0825233e45b88bb04f1233645d858f06bd16a66c58d8d0b521e7c58942c786a20a1c163882891972a8c43148af830e003416b803d115d232601e83008b47366c2d18d751afd231610d8b39042522d64d688b38e562892458c0d10c110c2e143830a915f09dc297860885730ae4405827c908f1c04423451b8d36146a456cb01060a2d8c18148ab9602112c294459d8e022c042ce8b04915302e405d8276914f1c044b148a582fe3c2a451c28f04f522865b1837a913f19ac4f2489d95862a4a44dc46908c22afc513489985962c0a14bc2971601222e39f87491115225e3f985a089b3018426c4895944e2e94510488b91162bfa449c31f064611a441d8a1c912327a45cf89ee911f1d245608a92911b010c294cb01059614a2445c13503c2144a444c8390c25221e09b823703552216580804311070ef443c488180860c0a212c425152521fe34c86d490fb26b455f8a928f2f0dec1bf8085050e09da2e0c5c10f2d21ee56085ce8a97189c2a5487996020a542258300811306ac04481ae823b2c0414783088237046c08e8b1090ef19a452a86ce8eef1fd43bb484994aa10ec1658b0088df2c1c24d846e8e432c1c42484010e412126583849f09151c861e18720908f2c0417f8b69060d1f1e24f83768adb15b43e345998ada166235dc8470d750ea64248847075115ce2b6857289df211c2774687876e1a1a2c5c7eb0b150bde1db87eb05ce0bdc72743938fd60e4a2bbc3b705ce15dc6d5439d8fd60e72353c7eb0d4d0ce61db833885870edc161419f85ce0edc0cf40c1876e03021c0c2e70fd60edc1c08e9a8cb30b9c1db87eb0cb119461db82e70ca110b61db82e708590e9617387eb076e0e9219ec2e7076e1fac19e8e748c8f0b9c1db86468af30edc173857890eb0b9c1db85771b490dce1db82e706e50bce1db82e705e50dae1db82e706d50ace1db82e705650e661db82e707323602346c00b0d191b661db87eb05ce1b62363c56d0d8d13e62b684f88d0b15b434245838ada160a35fc8490d7d1af642486bc8763211c1d843b3908e3b441d9487390923bf20bfc8491dfd054e0a9860e82f705ec0bf827690e306140c3827690df14146cc486d81ea14f42a648458a8a14b438a88448df31d143a387f10cfa1be413c8769025e0ba2435c6d7108b2e7c368418388ce060c21b464f9b1607f46c6459596020cbc021830686db1fac42388490ada2bfc6bb85050c9a36543298daf06da193c1ce85951c7a1ab472884f11cce1ac473d86bb1d1e1af475186c11d721b1c76584c10762211477f84e71e161a0c78d8f2b0b0521a6582808d095e0dd2433cb070e922b0c2e743ad84520eb2432ccbd0c5e32ea431c9ad0e5627b2430c18110bf092c10d485d8a4e1f7c367485b849a02f410c485985ce0edc17985db0a0d2156229817710a710e45ba843a90a30c0c29cc32b065a2c42291c5390a460af2261cabf0985213e7228b031cce39a4426c5b71c9a38bc71c484b9cc639942db8e2f0cad210e30b8baf0b411a2e06582290759002e1db868b109634a40cb88430015212e19c800a832f065c68b48499dee26cc77c43b799ba19ac66f42e785ce14d41db47eb8fd62c02423ced5077e3b4a422cf8906c5210e16180c0900f02f41298806908305dc2308440807705d401d405580aa00dc30445c58b8a14fc15e423f847e289241fc3ab073d20f62e085c504f1186e02e803a82bf091c11c890c807700ec3044129828e057c30d41218252048430c48338c3e050c30c4831971217c2417c62b0c5a2c4a416c6270b0a187a029c03700a61822415c18104a6084a414c2ab04fd0efe58283bf1601209e01f86088c67164423b423f847e2872318c6330c622c4a412c5910f090cde19b827a9047025403d47dd84961f7240fc71104f9207656182eb8b22240a15ccd8b0f323632159c2b905660baa40dce63103338e472648179e46291479241979a76065c69e48159e0e3c5a3cec79d04f9204e2c985a0900b0ba433e88048e4b34ec3928d3c902335846b4480f95fe19c438681d309d1203657f86710c72074c386480b9b161e746c641c58c6a07142d04809812e02da403c22f02d6085a38fcd3b0e3e34f20c4c90d0312240a112c233044a2c421accac30b220d640e28634900b051c38648038c0609e23ffcea31d7101ee03d860a8ffb0b743c847eb9be6) (q (ReplayFast.packedGroup 6 0x1a0c27343b788ca14e21d4c5af13362592158caa51aa20ac427743a1954a0ac46a883a085cf2a941588d510d7e0ea43f582e7076e15ec761436d954a2a9c1b648599aa20ac442c456d954e15b2337caa50cdd0bde6a882b10d7e0bda2bbc2b11aa215da357caa50d5d13c655284f0833f0ac40cf4381954a0ac46a886bf070119661588d510cb119461588d510ca110b61588d5108590e965528d5105621afc1d246478562191a2bcc2b11aa215e243ac2b11aa221d21b9c2b11aa20dca179c2b105e50ace15882b28a0f354428343999aa20ac41cc468d9aa21a32005cd51001635746b946d9954a354415886bf0db1130655384c089cf2a9c2734ad3954a39e2568cd511ab52b3e6a88d588c132a9473d405180a21822566c31106112b1e3398a3114791ef63c487bc807f00fc0184abd877e0c0219ecd51154a0ac4722833c956714146ba4ab19b2e35843264aad94122aae0468b0495531934329c65306b9250e5838aa31285282e09c8a0a813b02740d94aa79ee22b2c7b94aa59cde22f47384aa19b0a168a26cc4d9160507f63b487f50f9107e60fe81f904f521be57f8d771b0621ba4eac9b313a92a7e72c86e51cb50af630e85dd0579173628e85cc808b011419788ac8dc7011429446dd8dba1b8c11f4a9d914a3c6a54cc0fd01ea1cac41b8894952f03f407a872a952314d418048c9877a23223b2c1790ec92a3e32a858a91572c0413d804311552a3614a83089517175c43884389513147413d808b03652a1e517889094f335842828d6911a929ce1268177045e02f410f425d906e225412e8502920f241c5e3890494e3115421d4a6d84f2233c3094a679606119c16585fa94cb03442eb4a638562329c43282f294c314740ee436b85620daa52fcd6b1afe279212cc23904b2225252cc8731ca1295e3fb8a5d0bcd294e3e18da094a31cec39e827883e70ee40f9853886d721941b54a4d87da1ea2525c591121d291e22583ed087d29160bb8a4388a610ea520c1810ec128fe12887b70425287e23984a5143e2bfa51eca23177e28923c0caff0ff61e02172c22705c928ee14a8b04823f047c1a383e294730d746ca8da8946f28dc2e7406386ee018c1bf44ef8d7e13bc1db87eb05ce15ec764435d8d7e0d721d0c6bf0741162e35f858a8b4b1afc2d246958d7e1a5217ac6bf05e9196635f8658867b1afc19e4a379762158a51aca95105d28ce2508562943f092c1094a1984521a4a24bc4970c2100be01781d4942f089c3b04a1385ba13ee23384fa9423394c4274a0f960e2b9445c85ce941b16b43e887c8902336642d185b31021282e25781aa9413128455181aa940f0f9c25c8a1e93f3114c0bb8438901f218459c87dc901b2bfc4078b93101927962828d9493c7115422589e483d7056c0f586d489331264308445588aa2c024efca1d179a287a19bc7fb0cfa1e12151ce591cb60a8c19b47d78fb62d4428047cb8f961f5c58942e393820b8a389c7130e2e0fa24eec52704f11dde572873f0eed27660f081b093af06c40d687e5012217ba4eac69d0a21274e1a88b04939f163430c49cb95ca129443e4809810e20224e3c53f12e9271622981770a21270e06f80e30d2e197c33b870491cf025c47344d396060ee4269488f95ca223a4e0c1e503be2c424dfc293077126f6581832516560afa4ddc7410e8609e24dcc6630f121c4430649b584a21fc420649ab87720afa35fcdb70fca36d2060c6bf018226a469840c1818235224d4cd3b1a7a2d6469447058e0a200a4d3c9e5134b2f344f3499f844e03540bb85e4933b12841bd499788d210da0a9c3fb02a5265623484611449264e2c8883293232c1c1e187a08fb70fdc3ed461b82f2186a4c7c8a9057516fe2df85c304f12636581806107a617ea4c5c27b0a3a022c4c4c04d00ca00d405b498796020e9c14a802a930b032c1178214930716b43e44981917e102a4bec2290a5e0852262c91d098925ee38886650da925e604681aa92ef08a4065821492eb1fec174497387f20fec46f497183622ccc0d9496d9172266c4ae496b8a4e17da4b4cd8b03f236321becb0506fa2ccc1bf4967895a1842349c215167a086a347c6930d1e362c6c68d831aee2d746ba49618a56121248bcaa313cd2146114821e8d7b329c15882b282c316dc580415782c2055c31046bb96021524428417f8d7605fa1d9c3b302fd0e4e1d986bc86bb0d741c943398672352235fc0c11a9505fe0bf86be921705fc786464389de3ac476443a187521fac17383b70c850e761ce87eb0742390a480c39d1c7d21ce1ce8e3c89df13bc43943b19d9a0ec246fc0d71215224e210889286372c0c5128a2114be20ec18d487781da240241ac83511bd21b611480cb03021d823bdc45310ed1c6e076886c8c3702ec30d435986b22bfa2e0c44b0ef50ff616b871a8577003415d42db85b6245a163c3fd058d146e29f851a8b0322ec2e0403b818e00ea2b3c7370ace16041af457f8e7a15fc2b3870892bf1a743df8212866b024419a46498d0e19224a9c251049a210e4218afe929f19fc33e81dd049a2bfa4a6cabf0ac5251e296872a928b2b0c27549438e7e121a49dc0cd0c1524ce3f887690f9124c622d8465122124be583852b06dd24b6295827e925716ec2dec7f10e921dfa28acabf0805085e4b285150b7a085a48cc44b0871) (ReplayFast.packedGroup 6 0x10ca12ac401030509163e786690da907de122825483e307dc0f84b9f896e0f5416247cb8f961b5a5cec04b04f5263641d898c97332bfc4718896972b18740b682f8810f1474043827a93071f544c14945960e1d244a241258a3a04944e04b93830211021eec25b07b91dc60f087709723016418f477183c622aa124c2490ee126964d289e2971f0a7c58941f783f607dc13d4b8d8a5611025c5cf330b0518de30b863717662bfa474c8e91e452e262598548921f199451889ea884f109c48749898cca152a043c0871311148e2918278970b16344814b83881609e217cca2b145a0be25c0c54100c21862521c16f14850afe41d82be96ff20ec26948d59ad2235457343c5889e0f125bec6490bb62c325bdc7f306412dde05e8b76815f295421f40a9815202bc4de418388ce060c21b817d04ed2de61e5854896ef0604129885096eb0fb421f44eb89d62f442434b739b2a1692511ca27174e288a567c873159d2c5e1b58b1696df019413d4b6d9cce18225aaca8f0b660d0a58bc64916191abe57f867d100a168431c8171038d12765aa8eb8872b12741b742d98b22242215ccb031c8a16dc58b423f85b21aba0e3ca25047e071c13e41f98572000c0fc4363872a0d8a0f6caff0fe21ccc0f64b6788020ffc5b34b218ca62c841ae45bf8fea1a8c3b485bf139d1d963b2843896cf237c1724975825e04c44ba457781da15da5b2ceb5076102fe05f88f8930b05dc4c2470793fe1c1a5b1c9011ca11a960c884da83db2bfc338878903d90ba63f886a50a7e0ba25b0c76910052d7e55f83e7099d2ca652f860916512c9e4788b26967b05dc1728b3d16552d76117821e96b7089c5a943a385a6035c06c852b13f10dc61b883a296b320dc4ef4b5593863a8a5a9c8f30bc92d3e563899b147a15dc3d3872a89d3266c41641ed89d22e4c0f64afb95f623d25a5c68316ee133a5a4cb7706dd2cce16488f8962b0acc3224ad18b0e1892567ce511387399c4e5498f9d2e1a02267c34d099d22be518842890bf05ac42f488f893e02340d747d39d4a1a243e948358e66283201bc03704ed01be4d6888e80af015c03743479ac235a43258b14868735842168a8f156621d20f9c9c1068e0d0a0f8c1f303e214e20cec19d1a75199e333860c8d5f0d544144015802600544c740e581ce1d2c4e140e181c2039441a46958022003c457439d8d2a0e7217ac2f507391a9e34a86a689830bd4353439589820e521b8c4c106e1182630486ae94bf182474849cb8c123a3a19cc33915a103060608ad08b4b36bc2d249619a8e2b3a46bc8b9139523265998b0690ef2584583449389262c1a022c0451601215e4648b008eef171c3bb481b81ee21da261c4c3160d1d1e170885687fb26c41fe47458e8a26c433d8730828319ac0a046559036235a0baca5f11ad00fe0ba803e8b1719542c5458f95fe1d1c2c787f1091d1f4e75c8eb50fa5026604c8276968f14f430e4b458102150a44bcaff0b22225a153c2a704fd1906042864080fb024c03e4b43947a289c565855a942f05ac50b487590ea162a5a0c1a103b5210e57f8ac90fe2210a59fc7f10f931ccc3e44b3b83aa00e40ed45e7958a179a59bcd950ca5206e40d8a5e86870d0c28e4b359d2e3a7a35fc66b035515de07a86be86bb15dc1ae4b3389360f0c1b74b318e56289a597c227043520b62c88ac9105a187c419872b147a289c33a88370a9516e62da85b904f12cae113821a8c47152c311854c96531ac475188f11d722c9e48a856d9e263c0c28b856c964b141c32546558ca2141432a450f8c56152c31686730a1e28f2591c58d09b52bae57f8ac90b221fec421c67d10852b4e7328ad290372c846ca480790362baa35ec6bd06d6201c649403f81a200fa590c5b31aed2c6e58d858a963f1c6c13e49e593ca2bfa58ec90b1e3517be29a85ee9637174432a43fd8e6a0ff258cce3116022c0c72285b715790d062978340962f39341864b1591ae14146ca4b0f9b5a1692586cd45159d0bfe17f830096170ca408e4b09938206ba0cec19d1a790c367318ad285ff0c3417f42f985f21caa1a1c34313812bf6322850684df09241374afb837206ca57cc6751462199c3c4860c95ef06b45a281ae95eb141c6b545d18a0e1932273c5d109cd2bce71d8e4c95e319345474aef91d638e475a8e4d1d3e2bb67318aeb95a63a2a3f5c7eb15a52ba63958a22956307e400282b891af35ac6ba88d71afe2ac2573cda906b92b862838d6b1afd01f603e860a95af2b5c5804adb90362b4a56bc30916520c1a2bcc5790b151f4e1c983b10adb1b0445287d30ad9126638886650da50ff633d866080b7016c05d83fc878b08ec1e284988cdf022429b4659817a08a42f2433d8cb20cf43378ad58b6e38ba249c4b30926122a55ec6570cdd1cde39a873704f11fde583834d08dd179e3fb85e6812f025c13d46dd8dba207a301c6770c052a9e488821e8aab0bf413e853d0aa92a962a2827c8cc71c4433186d693430914110821a8da31c5429686d0909734a442549658e92089c10a481b9c8a2c0c5808e310b6e206a425c6470bb6141a3f5ce45160638ec726884a8f4326842f3477183be07723b7c0ed01ee199c43141f99b1607e46c646bf8a961c6c29e86239722188a341cb07069a1e82028cabd0be500de01b80508af71dc43b78a1c89df)))) (q (q (ReplayFast.packedGroup 6 0x23647ae80c502c60cd410283db121e3a0c6498687194e21940cf8be1018235bc6b08bdb0412368458782271a2e21641a38ae71202002c347839d1c8a394435484f1109e0b8410085171e063c4c1138d171606176c4328ca719263ccc3fe84371a520d0c3f58e8b157e09742a584db0c06164c2c880c901a607622b0c2ad09af2afc48644879602112c21f8a8b05122b342b043db85c22f9219ac0b1052e128404882e114120224032866b04f6000c58086e3050e21c45f289eb085e1cac2ea816909b5058e250809105c21f9426b8a09011201940b481630cd609ec19a80030afa1cac1ed89eb17ca21c40008746818b02441bb829706f63a0c5828c930d0e329c432819f17c203046b78d6117b63914581800b0d1e176c4a4894105c214fc0988b611e661ff45808e311a5216dc4e28c13050e1a9c3568d1715fa3c0c43884f106ba0d1c28b843717ca10e44cb8e390b4a03142308465121e113c4e382b910e63c4c57f8d771d162844282857916321f4c756865d070a1f94584431f9366035c06c895712a214ac1b285cb072225441cd894912ae236434380c10016032c64980d5194e21940cf8be11ade1a3c1118d6117b60e5c4d980d901ae175c2958973090e3a0c58285171e263d745838f031c8a02444a084a1133a0ddc14b80a1121e237c438806d141206b411382091a2e368442c8b0f068e0e7457389011ca21aa442784f101a60b847998865194e324c1138d1710b21f942ed8b011c6238e415c8e8b0c0610ec176831f064a150441d8b610cba1f4c58c881d15651afe5838abf0ac518063f1860086cf0a5c1b386bf13cd197675689230a16207c2a5852d182d180e1138d171606119c4988d29070a0d0c7568b190fa5121e7418b0501b2035c2eb89730a2e26cc789852b1eba2c1c7818e451606176c06580d510ca329c64980911e662c0471885b70d4e1ab42788365094226741bb80a111be21c40368849141206b4233846508b6089c10480d31a52345c6d0891106860d7458783851c761fac58c89011d5a28445b54365960e2afc2b142239606255c4a089510b9615ac2b8822306ca26cc06587df01ae03644ab894112a2172c09585f10bae14ac3148b070cd2232c5518a4f149213742b143659366032c3ef80d701b2175c2958b070cd22a8c24381ff13d22a1c40d872b103e152c296853d182d088e58287df01ae0e6c1c882e10c061f7c170800103fe088c46f8b0106ca06145f28439089619a44a389ea8c071ed4301812b16021dec21f8439182a21c2301c0d701b20e6c4a882790f6a0a2c46f8b0508221f7c170872d160e19743018aff10ee0fac1f38679069209741568735144210dc21f80af16a207aa60bc15d0aad30561438acd0e45251e4a3842e890f26cc2958b071376121a609cb05052a14225b0c62702d21882336c7e50faa086232dc66d0cb62d82228c45112cd30463f28860981f0a5c1bb4c0d8972234a3e6cead11c21f32605c66510c5302639781ea8b87089c022898a8a9f14fc2e1854e980f2c14147811d01660df2602c0650a6d300e143837698032c141d5808306ed2ffe22988ac8fdb1fb430f4bfd960a127c1a6837697f71f5434c884497f31a644bd472f8cd22a8c3974a6194c22bfa4a2cb0715ca219e45c8945179e219a5fbcaa30bd92e2625b8b8897eb05f4200843c8e4f112c1f68726925b24b413b45438106150a5f9c669154627b25f8c83b0bf52a36580844b15192fbe1658b0295ef022c57b4bed9d4a1adc47886c10d8e0d8c27785831e563c6c452891517d72cd475d4be98cbe0f625f3c2270a3d2f9622a843897c71284551836e97c3176c5864bdf8d3a10e21a0c3ff08020d0257ecd291a2e176c57e49798452127c4bc4bdd893e0222493c91f124e2c4a173c469148d0a9658387391582100a14ec2e71d0505161cc8ae68283050414e82a50289245e1c6854892270de41bb80b104f6006402580749143266c2054349850e2c021a2c7e5035d07ce0f081e303e60d141a4827a8dc72c04229801900361b8a049c23712f1019e3348916809f013c033407b812601ea43ecaa3117221f239ac46908c219e450e465584ee10540bd46038e6a180a0bdc17b12250de658288a106f1019e5828067114219525edcd6910de3614408465580ce013c1bc439986d61a1c6988b0d1ad60e6432a835c96533c0c5944bd9875602fa223c44708752f5e22e843a964310b459048759aee21d25b5ce8d0fa50c76581831d16d60c8a3e5c69909921f2a3e9c9cb0d661f4a5eac00d0786021430542d993360b625e9c47f03b121ee583874910f5283e5838abf141d220e4418b008b0b2b042c28784971f069c34944bb89762e3a578c22910b50e066b08aff1aee14141c04ab39ac22bfc6bb850515e10d761b586871a622c343228507068e3584216835d1566194a420c45310812f461f384b915fe16445d14bc990e219625e3c5c70f912f160c0843a97871fd43bf40ab8156045a09cc1390a2501f603e8276815702ac26c407d915201f22e9c3d1096e174a055c0ab0bf52f0611e87bc8f931fcc3e44bbd93362e8a5ddcb07157e158a150c4ad05412ee63f9874913052ede2a588e49767164c5c04baf89e21ac25d5c445065a167a5d4caff096607940ec42558026005c12a4ba7875e0f8405f41f186520cbc0f84ba39066) (q (ReplayFast.packedGroup 6 0x174e12784650ba5122e565848a82f7031c01e817a901b164456488a0901716444cd87f30b8e187a3f5c8b90c05184611986108fc7178c00183248fa72b2c56183b0891f2bfc2478589159219f4406880504fa1cac41b8a288d5f2bfc56486ae8f9b02345ee47af88020f822d3cb0108a6011c2d342bd8a7e0af23a3caff08e62b0c46847358b2616440eb4729957e240a36cc3a7114d1afe7818ea50d6e2fac593465d981609f230dc0d511f1180e55f823f1762173a10ec22904391806475898f1d6d17fe5838b4909110de649383788bfb1a7c36745e787f610da2e1cb0105a6261a2d1c5350bed15fe282880b15fd15f62d7899b09b5158658082cb1521154e5f385c286730ce469d80c10586345c5ab8d3c8a872c841ae44ed85922e9a275c3f718190e666038b0086e70dcc1cc417b802205ea0a2c37302891216583834d090913763ea8c10899f0b2c5d5424984922bfa243c5ad178511c62678b0688572d2c58343f194ba179a1f3c7f310690ec658384ed09090e6e46d8afe87230d4c2a1438185c22fc203dc0b900f50d9e16f861a864b1f34755423f929a2c1a116c8c70f5d088e2bf827882cf1cac13e8837112903160b380c5047e2c02062c39b01ae0364111822d02ce005c06580c50b960b84496883b1282239431486270e5614ac5828325135a234c1f38894864b14ac4c8422d8446059c1cb82e1045908fe1438b04845b035c06c852b1606118411f82ab0fb60c941768b008447059c1cd839705c208b41118973087e2c0c41482ab064a0bb45804223819608b40b380c50b960e6c1cb83911282239458083670c52189c3958b07135a255c4a882e1157e158c44a84a1107620dc0318b0304460c9218fc44b00550a86225843e848308ac150422d845a119c581422d8196059c06285cb01ae03641cd8397072208b417083ef1606121a116cb0312a2255c4a088e5160e2c1423882410c52189c39589ad08d218b44a482e108c20c7c116842b06120c5c1c04367850e2c1219ac3b11d6e3a0c340431f850e2c02116c001055a15841348abf0012240c264858d0bfe17f43da83d682cf035c06c822d02ce12844ab8951135a0c7c24f8b04863f2afc2b1422d960e14ac3418b0483071f545fc416781ae21c4170816712e610dc2308b0282cf172c06c80d701aa032c6498941018a219446f84eb073624bc18f857d030634a42ed88d90d0e329c0cf8be10182002c6b7868f0c8e141c6b58d850b462c0c4388f3312ae25244a8839707220b840b383f1090d059e065847101aa239431486270e5626b42ed8ca71a523d741708367045a09441208a69112a189c1c085410c32059c41b84dc845b324c43286470a0e08b423984a5137636841a38b0f073a0cd226ec7b5103e0f5a120c6290c4e1cac4d6862d0ac6224455d8ab509ba132452d8a490536218c120898888e3293c54d860087030e0444a831b106e19cc2a543359aee3c0c7228b031926219432385070a0a08b425289bb1b422cbc6b08ab315ce345c71d87eb12020cf45088e5314be38c446e8e8d0d521b6475286091d761adc1c983350ad90d9e0ff820b112229a444a422d825608b4238821a8307032c4a080c50b962394314862711be035c43883670e5603641cd892f135a25441cb839105c22c0c0c1846700da21245f98abf112a20ec5f8815d00b2180c14b825906fe152c14985528c07243c12e854a8afb172c1cd80c50196036406b84eb063e2504472892f12ae254457f8bb5135a158c54a8a9b0c4e18a433e88b514b62974417431f925e21c4170852b14ea2a0c5f284391282239431386291292254418f844b160113ae46f80d710e2250406285cb0196239406c839b05c213ac295843906de12341f3857d0c06112c580460385c210dc2348be50c4e18a445a89ad0e5619fc513860f0cd627ac11c86730a9513ae4a8895709d62c1c5e783810b9d15f62808b0289d713ac5834381957e2c1a1b3ca1316050d966018b04869326b44a64345870a245a19ac3b11d6e3a5c1c0431f90c61cac55f866511220bae0af827c856f2b241754223937e152a102c2930bc5080654d8a34838f1994178416993ea240a0b2c12f0949058e419827c82bb2c0c1918b2d0649034e4388436818b0c7c1118b0301aa035c065839b0722172c06280d3160a1e944d6895112ae02444a4894105c2057458287a5135a25444ab809112920b8429f81310d7e2d845808bfd093e27141bc8297050e2244438872b17ca21143f2836682bb0574582809117ca21c41b2834917f905760b18a2f1462152c1b284db17fa127c0b4837b0e56207c1b3852d0a7a155c3f2815c82c72c14048889113da0a5c0ff837702ca1ca2062c31f0736058c1c8809109420e6c1bb829706f602c4582831f04462544062836f14d629d458180d50196035c4a4894105c2172c0698b01050e21c44cb83db0a02243c0e3809104ba152c26d816904fa000c296851d068a17c20e3caff056e1fec33e81690e36071a0b1cb05135a1e92069c39b01ae03641c882e1090d03161c88091073603146098b00818b172c1c8839b11b2032c06b80d504460c7c2508f5d018a02441bd837701620a5c582836f160625241708163066a08140698461086d034e1c8809109420e6c1bb8297063e172c4a480cb01ae0354581822312a20dbc582837b0162) (ReplayFast.packedGroup 6 0x2c1c20083ff0a5e324c1b586871a622f845ed88f3194e219442583470b4a0e742e4802f0f7615dc01288df1366009c7228b030f861e042828ae315ba3b047af8f3301422b2455c8d770c9a194c4808e510d52213c053882f14b6058456385e31d2e2ca41868e4d11dd029e2be88f71d2e3ab456d8b28814301c4583840107fe23cc2e4802f0f7615dc4cd87a70e5626cc0138b030f661f143e18211112a20e441b827d0ce62b1c4ca80a1160e100429f86e704f20a142c68581014e15f42ea843b10d6114c58040a1903e0f5a038cae5005f2c0401389b30b9200bc06c80d701aa14ac1fd402f81c2358469483391ada23643438d3117c22f6c76080271e661a3434789b3004a172471886a7029e038446c8ec1004e3ccc4d980250b92082445c863b005e172431d8abf004e26cc108867f11fe05940708d610d1a34a419c8d6d0d1e23643438d3117c22f6c71886a71366009c33f8b030b6e391435680710b9218ec45c8abf1d823ccc012820901a20334479852b01423d745078867047e2c1474187b70f7e1eb457f8d7709422a5454d84f10a0a29e42d288731ca2399c4e586bf1d160ae471c86530c9a2bf42298a4517ce154c2348995005a04743868a2b060a1b640fa83e882cb1fd44cd8577169e1e9c234827d148a10ec22a8182805f059423f8867160a2bfc017899b0db10596107816501a203342958867020207520b2c5c90c762afc01380e11366084410782090fea266c0b28479160a15dc3d3872b112a20ec41c8837160609f41498673131226540168a4508760b0422a85bf0faa25ea0b2c99b12da2afc507886703aa164c0b2414f960e3d7c1ff84010a5e23cc6498e83194e21943fa884b068e16944398b031c8a16dc16586ad1ca211046538865109635841f3899b10ca329c694859109d212ac2348d3d148a053a220c4f11cce38e44e5892687f71fd42bb8b07157e283c4cd88b907e21e9c11f872b112a20e441b84a504fa14fc56387ab14b608021f3caff1aee1414554414f9a2e0d72017c5051ac21a3469483391ada1a3c3438d3117c22f6c71886a7160616dc72286ad11723d74433823f160a3a0c6bb84a109e229e42d288731ca2399c4e586bf1d160ae471c86530c9a2bf42298be707cd009e1078419083e107420d83f707f60fe45838ae510ce053c01781db03aa2c041ef827700722c0c01389aa87cf154c016811c842f27bc5d089ea82b738e422040e19602172407087c30f6e1cec39e873f160e10041ff88df11e6083c4d9873315fe0fdc4cd87a7004a15dc3958b0307e2056c1658a4508d228f4563821704fa25bc4bf8837112a2d0c55c854f0c3e29443158821137d056e07087331aee2bfc39f8f5f160e1eb43df87b70f8626cc0128f030422172468b82c30182002c1fb840107fe3c4c46f88f30a5e145c7608ca719263a0c46c886513362df442c87a71ade0f9c347886f0b4a0e7479985f1133619a439d861d14a2233c4ae8b0303fe0af40ad45f19a52176c3288901160639145808e310b6e394471c86ad1cce0ae42f8415b93d6056c395461d8cd2217458182bd88ce21220a3c52b138d03864d980250422083c2e487d112e626744e383f708020ffc479898701c21f140a388b703f9051e4c386a30f8a266c4ae813116021ee43d387d104f220e40ff814713361e9c23484e915fe15dc5a7872b0dde2d0c30c41478876291422a8669121e27ac517872b0c4614b40a386cc81c3271c20083ff11e6261c1fb89730fa226cc01282110b922824268862d160210041ff88f3130e266c1fb899d12e61f4410885c90fea283449e893f0c3a266c3d389b308d215dc563827d0b5e266c1d480e1057a09e230ec43b148a11543bd85dd0cd2187436f86d49413198450887bb141211a45a74a0993361e9c21d8455142628245804a1384f22c04522877b0a5a19a439589eb10420bec13e4a118fea2832504c43b0a4e1dea4e3c9b3141d18b64c3899d09a22e9410bc67f08020ffc29787d10b9223cc3be83f71366085c41c883704f21fd456389c6842f085c4ec872a842f10041ff88f313360fdc4d980250422083c2e482091446289c57f8acb158a2ae45a1802f0a560a04467827912c6085c3dd8add03fe187c315862d137d27663fa8576938f14fc31149bf8cd21d8a4d2c72b1441194632885050ca526764d980d901ae14ac507498f8b822c024b9cb0105962c0a493c6bf08830ae47454025888200941f68b0690f307842074033924e3ab2016c329065e262a012c5c9004a00cc06b802d15ca22e44cd896316021c0460940258882009406c85d687cf0d1c0ba83e71aed17c652f8e8b09e22fb20b2c98102ca1862012c8b915ca11042e4899b12da258c17087010bae009443c8b04827b04f44ec40a7814e00a413b4441960225cc1658b02877f112c2338440860b0c241df830480a3168c0284305860a14d42cf85f093132bfc3a48896930f15ac2c0497392e6112c5804973842210e24a6c297052a27ba4a3c69d086d250e58084530596011248bc297052a1cac4d689e889f70b2c27d490d851e0c1a228c3c108a123e6010802316060b2c1dc82a908c226f20bcc17905ae209a46ec2d31169236e0c08a12916b112c5ba48a7960e26b44a148a194aa269230dc3c7074e186a41ac53b0e151c262c6818b0e1120a629e871507ad))) (q (ReplayFast.packedGroup 6 0x4c652a8332825704ac09886d286d322f4582849f091106ce0658ec08363212c326407395fe006c0f08a6100e606c41b481b28d5320e45364205840a0c9222cc52710d500ce0198eaa846308c422c84968ce32c141a9871c8cb71aa47228e508ca72b245ac82b88c77018423385fa85a30dac322426d93ca2b9a134cd311619098e1e98b0281cf09b413182691625038e583834d0911037e06f80e301ce1d3c32d427f85a209fa316c9b307ee2252311c469128d187604681af111e28ca305c9ad141d180e3f887748bfb2c0416b88568be3020c30545e182ee03544b2899f15fd138e2a584e28bbb090c1278b108bab1d2410d45c988d229122dfc22904310c7e18f8b008b071c542ab45799b0636622b6c7ef10022c4a2adc67113710c863fd832089fb3584282857887bf2c04061852f07be0a1c3bc44d991021472265c3bd160913162508aab06ed0be61658a44847f119c1658a4284230b2c52242098776259a0bac66b113e2f3c4f540278e560be45a34025804a009c1088b01087a119c581415b95ca25b2014c5870c3e0644482402582b634a419c823f1aee2bfc0148027004a082405e80d519260dac3438d3117c235bc437817501c22c120bacb011d823d7c7418b031d2e34a419c800b06d61a1c6988be11ade1a3c7998f03138a16dc5fd8afd1c62178c0ba86a70b4a21cc35584f10d6223c42b689151d723a8c4e58e671c8a3942104c02704222c0421e820908c22c0a104c211004e2c042e487f50aee056c583823f15fe00a458283b11596266c3d3827d0e5620dc1048895037e19fc4d7872d05022c0c28889c508aa1f5429385fd0cd6183c4c843fb87f62c120adcb0115ca13140ad8027042210f42308b0282b7009c2e4863b13f2324c3fa8abf135a00a45fd815b01aa266c3d384ca82b734a419c80270b9218ec4fc85db1a2e0b0c6988b0d1ade08fc4378d7706d62bf40ba85a515fe002c347839d0fea1dfc39f85051ac21934329802500522fec2f18f331c623b0428b8f131e063a0c74b815a89972a6413e44c5804e1724108843d08d200a406580bd098a118458144c5933622e43fa8699135a2afc41484c5157e26b44cd88b912da1fd4097816d04ba09f2262c4c5107210a451344c59172266c2528be90e1209e2255c383051e0dd2236c603160d056e72289011ca21aa442784f113963a8c35b88f10d823ae448a88a51e363cac2c184f906e2139c2b98f271e2e3c1c4758eb502b63a7a220cb010a3e114c3718b0b04f50fee45c88bd0f490a0e4738afe847f2c14141823f0f01058e2c887f302c50a0e14185c915ca16f21f3c7f30b222ef21b2c46106c90db62c8899b04790a0e013828307622c1c108867d04122c021b2c2dd086d0a0e013823f005208442e48b0305061fc433e87d31602271421e869917f611a43bf827d0e1a132c56e8ae30b121c5c3c287a5098a1e6c45e871308110ae613e87bd0b121e12141c5110f222da458041639016266c0c68162841328bc41b8209140d08fe11f8b04849319ac09b86ce847f1d243e18027042217243e987a50d0622f4581823f1336257211fc749160e0b8421b87910a0211a437c41c595fe1fcc2c881c4841311a421e41bf91762e120b0c7f31049038658384b9076100be14182a680532c0c01382111602144422a84530305009e5828027042200bc0df8abf15961c840148b0308ce10ec22a80e1148a2c02070c7d517f1009e0b080270b9226cc01783f7133608243d380e10aee1c0c37f872b147908262e487b70f762f0a070c02f1606009c1fb81bf1592083c56585190fc62b1455c85c913660584104899b0f56186431185930ab600145178a9f1d2e28f403a80e115ba296c41740e19c8a2c0c0708d6102c2329c1598687004e0ffc200852f192621940cf8be11ad20fdc0df8ac91aee35fc55f8f5f018235b45ed88df1d82009428b8f130d1a1a3c7998f03160a3a0c718894306da345c42c41c1904209e20dfcb03005e119c0b080271336172411f83f7136608443fa87a70f561864314858d0e5609243e187c50f660ae40df8a2110722c041658a450876115427e81c08573152c41b88948493083c01785c9042200944d98161004e0fdc1ff840111be14bc104899b047e2dec07087f50c32164c43c8e4508ce21946498ec10a2e3c4c6538d611e062c1474182b90cfe156c0ee824908fe078c7af82a31d2e0acc343819f17c235a46bb8d7f018235b45ed868d0d1e3ccc5808e310596291421d8d17171221641a3836c8573266c3d387ab0c521cac30c858d11fe2884311883911f6258c4ae8b010bc217741708a450876115415c41c193ba07220dfc1bf03822c041658a450876115417843479d560e1475642b98d3e1994367423f8fea00bc37f85c902c2009c4cd87a713660fdc47f823f136600bc01383f714621c0c512423f8aee09f2104c99b15fe1fcc5bd87031059009e5838ae5004d07d638186ff1479009e2e481611366009c1fd41658a9615f20b0c02f01c226cc107820901a203342958b0715ca219c45c823f15fe2c142508b01160618ec0b08aff020221e20b0c02d020e13620a7c38307c5047623682c4809f2c14032808b009e02da053c32912190286582808d093e0d92038c3f911e500be4d9802f0f8601c433c873080e303846b0868d1a520ce46b6868f00e2) (q (ReplayFast.packedGroup 6 0x4c007817308991b7e71c86de8b2f38ec2cb49cb84a21fcc10949c7872221c225ecac10979029e0538b00812f2bfc04b8a60937f2c042db8b0285470a8c58149b9822617ea2e8c5db162a17424dbc1e315ed26be3eb8e451c9926ae40f870e8e5329842c9872882b7171c0ad417b82f609da2f7cb0108962a3445687010bdd043e5808329021d26a6234843e934f05dc113821e933f0b742338b9292c31fd434c85548dfb1f943e782148c6f09443fa821287cb061c02a42a187ca118416582a08c6b19a45578a4f134d050631a86fd0c6d04c60988b00808309ec021804102810dae1b58b0d12c226a4168499d89422a8c24444b9959612e45134989896612dc29c4825958220924b9cb2514721aac4b3c50510e9259665388650c8d24f65868197056524ae4f989fb0e190a6e52d8a490535221e5818887135a26cc49582cb160124ae5838b03109e10dc0c288fb1609249e4cd8b809243009410f490d8786227a482cb0f0e612406328886e853f0a7c492892104f9227e25c889e91eb0b442e8488788c22c0a43cc7750c1921d66ba85d08ecb114c3b2487395fe35dc28288599afe2dca159c2b3161a25844d48b14902300fc35f47eb9a2e176c58b40ab8d1a02aa0a3c64d0ca21a3c4378146833f00fc0cf47d79cd2272a39dce6914bd182673486088cb7240432d47259202394a38fc8730cb51b7e4398e528b4b365c2d246ab9b2e2b9a351cd831b350ce619c8d6c8d0f0ce46b7400b8672002a060c0c11ad919460608d6e8c9b0304005464b90b2192a324c8591ad50dae1b586488c8b0dac34342b385661922320c45508d210fa1b9c3730ca1186e164861a8c171cec351436986d22c1a2a1c3730a8505f6572892a829305f40a440bf859202fa1a4c349160d180e3058b068b7b21e457f448b96162c02228cabf09150b3611d845082f70b340bd45078fd62c1a067c0cf0c810eee51b8b0684630eec11840df936e037a0dfc99b037d133e2678b00854b26b415240ab8d1e02aa216c22f0dbd0bd600a8e30828f2c3c17a40ab8d560bd201fc2b30d0d00ee57f8d770a0a15e200acb03007e005416180c10a0e005416180c10b7a005416180c10016191401f801505860304581803b0c062ddc35f842d1ade1a9c055864d1aea06140a383911609051e3bb8733028e264458246459ac235b434786a7018235846b6881117b516f657f8d770b7a14143538d991b0635bc5bb86be8a0f329c1598b7d085a35bc3538bdb154221bc6b08d6b10ea221c11487f30e66329c1598025059629046948afd0c8a0be43eb850708d21c9438f867d0ca5221e16180c1194e0acc5be842d0d4e35bc5ed8d610eee2c1a43acaff1aea16cc2bc481196ee1afa35ec59115920cda301c03f160e2b943e787330b8e180a087c2910b3d00fe00a82c301823684260842d10ea2df41598af1194d005658182cb160600ec00a86870182002c01f810f160608fc68b410f8d7e35bc34786a710de02ac5ed8d751ac21ddc0128d17021e2c122decd7715fe002c28286908a3f164c317857c885b002c6b7868e821f1c840bb81d110a102ae6b78d83102100fe00a86870182002c68b8da1098221d43478d6f0d7e08bc42f40158566329c01f810f160600ec01f8015160e345c2d782b3194e02f41178ae5008e2c0c3bb85bd1ac22bfc6bb85050d1a1a443538d991b0635b419c8d2900c2119c055851f160902ae58283bd011a03c407d80aa821f1af421640158566329c05e8d1713f214ac5ae810f002a2c1226fcb4504ed10b66d084c1017a21d412684de807f05dc68b403b859a221c47a88870d0e030400582cd085a00346d0817b007600fc69485411a62171c5f08d6f0d1e1a9c425886e91eb130434380c1001600343478d6f02f61afa443c2b3194e017434a48759aea2bfc00586910d1e16cc6b08d6c885b1a1c060800b001a345c5be8d6f0d1e1a9c550817b15fa35aa09dc42d027519061a7864090af2dc408b85d68df3004c5ea463b90d604fc1eb44ff8cf213fa25fc63b1605097e046849f110d047612f83d5023904ee5aa8874822f2c0414a8856812b25a43f14093812608dc09d827b022e1be203fc07f012a0d3c47a438f871e0dd2162c4bf058923ee58388f787861e920a4c1350292100430748ef8092011c367476b8ed62c1a475c5911336240a473c0bd1055236629f87f50f55230e4618b069177172c2dd8212913f127c440c3f70919195e5698e450cad219e0468088817f0ebc05f46ff8dfe2c12427c1870a011a8e3518a0c8f1f06043c7484b93360c82418cac91495142658280850a111af6060833905861a1c69486bd1a2d0efe1658181077d11362eb844c8e0f27d4383482d811a129a412c4730b9d17d641885f48f830e4429547b388ce2fd41e18b048f431f943e782188f370334320479995962afc1d8478587a603541a6839e8ef3115422987df0f811dd63cc81e715fd0c9e4d983e513d10aae155832683e707cc456471d85961f5a20fc41f03a9106620c871c8ed70fdc07047319c8a2c0c32d86ad15aa21ca38ec41d0bf51c263fa8ae3158a1c22223c45b088d1c2652e87a08a672bfc25c85328dff0ef405046f9808203c22abc53d0aad1b7e0bb82148dab1fec3b546bf9a52176c13446b78fbe1f546b08da10d572f6c587464d90de20446c186591ae9) (ReplayFast.packedGroup 6 0xecc36087b904e20dc217bce970c1109ce48d85a484e32a7457e87b28277150c09d8e3b05ed001e1388273000d160e075858488d714b42c142c588d6093c16241978c8a065c485493d902200fc49e44f99e5a13e2584cf2d17151a16795868495fb3cac5c54af59e123c5a392ce3b0e491ee679987b88d8f3ccc36345999e661662348cb6d0d211826304869089e313c434846b196da1ac2550c6090d6112de25b8aa08e772bd455046578cae1cea559c6571d190c361868e8c867b0cf458147718e662aca148c2910ee1275e28989d691570a4445541619592058253cc46114f108b63a1822c956f061443888f30df12a4e54a8ab715252be61a9879a90830fdc4204563960e2a5455b856295ef3a5c1584ae9800a298455f859304792b9e694837295b70b84169815a92cf00644b34ad38fbe19a42a28b01040a178c197897b0cc62954528466d8cda2112567cb070e722fda566c53f0641160e29e858285b70a1c16d405980b2134a0cfc19f121521061658840958339143084ab58a5a138a517c59303a921ee12c827c8a2b2c1c4d685148dcb20ec4de434b90f62c1a038c5e7042601c421b42db86960b6a2c1c6290dca160a1fac3f5145d1e264a98212854b2c1c55182a48ceb3a0c300458581fa1ce42c241618e661e2433a8160910319cc50e4239848e08e4281478b919e10ca1cdcaff0b121e2c1cd4491892212c44404ab3959219f43f882b88b0b19f43fd858489671ad448a4489892212cc2444a37892228da557c5b10b5a1f72300c6890c011ad659a86b495530094520479d9072277a3bac7750f392a7e57f87490f01179611380250bc92a464cd87a6950714045814a7988d22b1a508c3ff080221c441349738cca10ba413c8f30fb110563f287d50d250e2e479882a85b30f1c1d3839e85472c1414a82a2859308845084037882a00da0fdc8b915860b6205bc08b03f60e2c05b416b82d60b2402f80d9104d0bce6b08d1706d635a4179897289f7060427d49739ac2176c4b943bf87da0efa535caff1aee141447a8b368aaf122c2a943298c521c542ab42919602112c165829106520c22151c3a7054528be5178278827b1f9409e4a698d321a741094a5f8b0e136a1aac2dd06ae0d5406942df85be09ea517c839097928461158538941b391452c49e581aa279247acd2911e906c664981b092cf2bfc126801f00420a0c5a6809692cb324c4b241b1994e21940d845a596e6259c2d248f59a2e176c47a49fb88b209e22f3c1850bcd264e0c380d9042504f609e898a90b326b442c493b86a20d4c438487b935a21ea409cf091025142628b87d6836f03940db42a3960a0d3c28441b7836e09e204ac2a30129242e32286be914b1a1c437441f8836107a162c3d105892286277837090ff11145eb480d9336264a0cbc19706d505060a0880f15d505a64f981688cef22dc40641598cee233a094c12902b21b321a2ceab068a3ab2291c83d0a45209641d88ea88bb0604290438788ba2e4a1c1c383070e2c421c6ceab1d5a0e141c6822484eb1a04321400784ea18c40034197832e09a20cfc2b3032e067a3e0c4ef06e10e9678387c085630e9475b82b08c873ad432146e18dc23ca2361c90b0d85204e4858f1c8faf229436147c1914a3c7235acea51d751a4675186b48d1f3a8c75d468d8d1a1a42326c64d0d1d002e005868e8f7b1a3434746c79eba1b1a342cf5d0d0913be7ae84ee8f733d7c36347b39ebe13ba1afc09106bd1db65728b068d6726cc4fd46a98d5209e2305c9f51419013e4128b06806b00d4026804e8b6b112c450422d8b6a08b2226c44d16090f963fa860a86d322e41b442cf86960b3a16fc2df07c9192e25b864a8c931a743b646118fae2c0a25bc36b0c9107ae0408536833f067c586417b89e21aca0a0cb01160608fc0bd8181160612dc56487331602016c58283bd0cd21f3c1658467144a2c1c21e8a7109f61ecc4d987c10a5605040418611145e07ac33e87b9102624ea308ca1113d912de5128b0708ce2c145808aff0f820b2c21b417b96062c044cd8b050596119c5128b070f2221fc5fa83ff0aa205ec2c9835300f1047625b811c8bfb30242e044a996020a542fe444988aa27aa1e0c44909520f0430845858f7a1612099c401026511d660085d6811f023c23a449d9d061272528c53511590a8e6c687751b15099600c801b0545028e051826494972be413e4831848e20c20a0caff0e6616243c58140946f12cc2464567919e159c13c4a358cae3a2a49ecd31127928ce27b827894531cfc58349dd9aee277457f47c180b61f02513c24b004a087a512c73f15ca21f22d9c8730b662dca43fc7d116062c0423382f903020b2c53886690dd221fa439caf510e5288e29a877a94433a0c4e14a13861a1cea508c2170942303a167c2cf0e45244e045891289372c141de808309351f5e5b187d6941f3aac1c68eac935f38e44d749dd95ea277248dcaf51649241e48d8906941b27cc214485983122cc22b9cd6910b1050e0a18572935f1c944d749b18b6e2b3a290c3f70a4115ce09f85f689cf139c79985728cc326c4330449b960a0a5424d8376941300946d04a0797fe2c024fdc3f715d127961a683a71665213657f8d770a0a2c6a3ebc9c3109a1f5a46ac50511a927766bf87c78a0a28e2226c08d0f8d0f761ee8afe82e7))))) (q (q (q (ReplayFast.packedGroup 6 0x704188859e8383274c144827e82cb1154180415990262bd43628b090b320dc459084e6823705943fa85c7160a2c1c58081c1141e0fdc57f87331606046c0f6859107621f4c0ac83cc83832c1c0b28b01160a2c0c2688025077a1a643e78669040e266c17c824513660fb423781c106a60aec1848593159627cc2a8899d13d21b9c2e082970ac221aa0e0c469160e0ffc1f689b3133605040b286990fea20a458086690f9e13442e3852b10e20a0434a8849119e150417d860b0aa205b44f5858d038209f2237cb07048a0fb478181410bb6081c65388111a5226645808165160a2c0c17c8d17162a1cec3fa869910523a5c2db82f51d8215942d985e310e638c438f8e4514b21ac424e8162848b2c045838165160a2c0c16584d1040e0be42e387f50d32266c3e780250f320c2423789a90c821dec12286e70bbe1eaa237cb0116062c14165846f1e0605040b286990fea20a42b285e31a52081c6538b01160e2c1458182f91a2e2c542ed881113321cec3cc816110e63a5c2db82f51d8239143988e3114b21ac40b187ff13863a0a184c2850576164c2a788cf17050be601283bd045e011c4e282f90612011c1658695062e281a184c52b01060c2415d4207960a2bac5808b030c76194a0b0c7090d321fd441487cf0e66058435e85910ee216cc5e387870f1a20dc52d8add120e2c4a08dcb07058e02f41de83f70596118434c83330a02034c05783b1089e11143e78669040e020c47784b50962046c0784653960e0e442958bc9002e26422d9c6990e661fc42ad85b28c77017434a446f960e0fb448c846f06a221c22e8cd170ba116ce33e86528a3f09f440f863a895322644d443098a3e03c2119cd7715fe2d243e340578232015a0b2ce31160200540a08b0704660ffc2008b0502ca2bfc1848ca7102234a44cc886f0a5e10b42ed8d17162a35dc5a485b30e3e36844ee86df07ee0fb428b8f131e063b0458185b715c2391440c4165960e08cc1fb867d160a0ffc20089b30ab62bac1848ac911fe16440b24309938e209a119cb01160e2c145a68aff07622c0c1198ca70b6e0b2c5078f130282176c71880151b423b0469489c51a2e0b0c35f868710de2c3c38f85170612112c2548919030a2322184cf03162a277436f8ae11c8a2062119c2cb077a02f41c8824d10b61e0c3ec87a10466262434e8871050e0c2418380490ef5015e021832f00ad2d4612887a0969b2c1457583b103a223140c3818511f52d1e6bb8b4715fd2d2e28b8afc968f2d1c5a444438a7a110a596cb1510e90d8e1f88abd122a2acc54e8afd0cea0d8a570ca1307e22cb24a9c90b1a52191c4a94abb9d2e19e2212c9bb0849283e58383f701c1254e2ed8ae086c720542cc8f2709ce0d8a492cb07093e17fa138ca391575058e789851704e105664cd8aff02c62b340ac48979d0619e2329c8050ca520ce57f858912a6084a259c597161a0bdc25947a995860db2386c6a70cf1056657f889702b20db2259c4b30d091c1e414827c8cf31c7c38343ef933615542c384f3081624740c889250992136c386867910790d1e1a38a0f0bb905ce11781770f5205cc10a83ef0a5d1dce39c8251049a19dc35e8591133620f44198772969320446948d170bb62c545704b4795e2329a5a1c9150d0b23c43424aef8d1e2bba32bc5970cad2cd65838aa30a292b3e5838ac3159d1dce56187731781199e3398a310e22199a2f2c1770bca2ca2599c8f300612486113817712420d82330c6790cc125d64ba896c87eb192434d83f4966320e41754aef96ca2bba597c2510aed230617b88c08cbb2c5c217852d0cb923064788aed09661a122f6cb070e8623042f6483581d6207c41a4a4b8b5e266c564867d10961fec58b8b4f11fe14f43738a4a8e0f2ebc4d7870690f72fec422869d104d050e314856b0b1a050a2adca310ab517f639587df16020b2c55189ad0bfa224453c887a965b0bdc13849c98a2e1a124b8c3ed1231150e4328c93194e150c5768e4510310fae28b8b011e261b043dc83710f662bf454e8f0305ce2724563435587ee0fac2308354826f04dc4b84b29844e05dc3494b2790e208524ebc51d13ad2bbe1c98685953a1f5c34248a189e23a7c3ff88f111da2d943e0c3a50f811a1657e868511411f0628b87c092671f444994abb87662bbc5924009957600223e0c6c30f812c9658e86c50d8e0dc4277851715f91f063638afd0f812c8628b8f269543296c4174937936626b43d2493590521caa383c7ff04e1184e58089f917be21122faca9d15f915362d78b0105961f7c07680f50a5a1c5423586290a7a17d43bc830512fe25bc14b806711222924516856d0a9a0f5c3838935126e184c3da496b8a5a25aa005c3390015065e0cb8686933324f4343438796020b4c222838692d718a42fb487592361f1c43a86aa8c130b24016430d9d2e0c321f8c6b50c110c3618686b51d3e0cd214ec5db05390ca62968328867f26641f842eb83120baa19dc62908d60c120f4caa10d62206419d833f03d228e22acc7df09aa15644b58278963713c44d785db13b92c5e3138a5e961b165c51a4b0b8b5e2eda486ce45103115962b28b8705f9213e08187d88cdb213c2f3890c8bfb10fc4a380af0bf91886128866c8c133a0c5764143828618822c2c7fb0b5e203454881c7903e071c13e4271922a) (q (ReplayFast.packedGroup 6 0x32c3c18135160a001c58180cb030a0b740c382d907a20f2c1e389ad11722afc0a08aff00520ebc12e869d15461e0c4cd84111d0601a4090812b0a5611e4142808305760dec6008593052e102420589031036224413c89f513fe20d42854069828234a457f8007019610b468b82c30bb609a458183af1d2e38c46d08147114a2c3c65382330cb62c5458d86df0b6e270c0c282dd030e0b641e88f03135a22e455f80290d3a3c4c5518517082217b41a4895700d2001c55188b90692256c4d68abf15fe032c2168b030052097434e899b08aa01b2034c22f15da01a474f832d065e2bbc1c68205043209444144135889606140c383af05ba032c58283c1052a2a341e382d9099e0cac18983d1162210fc2518474825710fc51b845b044a125c5884121886228dc2a440698b3e0c0c14b80490b8a1aa2014c029000e2a8c0a08069160900a60038abf135a2a8c4cd82dd1172032c28088530c6e0d242e0895b15b22b7c5008029004d01a606581870d3a0b7423085e7157e266c45c8069078e0b6c1a4887112b62b642f885930812240c26d8a151436099c0c884070a19046e1e38bd880db19a43ef8b170a8a071a034c2c505ba032c1a687db0f0612445bc883e807b02d4588400782362894575811b157e22e40038b01160a01b458182cb028226b401e80bd0c760e443ec885b0a561a740c288710fca0f0c14382c7055a225454b8a311336240c0c486150a3d00f608d8173154601b455f8007082222e45808b050cd22c0c165899b007a11542da876f00d205cc08d8007135a2c14581806d007a11543978b01154617044cd8abf0282104445c8669050a030c15d8593081613cc4818169107a1ed413c8a0113fe136c090853f0e16064436e4069825601a44388773118901a64388069001e25f2034cb051602001c581806d02e600f4227844510e2231412782430596046c55186690b6a0a5c1de852b04ee05fc23d84810b2a063c59c808d06ea0e0c28e81b500d204d45ce81d6831f08a410a412b852e00041ff89d3055a06fc17587b504f21c540958522824300244cd89ad15462afc20888b910520fbc2aa88590fc22b642c38839085e0484212403d96020b2c1de803d023626b445c8abf16020b2c3ed825d13362a8c208828501860aec2c9840b107a1ed426d82450a9500f601e83ff050e274c391843f0622167a01ec871007905fe580811b154626b41de803d0b8228b451586690b6a0a5c222844f08aa0b2c0698997146e00241db8b11060e0a640248405085d00f658082cb087610e4295803d0d2a0c5c181417380da2c145808b0305960fb448c8187030a0f0c523849b07da2c0443881c080db0a9457f8af100da3c4c58082f51b42050469480071a2e0b0c2ed8269114a2c3c65382330cb6145c58185b71d8238c436f817f08963c0c117817282ff36840a08d29000e345c16185db04d222945878ca70466046c59a87431c621b7c4d6850715be2b640368abf153222e40c78f13160a2c0c58082f50cb6145c33482cb0b6e0ef4760822f02e63c0c14a88570352061c0a0869d1a52345c16185db04d222945878ca7046638c436f8b0105ea196c16585b7077a3b0414a85d7063e15840618e451032284c17b83f1122a05fc59281e90e2a20a45a8886a83531584061843b03521bf431b842f07de27443da8839113508be71882331c8a20620f4ce31194e08cc72288191d2e08144768e9f15da3a0a0c7c06d1e262c140038b031b4205046948d170586176c13488a5161e329c1198b0102360bd432d89ad0a2e19a42db8ec1157e141c54c8ad915be38c436f818f08963c0c0b98e451031063e6d08d291a2e0b0c2ed8269114a2c3c71886df157e22e47898517168e2bfc16585b71d8210fc5ef84a907de1fbc0c785b7077a0a541e084651d2e3b0471885610dbe019c722803303d2206450983f1122a05fc59288ed1d3e2bb4741418f9e0605cc722881880db2c0c0a08b01059611842f3822f07f214bc150811b135a19a455188b9157e266c0c784550b6a01b421885c10ede18dc4fb8a0108860baa0c7cb05000e2c045818da1028234a468b82c30bb609a44528b0f194e08cc08d89ad0a0e2cd41508adf1c621b7c56c8f0305ea196c2db83bd1d82063c50982f707e223c448a87c10472006400d888c8473050408d8da1000e10445518669160608bc55f8b011c620b2c429869d08c2179c1fc852f1172063c4cd823902822c0416588530d3a3a5c4cd811b157e22e42db8ec10816164c20f8e8304a22bb44148e9f04fd08e64dd883d0a7e08e412885be84732e540b683d7064e08e440f427f840a23b20c7cca70466063a117c46116020a8408d89ad15460b2c0a083330262251c03685c10ede27dc4fe8a010a1a22e44cd8715085107b62968778831f391440c417394260fc417b8b4280db26b450185c080cf292438b86d2800f05dc5808453160a2c0c0f68511042205cc216800704a22312003cb01023605040bb8453135a11a400485cb1546011c11783bd04fe01b40c786690e320bfc14b88910c6a019c5438a2d14561ae436586c91256155420180070c621d8c3ae896f0bf109fe58083bd07bd091658082cb02360504149881b0aca0a5c23489a90b3e10ec1ff840109060ee4438852f1045081e3fd855b0e0d07b60bb83411389070622582cb0512) (ReplayFast.packedGroup 6 0x2d4c413887b02d214d453481a116822b74234806710d6076433f87cb0e26164c359891d0811073e2328b01059624c416483b5060d06d659988fa8327061c218818511ed06460008b0105961f6c3ef8191087210ec1ff840108d229e40c98467000210041ff88f308d22c043ef8571036a2be429580310c4e16bc2d141b595fe19f42d988328327059c422887b0d2e1a6c57f867d119a28ca0c8c001093e061c0c283c3125e2be4575407996020fb44b8893b00f105c6582800116020b2c0af8a6f14fe2a0456c81710fb6104455f86690fbe06d40c987df02be19a420881b5157e000458082cb0fb6064407680f70ab629e42fe8aff08760ffc57c88708323000458082cb0fb610445408abf0cd2057c3ef81cf15b22b7c5728a7f157e2c041658af903821a740c885450399064658082cb0fb6061c0c288710a560f0c1438723055a064421f41cf95fe0e6c33e88cd11fe0fd4552419389aa16bc4cd8b170326266c2d784d50cd21f7c07a854d0cba060415e41938e56059c44a8673158e1c4441c864908b21c120b8c411157e19a43ef8b0108aa17042178a2b145a149c296872b0abe1e8c0c9817107d208b421341c188721f64068852a836b000424f8ad915be29fc55f8b0105960fb42258971116a1bac51d8613030e061453c83c3039a06d4042859d04ba1df413e41b596020b2c4b88185030e1bac45a844b07da2a2c49682ad03230c4444a84e10609057e00087df16020b2c4d98a7d160a19a43cc87a506a60d44069887108722f942178bcd0a6a149c39688cd15fe124c0148987037e16343ab88370afa054e333854a805315ac58084650cd2261c0df873d0ebe1d5c41b869313c6199c58582c9052e211a000cb07135a141c58381c1154626b455f8b01059622e459a8adf15b21d043ae87590eb600a40e082a515fe074459a8b07157e26b455185ed165209343ad87570eb21d7456c8adf117226b455f866702be1a743da895f171e22ec000883911e6054c44a84e10bee17cc29689390851057e333874115b22b7c45c89ad157e15140da85450cce22e455189ad157e13844f489ed053e29240af81910c7e18f425d415f84fa057c410871313f506d60e685f70be6149c49f89390d522cc44dd4029836a16bc4cd818108ce10ec538896b0b821dbc01484e1107215620e6c5b912aa252c41c82eb1111070658381d70b5e22e44cd8b1709aa2c0451d82a108962afc16587df067607044ea86490f6a097441c888104f907060eb85af160e22e44cd8b17160228ec16587df08960a8419d8abf039a073c0eb8b01089626cc25485650381073612e81cd04f9075e58388b903ae26b423641d7960e073c5808a3b0542112c55f82cb15be2b6459a8a7b0eba1ce43ac8a9915fe09340eb8a6917be033453241d78b5e014428786070c4e18145d289aa83a32c1c39f8b34839f13ec58041cd966a1d5c33341c1960228ec22582a10b5e266c58b8b0105961f7c19d827d160e2afc4d68a98836b2c1c45c8b05157e2cd44d6875d0eb21d5c3ad83bb15be2b643338aa3135a16bc4cd8b1709aa2afc58082cb0a9a232c48b872b14aa2924028829f105d04ae7818817025506a639289c30b2e2c3409ac2f70d6a04d20c7ce450c2105fe2328b9e82e734a42e840bf935e20643ff8aed122a3a7c05f4169887a10ec16b852a817f23b405f41618802151a0a0cae3067d02fe1d98b1d0d8602fa09ac8f1122a04ae3608a9d017f1ee405f4129963a04a2090c599024104a657e88150b323c9c090c4e706e102fe57e87b306e1020e72286ac80673a5c7818e8315ee205458484f906e2139c79386e111d200cc1d0406d95e62c3456a8aec80d3171c1f3402988520bac4f84007800e156c014400780da2c1c034800680f30e545834007800e2c0c16e802902822c0405f863b09da1ebc0c28365132e16cc4bb406980da2c1c014800716060b740a08aeb06aa01a44c2812080d32c1400380cb00da2c1c0a080830dfa19a45758b0306aa174c01485910ff62b2433e82dd07560d34034839f1336058433b83cb042608540e881cf044a121403c845b136621dc53888ff050204a439b82b8824316cc2e48b00810700a40a087fb0d3a0ff441487fb1592266c33b883d159a1e2a036c06d0052160c45c8ac9135a097413e8141000e032c45c802915d61fec41484110d321a743b9821280db05040148007160622e403686eb160101b62c182dd110e2b3c3ed850108aa1a74397820680532c04014808300da2c0c57f8a7305f22c12041cb0516020504014800707562c0c16e806d0fea2bfc3e7869901060a4c5fc87110aca198c22a8641061e01241ff8a71026a14a2041cb03000e0504014806d15fe0eac16e87850196171c34c87f510520d3441f89a301061fdc26883550d0626cc0958121094226745658309125e0a0446787f50d3220a40958121133a2b2c26887cf02d220a43058173136604844ce8acb04ba2c5c28f41738c1611a4334879917c610fc2da85c1140a0baa0b4c4b904ba20e41118960826b01fc438412b8f4e1caa090c891052e1132041c777005101b658387770053001c014897680d312245834029960a2bfc00380cb160600a45838187030a0f8458082dd075e0e7c1e585d30f060484095852b0be211c40e6840c80532bfc5788b01000e25dc57f8b03000e))) (q (ReplayFast.packedGroup 6 0x702028c001160219a43ef803105961cac0338abf135a2a8c43e89170b8227a43ae875700a21f6c12c815280cf00040148aeb049a05fc57c899b160219a43ef80310596019c4d9893707f6124c1a886d901a621c422d82130d262f94488810701e60b2421783e30a6a0d6c0e74067800200a4575876b15f2093458082cb00ce084c34980d102020684295894f0f32265421b40fd80022c0433487df00520b2c422852d0e2a1a7434b86cd03da14045f289d507fe10044138aff159223341fa819081eb266c58b8b0500022c0416580fd13361f7c0008b01059603b407a88450aee050c296869d0d361fbc40086ed0de61cb4271850109ca28f207ec0fd07da112c03c82a1135a057a07ecb0513362c5c07e8d2915d600a44328ca70bb6345c0008da116020b2c649872b023e162c6bb867d159223342ad8acd0e5a059c4ca866c823f266c58b872b0052368468b8865192619143f58651194e12dc5878e311d06176c58280fd1a5205144d786df1e0619341ce871f15d6000458086690fbe00c41658b0d0b2e1ad417b8393023e1cac0008b01160a19a401882cb0b6e0d345af8937113e059c3338b190ece1d5c18689e910fa0faa08fcec1023e2afc4d68aa3082225b426a85c113d207fc3da87db02d1047e3b5816281fb3c0c7188d1710ca324c32287eb0ca2329c25b864d00523684587839d14c6000458086690bb61f7c165846703021e4422e8a71087626cc525842f13ba14b4465872b131e3a5c3b38667023d00a6582802901fa03ac07b85bb026a06d43b885e515fd04d601480fd01d603dc3b88aff144a1dac74180291c62324c3228d1706d6194432680eb01ee03f43b8886f0d4e176c3e880250d3216ec0da800115fe2be409a800116020b2c23382550f2206041ff843b1446195209acd2905a221cc38f8b0113ca3b042f182cb0b6e289403c8f031d2e2ebc0b187ff141a270a014c029160901164e18aed026900a6580802908a616ec3e8803100020b2c38e81cd000200a4580871d08a616ec3e880310596074434e8bad13aa192421d8a790bca1efc0bc8b4f130e07f44cd872b04fa19fc3778839128612e4002804508ed074600085bb0fa200c40148b010e3a0b2c0128177044e29344fc85e50b92248429289b302f22b1c128875b0ebe1cac13e8167169e27a40028acb0cfe250c123851d06d21cd427941cd95fe210c2c7867d15922cfc39987f1126618e44ea8649107215ea022c51d0e6900a658280310d321f442dd8b3f15fe00040e68799008a2be458086690a8a0b2c512872b0f4a1dac249835110e2034c21c8be50ef60bec42e853502ce00a439641cd80621a643e885bb167e2bfc022824d00022be458086690a8a0b2c4d983ff08020fdc295887100ba22c45a98a250e5614d4217877b14e206442348acb147a19fc5a0404590ca345c649864506d6194465384b714c619342dd87d10062000458082cb1d0607347608045039a3b0474188651a2e324c322836b0ca2329c25b8a6300022c04334864d00620b2c4d983ed07ee3c0c7898517144a05e45258aeb0bb61a642438ad300ce1cac6bb88731c621d7c1ce8e9713da19e415e8ae6808b1a643e48aff1aee011469481790bb61ddc569807901c213d443983731c623c0c74b8f130e190736000834d039a1f44018800113660fdc0bc83e50d32121c395873d16be05a20e6c7770f49011658082cb0f1d00c60188045039a05dc59e82e5165616c41288a90839b00c402280eb01fa03dc3b88aff173617940dac7f5152101160228b0482f316b44ec40458062011459e804500622c04000823f0e3a0b2c3e187c50f7627e42e485e513661aba022cc9300622c04000823f1a52065c38e8f1312160b2c3228ca710ca16bc57581b500622c0400085af0fea15dc1658aeb15ca266c38e8453004a27e42e489b3169e2b1c022867f04fa059c0028acb0a3a1c8439a81790a8215420dacda1148a293411889f90b92248422d8f0313662d9c5638251068e145c2748ec10aee35dc437814702ce254c5878a7704da3a5c71886791d05069e07e80f70a962b420b8c0f5156905a60b388950e2220e44fd415f96020b2c21f8799029729e40b34031960a00c42d7899b162e05c4334815f0fbe000458082cb00f2052c22a842f0a4e14b4395898f042e1d7c3b389870cce09f441087b50cc209e20a5c00102be05c401885af13362c5c575876b00ce324c68b8a630bb60dac32286510e76292c4398d771d2e2c0416580791e0638c432686a710ca329c3ef843b08ce29e46948373023e03d429688450676050c27186970d360a5c49f86a8823f3c4c28b81670bc62d7c760889680cf127c33487df0d3a061c0c2854507861c84395892f159622541428167107219cc388866708b21d5c4014031960a05c4334815f0fbe0004580806708aa10bc29a85270a5a064c08f8acb0e420344018411f80022c0408f83ff080223cc018852b15f21be457f85930cfa210c3c4411f96020b2c000850107f610dc3d2899714f20d440b3828d036a0a2c0b48b0100021e941a881b5092609340e681a71262073c30783cf076a0a3c1ad814b023e09ea0e6c21f004a1a4a0b4c1cd15fe19f427b856680cf000424f81710cd2057c3ef8b0103222b2c2288ab915922b145df872106d20ffc2008aff001a061c0688031049a) (q (ReplayFast.packedGroup 6 0x266c0318b5f069a003c1fb842b0262227c0e38aff0f0203fc5428432801f00cc0c88b01005e2c14581806300e61cac05a834d126e2d7c1d3849f05a6059c44a80ff052629e433987111076071c3878455015e2124160800f07fe061c1dc879711be09dc02586f8806701cc0008191194e00bc05a80831ac200fc4328c93033e19445ed864d073a345c69485db06ba196c5808b051606018c1a6893716be3a0c2db86470a2e1fd43fd88010fde368457f8d77109a141444f813b0e4a3c4c0b386dd14260bdc5768a79158e199435a88dd0de60bc47228f03149e0cf41c98e31061a1a243608a9d006501ce0c88b01160a16bc05a80011606266c5af83a7093e0d3416980030c5205e429e832902ae15dc59183210b26094457f856f1326227c29580730f6a188c376879c80e721143f2821b030a21c43cb8287054e262c011807280bf29a402f40b583222c045828b0300c60d3449b8b5f05a6248442085c904a22b1c0b381790aee16c417240638c4e161c2be405f8c4220a2029c0010bb6345c6b08542805f0604017835701ae004c006806316020b4c582849f074e090407182d90f2e21fc05a402f80c6060458082d3005e2c141a6849f074e09045af85af08561a0c071892f07fe100406c816b073e115c0968b0516020a3c0c08053126e017c0c0887f0169017e1bd8091011609ec1498b03052e0a040c08b0108ce195402f82bd0a6a0bbc2d182bf0a9606fc53681a511fd04b6582849f00c6038c58082d3069a0e9c1cf824103020dfc43f80b480c700bc58089ad00c604b445f8889160a0a5c1d38670825b00bc28d8063050a003406b812d15fe1f7400981810ec20d5c58089ad04f2287c32f81330f761fa43fc8b050546127c1d386f9117219c43cb859311ae13cc5498297123e2a6c3b14133850a1f7434f87e5062904b603180d7050a2afc0c08591139604cc0968b02826711cc13c867b0b421d143ee412d8322018c06b8181139604cc096846716020b4c521818100c6035c22b8527057a06442d589cb0b222afc0e488b913362e8a099c99b0c65018e2d78b03133604cc0a4883900c604cc0c087fd032216441ff84010a56237c14088b913961d1a0a4c8b9056d016602c827a80c704cc55f8b0103020b4c0c88aaf160a0d3424f83a71606119c4cd88b9056e20ec0a483ff0802237c0318bc482672c1457f824b16022c0c0c082d3069a127c1d388b9026620ec0a483ff080211fc29588df0a32014c02f891309a504ce57f8b0316020d3412083a7093e174c55f81810a0604cc57f834d16020e9c2e9824b157e060416980d900a61d844cd839f0442240c1e58593175215244cf83990a3a2f4a099c52b070e28dc0d0802513422184588838506f61e5c0d1813282932c041d3849f069a2c0c2e982d300020e1c51b82cf0342237c1cb81490c1205720d0c18116020b4c3b0839f079624420c8cb01160a27945814173968a2f2205fc91b017d0316062897282d705ac58140c9882a2112062c3db109226cc53c402f960a0314580800101922c0c4f28177030e1a740c2834d126e127c1d38b5f05c20e7c4cd894112b2254458b81730322164c2c886f915fe09dc2758723005e097441d8319103e22540578a3108520bc4001852d0cd6275a0c8cb17047a136c314854b038e29e422a843e82e72c5c24f8b0107ee14ac12e80850df2164c27984db0c5618a42a581c7158e29245278a5d06f103265818b0101920ffc20088df12a225244ac83f7069a24dc5af82e113ca2c5c31b857704ba1cac13e862d158e29e410585c914e2071c0b1c7b50dee273a031c4670b22272c4758927174620ec15f829309a60bb403140c992922c0458189e50d06256406280c9147e2a4438d8b03069a24dc5af82e1132e0b840b18501158d058e2808166819326b455f82e112b203145828b170c6e1e042bb899709d62b1c0b340b581b602d406481f7154d054e0768170828f2c1c46387510b9d051658082cb08a6155a0a1c173166d03d657f85051aee358401f80c1007603d204ec6570965003e0c2800f00262e3203bc077013904d60038000823f2c0471885b7002a1ab207ec2b31a52176c59640f5856615ca05fcd610bb61692041cd61007e03044088bdb1a52345c2ed8b1504e5019e046823b095a06ba01ec0c901b600f2028c72b112a20e43b487d502d100c60da8166800300045814029937e178c05f40019926191458082cb000200a46d0803102ee21041138b3d05ca0d847898ca70b6209444328aeb033e15dc42f8b05046229344fc8a45088e0e8c78189b314f20d1c760851714962a447418d771202051c0b38953161e2afc1368e971c6219e2018c5af01ea2c143ef800100622c04165805107da0a5403c8a4712e20fec4d68aa310fa061c0c2889d0eba0f0c57f85ef0f360c44496405180a215c407a8b050fbe0004014803113362bac313858715f217dc2938a110f320fec033840b135a2a8c208842480cf00a46d08c930c8a1fac32885db1a2e000458082cb01ea2bac5828af914221e4469482d10e762c3c1fd87990fbe15c431385f70a4e161c4cd80fd01ee178c3268e310982145c4f28ec1093e3a0c2db876b1e263a5c1b7840b06a239140418871104e2ebc14580bf0ace2772028cb0501ea1f7c000802916020b2c5758af900a2211438a869d03da) (ReplayFast.packedGroup 6 0x1d64ba867704f101b645c802f00a901a600788b9005e1e044cd85af1502258a02acaff0ff6266c2c88677107a2b343a3405196020ef411b81c080731a944844031915e2252017c1ab007226b44cd8abf11722c04582802f0bca2be458182cb0062284402881ab007200bc2f2803116022c1458182cb049a22e44d68abf04ba266c2d780f701d606242c38627107620e4484818b12522c2c3808055093e061c0c283c30f2d01563ec884f0d2610540838101045608842d185f7063a26240538527065e06dc03a405180a21a740c08187030a21c41e18287055a240c44a86151269014657c8a11049a2c0c0bf8b010596179424f85af018a1f643498415132e2f9408380f304562b1c0b380030a5a11ac0a986d112d610bc3808bdf012219ac22281ad1382053c28e4031935a266c55f88b90b5e2b943fa8bfb09fe1dfc53a875100a206240d388390a7e235a017c1ab135a003c4cd8abf117216bc5808b1700aa009401784cd006205e44d380df00a21d4404f4055933616bc58b88b9035626b455f825d160201540bb8b2b16060944165857701ae172433988b280ab003c0d5817305c206ac0078039117226b474180c51ac2324c32280c110ca329c0cf8bdb1b422c3c05582f30cb63a5c56084f11a2e298c4cd85af162e2c145808ec10bb63c4c02a8e83018a358401c8c930c8a03044328ca7033e2f6c6d08b0f05e62b0468b8a63160a22e40d589ad157e097474b85db15b22a0449f80811aee21345818b010b6e003c0628d61192619140608865194e067c5ed8b0f01560bcc32d84f11a2e266c2d78b17093e145c76085050bb63c4c7228af300da0fc474f891507661b0403485171602003c7608f1305ce3c0c54e8afd02423c9c40a8675163101a656381671616054c04887e509ba38c458c80891a520254034815880ab258c36c8e3112fe01544cd85af0cee2b34239808080ab21342cb8a351d3e391458c86010d6a0cd45818b1d00aa2c042db8e310a2e003c7608f1302d22c041f6844b151a11ac0af4173933616bc58b8009135a2afc45c896d0752146c56c8a8112de2fa404f8279107222545158a2d0ada009a0b4cf0306c5027e4cd85af164617642c04081801226b44cd85af0d7a07ec2c8867d0ff609ac26d8aa1169d00e604f83ff080214bc241817308f222e455f899b007205a443882850aba13fc2c9854f170500e61148a4102e603140e4840d01021574127803911f9027e5828b01013e00440eb409f84520314447809f0386004c0c281d88387070c006818703b1070e24f827707861be40e1848c83b305a40e4409f960206ac05e85cb018e030c45c8abf1336075c438809f160626b4165825d132e2b1c06b41d7802e06820d5cb03160a227c1a989d310e22c041fb8461087905a60128851005e2c02062c007000101a634086db053a0994192405587661b1201ac99b14bd00be017824d02fa2bfa017cb05040608341078ae504a2171c58182cb005e00044cd89ad152222e436c80350122115c4b586990e56115c55f8ae5135a000424f898317721d3c3a88a8315fe05140b44035801e171c57288b912c62c1436c8abf093e2f740d5866b006a19ac1658b05093e2b94001832f00aa115c034875506ee211c1e185350d32092201ac0c506ee00d445140c5801e171c57288b912c61b644b682cb093e120c34c83db018a00b457f87490389031645c85c7093e2a340628297051e279c4c58a750389031656b88470a6a115c3674069922e29d4243402f95ca094445c80c50496094c57f802f158601a2062c00f0b8e266c4b1800f02b6266c2e38b05077a083424f8007011a08a40d789790cd62afc54f8a5703ce196458181450d3220a43d3896f12fe17a424385eb0e561b5c53a80c5053e13220e8c219118a061429740a193a602820e7c44f0411071e34c8bfb038d071657f81c507cd07362528b06839308a459340958d020ac404a8642838326dc22041bf916e102a0dcc62f01e106d60c8898c82972c1c572814982922c1a00fc019003e008404340d99602114c16980d902ee10ea06cc0d90b762c0c2308177001e00945838603147e26b455f85e1152215dc0a540318b7605e401840d9960611841138177001e2c1c4d68a790d26003c06c8b06834b3c0c78989c883472c04165859483432c141e186fe8323119c581416b936627e2004ca5d0011058e053851c816302c4226415d952a2c1a0abc8b9160d052645c834882772c1c03c876b1e063c4c55d4133851a2dfc0c4413188ce060412a843707fe25f2096c69d0d320852071c99b0a7a164431240c9908a1f940648b2f0435036655f89ad0b5e266c58b81670aee094449040d795222c7a05aca131e26145c46040a384a21fcc462409f84a21fd4462409b8b96171c1d6407384522aa440740638302289c4304039813e06e401c809b01460982025caff0b22153c5cc402f95fe1d241ac400f805e003c0658191009615dc2d689770d161a74414402f801e032c017804b84a21fd4206402f960a003c00389790cd60d3449b8229111e06445af899b0b5e2a44395802f01fe20dc316889511a60fec5e840338e5600be40f827d0ce621e2007c19116020b4c5818b05069a2d7c4cd893700c616bc039872b0066003c34e850102ce2254563883902c5003e019807303222c142d780b51606)))) (q (q (ReplayFast.packedGroup 6 0x27e40b5816113be0ba427483ff16b620e44718780834f06b464980c51ac22bfc6bb803b0a0a2c3c5b9826504ce1ec205fc1ad19261fac35b80c51ac22f6c5878da10d32345c2ed80bf05a234a40c082bd12f62c142338a6304a62fec1328b0105961e4c22e89b304d62c0416580c51ac206b464987eb17b62c3c68b85db017e0b4469484670f260ffc12a8da1160a1a643fa8a6304ca266c2bf81a716e61ba43d882471aea14d457c865484d7059c13e8acb1592001428c828305be035a0bdcb010a2e05ec7818b03059601e458240e7818a023450580e682ff2be40bf41439a2e0acc6b08aff1aee141403987b10285013606282291602011c2298b05093e0ef40d58217009a14a4581417d96063914117417b801e3b045818e45045e05ec47886c102f9099e4858a170fd509960128da081c718a4071417d801e3b040be8afd153a245474b87fe846f023411b894300d10986580890b047e1faa12fcb010596031424f80508263329c063852b004a282458082cb13f22c0416580c51ac204c407e425d81ee00ca12cc1f1137906ee0628229111e035c0dd88c503a206141ff80e68493266c58b42478faa21aa122c3f703ed08f60f3888e84730fc44df417f979200440bf4233957a2acc33a4231975e13c419289af12d228e2117cb011c6226c2116c6bf10220b0c6538b291a2d08ae06285051ac22dcc3d886bf10220b0c6538a731a2d08961d28509169605f2022c00f1d82206402289be806703fc3328032821f2c04225810e82730a4409c4223822a26e210fc49f10cd086e4d7817a824f3a5c10341198232049c4054217811a0ef407842119e0624541c981f79e263c0c28b81f6841f284c1f842078d222882101c0d91d8108067418e9709e107fe57f8d7711a905b6581832f172101ee582825f078601ec13b40b982da207a049cd1705861afc2ed8d2905a2246c535408589562c1203dc07b0172021424f806f012507f60ef826e83f73a0c02241f78d8217d40be41b7836e154a02ccb03059601620d0c011002e068209bc007026d06ae11480070f9905f60d5817d0d8d01b6454806c81932fec06441f5836e155a0a2c0070289064e0038afa81c71fec0714027804e064a0f6c7a9160d07ae01388fa828f1db40a341e9804e2492070c3f7004e03820ecc00711f9075e00388fc838b001c25341c3800e2f9a07cc0f9194d02fe6b080be81572f6c0558904826f089c09b418d8a7e23641eb818d103d03f668b80fc835706ac1b841c190e225da003c007000106de0038000835b00046b08c930c8a03020d5c4ef004e1eca09dc027027506a65618b068257009c0954079804e01e2022c027008900a60138028832f009c0d4418b935a2c1a0bfc0270ca500260048b0682fb009c3dc417595b62c1a0b9cae9160d05c645c8b0682d307ec583415f8e522c1a0adc1b7160d0566013899082a7056c583414f897a2c1a0a0c4ff160d04fe013876a825b05d4583412991722c1a090c5d5160d043648b8b068213009c2ff40f384022c1a075caad160d039e013899081cb260458340df92da2c1a06bc0270e4103464458b06819b218c58340b1903a2c1a051c473160d02862668b06813f1d2c583409b8e9a2c1a04ac9ad160d024654d8b0681030f64583407d804e0dba03acaed1c8a2062036c27700fa07aa034c08916dd00be046849f04522f7405e8c04804f00bc03a802715fe1d2456188b900d9009e034818100ea00bc57f8ac30b2222e44cd802715020204051809b11a102060138a7d14de01d44cd88b9005e2bfc2c8806903022c042d78bef0e4e0244581846714e227bc4f68665012a152c30f8251004e29bc580806901222c0c53e88b901022fbc393818108ce29c44f6866504361f940b8802f0b5e266c57f85910316239204ac837106102460348027030201d445c80810b5e2b7c56c899b005e2bfc2c884e11462187c128821b0fca05c40c588e4810301d42d7802715be2b644cd802f15fe164404084e509c21fb2040c069160a127c3808027150200bc2d78b0114fa29bc45c8aff0b2206045818467077e0b2c21e8a7113da120c4a6865f0ce20ddc295835f050219dc13c4027801e01d44cd88b9005e2bfc0348b010b5e11744b1897f0b5e26b44cd83210ff6002458b802703e901d60348b0308ce2c04165807510560334068852b0f2501d6017817d15fd01be058837a80db171c0e2406980d22c14062808d093e22e40178aff01ca19f44d6800f045223f40378055017a26d4096808100da2c02037c02f15fe22e40728055160a031403489790cd6023424f88fd045200bc57f867d135a2c0c56188ff1172039405e89b5025a104c03a88050e2a11a41eb853b027e09e45808839042201b444a86d3139a01ba040c9ad11722bfc56187490b8e15d40378ae50282123c3cf87951536296c50a83e909ae039c4b1407595fe19f43ba80330b12117a036cb05005e2bfc56183bd014208a40e88b0305960f1450c8257156e07c40868109112501a600780691c623a0c0008d611a52324c0cb890b17b600bc57f817d1b422c3c6ba87b101ca2c044bf8b9712de01b459488f50d5626bc36f80ab0e3e22e4760851716060b2c2db8ac3001212543c08e451502206417b8aed0d6a24541d980751d06296c17385a91e062a3c3eb8b190c0204a47898a1511d5) (q (ReplayFast.packedGroup 6 0x1ec435f800b02ae05242508b05160216bc4cd86d9004e002c1138ca704a605bc04a83f302ae04842e7402795fe051458140118016003465380011ac202541f98c931a2e0dac3d88d771aea176c48d82d11a5206040088157001216bc4cd81491606173c2b180df12c602442338061013625bc26480b10cee0e0402787b5020e10d422c40118016329c58082d3036a266c0b880b0801f002c04a83f316020b2c4ca8071063500360008d6119262194325819f1a2e1ec42ed8d75044e246c32380631a51002e2d78b05160200440d0800d1606002c0088b05133603140078591159a19dc33e8ac911c6012c19b82290479003e0148b010b6e002c5828011077a38c400a8e831d2e329c013800f018a3b0457f825f1a2e03d44d7802f008a0044582808d093e03b412e81d8808b01141148010808b223c10f82910fc63c0c3ff88f1122a07da006c08d093e08a40eb81d1001a0944005899b0b22203433e8ac9037a185c3a987750e560db441b862d07f5003657f81bb001a031c0e44029960a00a40708afe8053002c4cd86770cfa2b24070804a80232c04026800f0016092402280c5160a127c00889b7033a14146b08ca7007e03043268e31192621940cf8bdb0d4e145c74180271d8200a40bc806b16020644521406b9a522c0c4b28943123608145b9813a8053011401489b3160a004409f800f018a35840058ca7007e03043268e31192621940cf8bdb0d4e145c741802716023b046d083610b922c3c1288ac7027615dc2f1404d85962c0a022c02907da3c0c008800f018a14146b0800b194e00fc060864d1c62324c432819f17b61a9c74180271d82345c3258b730e3e26bc10088f1009a245411c8e45103100a65828011093e01f41a883530052011434c800b02f21fd40628d61194e00fc0608c9310ca067c5ed85051a2e192c5b98b050016003c062849f00fa0d4c1a88d61194e00fc060864d1c62324c432819f17b61a9c28b8e83004e3b04581887102761e444cb82fd0bc5011600780c51ac2002c653803f018219347188c9310ca067c5ed86a700221414582813f093e01f41a883530052345c3258b730e3e176c78985171d06009c5808ec11b422c0c2db80790f223c0c6948343032d00a63b28b008023003c0628d610016329c01f80c10c9a38c46498865033e2f6c3538e83160a3a5c4cd802716023b0457f87fb101a19dc33e8ac91606391402585b7059620646d08aed00222c3c74f802f135e1a3c48a83b300520fdc0f4846106a6034a014c5171d062c1474b80271c62003c7608f13005201e4095400b80162ddc0058181008901361f68244808b003c0628d61035a1ef428b8c930016009c7188b011d822c0c72285b70596119c11f826110322f6c353852117ea10dc3568f1307fe1c9c1c58f030b7607ec05f86de805f1c7c36f81268017003c01785af018a3584694800b1c620ce4649890b17b61a9c5808b03059616dc28b80271d822c140268f1300f23c0c0358b01005e2c0c1658b0500f23c0c0268f131d0616bc0628d611a52002c71883391926242c5ed86a70a2e009c2f280bf0e3e1b7c722804480d72bfc6ba80e30f62391440c86ad03f61b7c05f8b7312862ac2026cb051606004458082cb07ee11840f4835301a50046008801707fe07ac582402f801e03146b08d290672009c7188b011d822c140d08b031c8a16dc40c811f005e345c16186bf1d2e2f6c03682650176041408088a9161e1b7c103820f122a0ecc037804d00d62c12037cb01160a0ef4062849f15fe14cc09c81f680db2c1403d8b05160206840468073077a127c11481ab01ae020c200847d00de01b2041c0d71596023424f81d716022c0c16583c507f607ac47581851076214412b8115022607c4191407b82fe2bfa035cb0116060b2c062849f078a07dc06b850107ee11840848acb096a056445e88eb00d620ec12c851280e72c0c31d8b00805f2c041b3802e809b2c0422583ed0596220c08b80ef01cd00be0628b0503420ef403d40279c622c04026802f1d0601cc38f817b1e260fdc58182cb08c210fc2808027160901ce7188b01018a358400a8c93035a1ef458186a704c22f6a017c0c51ac23aac7568923125200bc6498b0300e61fac041802f00e63aac75689291246207c5808b03059621946498b0505aa16bc0fc80e30bc6081419780c31b421f5434c818310d6115452840c38fd6345c58082cb0bb62c140628d6105e621d451c8ca705a21ec46948d750302018c233811d04420d1421d4083812607fc0c08da1057a071a039cb03160a16bc4a18205064a038c0e18afe805f0314582849f1d5a3aac16a8b01011a0ef4114802f00d2329c021808300e6050a041c2290b5e266c2c884db1606030c0dc4073960a031424f8ead1d560b5411b8b02809b03140268aff0a0a35dc0b08d6100e634a419c8579045501360b08119010601340618b02810703140398083194e05fc58241199aea2c0c0b082290b5e2c040628d610186013468b82c3018204c45bb86bf17b61ec45878b731b42038c55880430232085c5824131818a358468b82c3018208a43fd859113362c0465384db101a0acc5ed87b1160a2dcc04683bd1562010c0dc40c3817a030c09841618b5e2c040628d61192606b458182cb017e069c3fd8ac90cfa08fc1308bdb161e36840bb85c91082) (ReplayFast.packedGroup 6 0x2eea03ac00b01d501ce00580d080df002c461406d80160332035c00b0399018e005815680bf002c04f405d8016105a029c00b02b9013e0058094809b002c048404b80162f2c583404580161db201bc00b145100c60058027160a266c094800f15fe00447818029049613743c88181057a003404a83f3160200dc005802713360184094800f15fe092c1f98b01006204442de81328063002c0308129012a0fcc25f8419107600c201bc16704fa166c0aa841b07f205cc47983dd006d00ce0058aff012a0fcc0b38155083a106c28c8b3b160209f40028058805f15dc37a80c8801b002c57f809501da03dc019897b0df62b1c0aa841b03b5000600580011ac206b43de800f0076003457f850516e60e74718871f004e2c140088f030052345c74185db1aee21945808c931a522c0c04985b7135e08040178461008a329c02984fd0d6a165c1c9804b009a391458c830d0d121f0457b8da103060834424404b8096013600580011ac206b43de800f0076003457f850516e60e74718871f1d06009c58280111e0600a46498093135e08045808b030b6e34a4017804500a61ad41c98d171aee21942ed8ca709fa165c7228b19061a1a243e08af71b422fec74b85e304e9012e00580011ac206b43de800f0076003457f850516e60e74718871f1d06009c58280111e0600a46498093135e08045808b030b6e34a4017804500a61ad41c98d171aee21942ed8ca709fa165c04a83f301da03dc07f8a310cca00cc33987110c1a0f242c98e4516320c3434487c115ee36842d7899b0fea05040a3804b0d420632025c1bf04f10116581800f15fe009c580824d12ce011402580f7052600cc1dc83c902160444210404b804e2c0c5828b011d2e003c57f824d08c2179c0088f030052012c0078aff0fc6178c0f0805f02020f22025c04b019e0f4c16d861b10e2017420c843c8097002c0078aff0002141474180111e0635840d687bd007600345b9839d0e3e009c58280291926024c4d78b01160616dc7608075114101160078aff049a009c58184610bce2c140088f03005211ac02f810702060aac479402f801600040d6800f0076003457f850516e638c40138b0500223c0c0148d611926024c36f8d7711ea2c0c3de839d0e3e3a0c28b8f13005e0934094899b008a2384025800b012a0fcc58080ed052629e401883b90dc9012e2f18bfb00be368406a8a8f1d820272022c027160a00046b0800f00223c0c0148c930126011474181ad001e00ec0068aff0a0a2dcc4d78e970ffd01160058b03001e2bfc0008d61035a1ef401d800d0a0a2dcc1ce871f1d06009c58280111e0600a46498093135e080458085b7072606945b28e971d3e2434576402f801600046b081ad0f7a003c01d800d15fe14145b9839d1c621c7c7418027160a004478180291926024c4d7820116022c0c2db8d291a2e176c6bb8865194e014c27e86b50b2e0e4c0d28b19061900a60058aff000235840d687bd007600342828b73073a35dc04a8b01044e17240e185e510aa018c56381b10fc62cdc32d800b1e26080c7418517031e080434289151d2e1ffa008cb0116060a847188011004f0134580401196062c140138a8d16020a5418f80111d2e12bc2258f131d06003c57f81f508d6081400580011ac206b43de803b001a2bfc2828b73073a1c7c5d78d17160216dc2ed809507e6324c722817d0ffe00a446d8d2901260b4440c8aed1d3e2d941d98b250c861a0420181491632294c42640298016003404a83f31d82100c0a4891514a609c2013c00b00223a5c0008d61035a1ef4007803b001a2bfc2828b73073a1c7c58284af1602112c7898e831aee02541f98c93074e3b04201814914a628e45818e4502fa20642db84fb040200a2008c00b1d2e00046b081ad0f7a003c01d800d15fe14145b9839d0e3e2c142578b0108963c4c7418d771926276c4f08b031c8a05f416585b7004e080476081571336004438080a109f6368451c8819005308e457689151d3e0ecc59288ed0cea3aac7568b1907122a3c0db88f480232c041658001095e0a54225831f0021009e58082cb000212bc14a844b074e170c008c56103ea122c09e842e801f2c0400782cb1605003e005899b02ae02c40088029106e20e4013800f005d0046005809507e619f45818011132a266c2d780451076009c1118acc808b002c4cd8157016100a600589451336055c10c80b1001602541f9867d160600444ca899b0b5e20ec0138029159900be3f28227103e1a6c22c40298206041c2fd4027801620dc2d780e31072003c13e8293107602541f9867d160600444ca80090ff6266c0ab859100022c0405187810a2a1af458284a103ce074c0e5808104f20d7c0d78029001600245818b010a820b042fd832d06560cc41dc80270afa0a6c0794029909618944de80f306620a6a013c11107aa03ec05b8910801f266c2d786d50a7e003a008c00b0b5e038c4cd872b0daa14fc2c883f301ca003e005815a801b002c0008d61012a2c04649800d194e00442d7899b0eda176c0138d1706d61ec448d8d771aea0b441268d290cfa038c0c087e70206041c5818a670596119c007883b00e21cac0a787030da9009e00580110eda00345948ca68023004400680011ac2324c3228027001605242508b051602055c2d7899b0db235d40a28b02804f))) (q (ReplayFast.packedGroup 6 0x26c00b861c8047033c0118001011a2c12011c11f0dc614a44558d17088a113c159804f17b6243c5828e83161e1f8c30e822f175e008c3ff81b30421008e0008009045203c410c824f0249007e00080430036006422a8528802f1154007401580020b8414b85948027033c50088ae801f002400083bd09161362004c00915fe1e0402f806300a900265808001160616dc31d8e45002e00146d08d75000e358400489690d1a02f400a8d29067215e4587839d0e622c1474184af1e06007c009800f045a3b043d88a3916c602d440c8e30803f000400280bd0452086458184610596018c57f80c3104a088a00bc0010452001c582808d0112002200ac001017a060412982128027000411481850429003e0008b0505ba046a005c0010026005c0e04009800200240028b0105a62c1405e800b030e061413182d8801725dc000400980023b046ba80071ac200243d8800b001e2c1458083bd0452023405e8537003e00747188015000a368419c86a3161e1c7c7418e97064a08c40be88f90ffe084200fc001160a2c041de88ab1605003e0008b011c6200540028da11aea001c6b080090f62002c19c86a3161e1c7c74188e10c9e28e44d7821b00022c0458283bd1d822bfc00f8f03095e0a5400780a0803f23c44708e831d2e1ffc48a822511da201c74f400d80022c1411481ce8017000400288e71a51002600080050012239c6944009800202f40008b0516020ef404682290bb609a449e82c31a2e05dc02380f101f20872002c091160a000401b8005011a08a404484a1019900160008b0316020b2c1de8005014e00dc005869904521fd42e3805d15fe00340048829004600640d18529052e11540128053009a01d404d872b145618c400f8034804b0114063402380022c041de8a8904f6021c335828d0942020c0b2806c800b00045808b0305960ef4005805d00461a643fa85c70092010c012882900520014031848b08aa126413e899b019e161c01c4029800200dc022822900ba2bfc04384a1018d0096580801f15fd008e06c802305c20272011c001160a00dc02e8aff1606014425080cc80432214000401f80020ef400f400d800208a4003800d160a12bc046809d16020b84265844b052a00ac5468869016601a2006c001160a0eac0068b05052a2c02006c869000208a400383ab095e02340448065160622aa005cb010016020457f400b826a024402e8d61004a329c01f80c1007614146bb868d004203d41ce800b1d061cc40be8200801700045818091160a00342e3800b011a119c192899b029a008a006c021001a0094653809100ba04d407a8e970ffe3a0c0be400d801a2454760886d000100361d9800110da0032010c001026a011468b8b0500c602dc581805100f6128403c400d960a00340fb809d0496000404880250b8e002c046846302aa266c5818023016e018c1de805d016200b401082a90052029c26980490a821eb43db87bf017221aa016c05d14c2027c2c9820b00d604bc3db86188047000402e8135004608a40c0824b0f6e298403b8bb30329003600084cb16060a44582808d095e0762005c00d0496002a006c01d00360064001867f02aa016441d899b00c6033c0c4804f1349002e000800d005e010c00e801b0032024402e8b0300b20b2c233832f107605b44cd8b0500c6033c48184cb005a164c0ea81dd01b6079400584c7056a0abc052828706160df4222803c8017002c261400d803a006c00c809100ba016441d84231336018c067800c805f000411a8199024607f2016c001077a113c181402580022c141de80248053000402280d912ba0b842d3401f80c60004578802700fa2c140468b03005200b41dc82cb012612841ba8229003e07640e28085015a077c4de846508b627042a48208805b0004578804f004e078c0488037160a034406782290c3900a60008af1004e018c0628093160a1284555828f003d0096014800116062bc401882cb08ce02a402d8297004e018c051809301222c142508287004a00b4000825b0032202404b835b02a2137a016c02f04760004013806301262aac2508b05019e013c58182cb00c204d403a861d011214744cd802d0006010c099872b115a115404d402f8002018c04984a1160a033c0278b0308ce0b2c030813504f60ee44cd800300ae010c0b6819b02661cac45683cf07aa0b8c2244029805208a4000402980022c0c01481a3009e2c14046806f00c204d401380cf01261874250851d005e0dd2012c00104b6078420780730131007e0008229004a007c3374031852a2c12017cb030596008c01080ad09a500a60008af1098a0332013c001008a2bc2008ca130401003e582808b071d0036517890280032c0c005800f15fe0004557824b0302009c58280111e0600a404a83f308ce0034030803117f611ac0648071057e1bc437d8a1c801b003c57f8027160a004478180290002092c26e879103020af40068aaf005e00cc313803481a3002c0ab40cf80160fca02ac00b00aa2c1a066c00b0295031e0058148816b002c05a40c3801606a205fc00b0315002600580088177002c0f640b7801605d2058c00b02e5028e005834a8143002c0b4409f8016057a04ec00b02a5026e005812c8127002c1a440918016180a041c00b02190206005894480fb002c453407b801626b458340798016) (q (ReplayFast.packedGroup 4 0x3c07e8b631c62206405582cb050e133c0098ec10032002400080171e0639140028da1000e3584114800310c234a419c8027194e24f45ed8b0f001e03f45b18b03160216dc0558e31103200441658287099e004c76088f11426345c58a804b0bb611841fc80af128e08e448a82250466213405d8014803302d4741401796062c04165800d160900560008009000a001c0018027194e08a44308d29001e345c58a8d610bb6368400a400f96062c041658b05001d00562c2884c801f00040048b01077a00142b4836107be114c02382cd049e07cc09b4003960a2c0c580800100c6001400382290596000c009832d088a003c05f80cf0c39000e0318003133607ba001c0630005004e00080090452001c41680cb12ee090410c81870bba0f2c00582d8801b000404680210025000e580800100060ef458240038002000c0468b048007000c00282e1000200240678b03000e08a40278093002e2c1400684a1105a187428e828f010a14c400a40178002002406780070452013c58281630c39005600a80e9000100562ee8218802700040048229000e043c2e640038012000400280071ac22bc4653803f01823a5c7228b030452368400c801b003a010c00a801f00462c0c15080151336000c197800105c2001c11480cf009e024c0098b0500ea) (ReplayFast.packedGroup 3 0x2400080051606000c58082cb160a00347818e451b42001c6b0822910c234a419c8027194e24f45ed8b0f001e03f45b185b7015638c440c801100163b04478882d133600540e8824f048609445098d17162a012c2ed8239122a084411284610466213406181bd11d6019c41d8539058218ca005c00900022c0458283bd000a2c0c165800d0452001c416808d002a074412782430016004c12081c100fe0d3c06e8445065a116c26786bb0326122c0208077011d005658280090002005c7818b03160216dc72280051b42001c6b08229000621846948339004e329c49e8bdb161e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a0089050000000a000a000000004000800004000000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a0089050000000a000a000000004000800004000000824000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a0089050000000a000a000000004000800004000000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 86, 107, 122, 157, 159, 173, 175, 204, 206, 212, 215, 219, 229, 231, 234] 0x4a0089050000000a000a000000004000800004000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
