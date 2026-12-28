import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xea15429815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1131c7)) (.fork (leaf 0xea1b432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4778d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44a835)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3446788f)) (.fork (leaf 0xe21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842c821) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2344580d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c29847) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da374668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x18624c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf61742d84b) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11018f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12789e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ba1742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x2022043e879) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b21e42c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045c8b1)) (.fork (leaf 0xd619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2b44682d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x11e23445883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822e45b899)) (.fork (leaf 0x1b616c2984b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c718a3)) (.fork (leaf 0x102a03) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc60881)) (.fork (leaf 0x1c62ac51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1622bc54831)) (.fork (leaf 0xea1642a845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa25449815) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x105139) (leaf 0x1d239c71867)) (.fork (leaf 0x2022043f87d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16e2cc53897)) (.fork (leaf 0x1b21842c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x116a2b)) (.fork (leaf 0x1021e42c839) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c428831) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1cc33857) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1722dc5a899)) (.fork (leaf 0xf617c2d84b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa33462845)) (.fork (leaf 0xea1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2d857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c63867)) (.fork (leaf 0x12622c41803) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x15626c45883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233448851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x85)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x16625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa15429815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a839) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3446784f)) (.fork (leaf 0xd219c32849) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437831) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3346284d)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x114197) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c728c9)) (.fork (leaf 0x13224444809) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1942a835) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xde1a433863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x10215d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043c861) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2dc53837)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x18e31461883)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10817b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023c460881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838))) (.fork (.fork (leaf 0x109153) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2022043f861) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f19b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1c619c32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1bc33827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d639c718a3)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc778df)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ce324638c3)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21dc39857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c63867)) (.fork (leaf 0x18622c41803) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf61742d853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e43b869) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c6384f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2444688b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x105603262))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f22e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea39471865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1101d1)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x114a27)) (.fork (leaf 0x16626c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1101d9)) (.fork (leaf 0xf21d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa1d42a853) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1d439835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1151c7)) (.fork (leaf 0xda19422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21642b855) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437851) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762d459893)) (.fork (leaf 0xb215c29817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x110197) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18628c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61742d84b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1642a815) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d234464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043e861) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1161a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3585b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae15429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc558a7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13623445883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822e45b839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x104a07) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x12e25449883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xb215c2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822c457891)) (.fork (leaf 0xb215422815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1cc2a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x2022043f879) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1181df)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8b1)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4))) (.fork (.fork (leaf 0x107151) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2b45282d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844f821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e324638c3)) (.fork (leaf 0xda19431845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c53867)) (.fork (leaf 0x14622c41803) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2984b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61dc39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21642b855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x106a0b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10716f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39471865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xe21b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf21d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c4578a9)) (.fork (leaf 0xea1742c855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xea1cc32835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1d239c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc598a7)) (.fork (leaf 0xc21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021e434839) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be33c6388f)) (.fork (leaf 0xd219c32829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c434851) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45582d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x117197) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728a9)) (.fork (leaf 0x15224444809) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61b43582b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da374688cd)) (.fork (leaf 0xee1bc34867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10915d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ce38c53867)) (.fork (leaf 0x20220430841) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12620c09803)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x102159) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c631c61883)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac71863)) (.fork (leaf 0x10a17b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13625c49883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba15429845) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e22c457891)) (.fork (leaf 0xea1642a815) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21d432835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12781e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e2644b893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x2022043f841) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f89b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10613f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde19c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1922a444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf616c2984b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x10117b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3446684d)) (.fork (leaf 0xee1a433827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x14624c41803) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61742d853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b435863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5582f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2e45a835)) (.fork (leaf 0xf21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b839) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4e01c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a62cc49883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc56891) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15247be42d79f9e0b5c7e8425f9706101442b825f08132d445c94407906620c414b440597062184616885888071fb461087ee87ff14345f1850e87e314e45f4853a87df2e141ce8be707310e761ce8b8487db20bc5c343eb857e0aa21f4c33f067209d21f1c5090a2203042a2829e86870d241a143df96fe021c06a43dd83d60aa21edc441087a0a7a1ecca2914662e4a1e8c9e307a10f5612289bb07a3279c1534343868609d21e3c70d16fe035c1e2c0fd01fe0a7a122c9b7048a26ea1e1c3db07ae09d21e0c3a307520a7a1dfcff120010c9e1938e54877b0c9c7294393864e39421c8c3271c9d0e3e1938e4c85b70b6c6b7438d85b635b21c5c2db1ad50e2616d8d68870f0b6c6b342e785ce35821c2c2e71abd0e061738d5c86ff0b9c6ad437d85ce3562175c2eb1a850de61758d4086c30bac69f435d85d634f21adc2eb1a750c7618e8ce886b30c746734357863a33921aac31d19c50ba61748cca85e30bc465d434785e232e217ac2f519590b9617a8caa85c3327417082e5191d0d161708c8a815b2dec056405b96f6016a19acb81014e12cc07843338e8a225a198c3e504e90cbe5c285a7065b0c7c1ca432b85661c1c4c58700865303cc5c043279c920004725432592e225d45c9432397022e14024839d00c603ca17ecb8101e200ac07a42ed94e629d414b40ab8e3e02ac5c142eb9a6e0b0469c42e79aaa355c0a6c78f029a2e0a171cd45177e351a16ecd7102fa35ca16dcd6305963592005cced00160c3c18e8d1f05b6336c6748cf90016348467f8d0885b734446878cd1176e334a005c323064a0c74675830f19ba0bf466782f119820bb416e82e305ce0bac16d800b1ffe3ff4628400b8016317a16dc2db18d90bae1758c7685cf0b9c64242e385c6325216ec2dd19490bb61768cb2864b33b467e432399fe3432170c2e118f20abc63d42e185c231f218eccdf05923382187c2e905fa3332174c30f063a0ba417282e1193e328464c8c8d191e322463e81c718f50c7617a8cae861f0bc465e42fd85fa0bd41768cb085fb0bc465f42f5994e000c65442f1996a0acc65b42ed85ba0ba465142dd85c60b7464942e385ce0b8c64142e785d60b9c63a42eb85d60bb47fe8ffb189d0bb60058c5c85d70b6c63542e985ba0b9464842dd85c60b7464042e385ce0b8c63942e785ce0ba47fd8ff918990ba60058c5a85cf0b6c63442e585ba0b8463f42dd85c60b7463842e385c60b947fc8ff718950b960058c5885c70b6c63342e185ba31bc17082e31fea3fcc62342e380163152170c2db18c50b7616e82e11fee3fd462442e18016315a16ecc6505b72dec630400b96ee314a004c009181a002a16cc0091816002a16bc0091812002a16ac009180e002a169c00917fa002a003c00917be002a002c0051746001a165c0051742001a164c005173e001a001c005173a001a000c0011736000a160c0011732000a159c001172e000a157c001172a000a153cb7d16f22e3a14fcb7b16ee2e3214bcb7916fa2e2a13acb7716f62e22139c00b16ea0022138c00b16e60022137c00b16e20022131cb6d001509865b5800a84bf2d8c005425d96c2002a12ccb0300150946580800a849f2944005424b949e002a124c911000d091648680068487242c003423f91a2002a11cc8cd001508de465800a846b1e7c003422d8f32001a112c797000d088e3ca800684431dc4001421d8ede000a10dc739000d085e39a8006841b1ccc003420b8e5e001a104c72d000d081e394800684071bf400141fd8dee000a0fdc6f5000507de379800283e31bc400341ed8dd6001a0ecc6b90005075e35a800283971acc00141c78d62000a0e0c0070d5e00120dfc0070d5a00120dec0070d5600120ddc0070d5200120dcc0070d4e00120dbc0070d4a00120dac0030d4200020d9c0030d3e00020d8c0030d3a00020d7c0030d3600020d6c0030d3200020d5c0090d2e002a0cdc0090d2a002a0ccc0090d26002a0cac0090d22002a0c9c0090d1a002a0c1c685001105ce341800882d71a0400441678cfe00220b2c67d0011058e33c800882c31914004415f8c8600220aec6410011056e31f800882b318f400441578b8e00220aac5c50011054e2e0800882a316fc004414f898200220a2c4bf001104fe25e800882770cd40024121865e001208fc32d00090476195800482370c9c0024109864a0012076c323000903ae175800081cf0b9400040e185c6000206ec2e10001036e16d8008819f0b6400440cd85ae0022064c2d50011031e0b38004818b059400240c382c60012060c161000902fe0af8004817b057400240bb82b6001205cc159000902de0ab8004816305540024095823e0002042c11d000101f6064800480f7031c0024079818a001203bc0c3000901d6060800480e702fc0024071817a0012037c0bb000901b605c800480d702dc002406980f60002033c07700010196039800480c701c4002406180de001202fc06d00090166035800480af01a4002404180ce001201dc065000900ae031800480530184002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x396c1908e6a8aa7154c73c45a19d063a12193ce2b064d0dfe714837e86bb389c1ae45579c460d521c7c609071e155c71085a11c61155e2ab8e3e8c133834303cdf90c0b378c301cdcd0c0336f42b0cda7070f364c1bec2dd1b010d6e694834485bb153416e838706fa3524693835a85bb0b746ba454d9a260efe6778d0085cb32241724359990e0b9218ec3bf063a0d647f3431d863a3fba1dfc3bf0a9a0d647f2454d863a3fb2233c4671f4e15347ce446788ce3ec229fc53f1f4a15347cd453f88ce3eba294c5291f4615347cc452988ce3eb21dec3bd0aa23d0a1dec4211e9d0e4e1c985511e810e4e2108f4c87230e441c983211ce50e4e2a98e8087233a0c746438b87160e441908e708723154c73f438b9d063a2a1c4c38907160c84737438b8aa639f21c4ce831d110e061c08389064239b21c4c5531cf50e067418e86864f0c9c1c085a11c710e062ab8e4686ff0ef41bf85a11c6d0dfe2ab8e4486bb0e4c1ae85a11c690d762ab8e4286ab0e441aa85a11c650d562ab8e40868f0d1c1c582f51a9a0e021a3c2dd1af10d161a2838906fe0d746a5434585ba35da172c3550a5214fc1a382e5068a1582263c9e513c2131c1e8456d8c3215b22cdc1370461144e7848f0b0a26166a2ffc2b30e0a1c022fec2b30e121c02160c2b3010e01fa091c2c1099604b409140a18566028403f44b995d62bcc25c853c8bf70acc052807e89e70acc27944c18a8e1302177c00105ee132417745f9858206040a38122859b0af416645f788662fa421a45238566028c1e981f50a4517d6036807b086117ce21b8bb5086117c65058c19142117be1508bcb054905a61658547028207340998168815702ac07b40cb8592032a2f6c85f170517ae42d8b828bd321745c145e790b22e0a16cc2d90cf5035606a8b7e815b02a405645e580020bba2f1c0a916fa1c82169c2d314a51786160812289870b4c26145df85961e822eec2b300fd035e06b8b7e81a303445bf40d381a62dfa2edc2af00590cde00283368bb30b2c0b4425b84b62e0a16fc00705bd0e5e1cb8b848baf0b645b4439f873e2e121cac395170900260048b6e8bab2c745c340f181e22e022a7c2b30e01152e3ae8b8086c3152c2a78b9086af2e0c433840485eb0d841ab8d2d1a5e34946918cff16fe04146878d151a0633b417a435786ae33fc6818ced05e9174e0f582b9055517461a6835304e9173e319814b061d17366d188031b49107e1e683db083d172e26982748b930024330868681eb03d45c045618ac2326a253c4a71f89171e2538fc286af0d5c68d453f8a7e331a294c52919a917167cf85b51f41170e1178bc1046517062d7859f17210eae75c83ab1d7516fe6fa886d1bed16c678489e91e1516ae6fa88731bed169617e829e8b4720440f182a7000a0a7a2d0ce2f057a38b22cece031c0a37d46fb8de917ba37822cdc9ef1725166642b8b828b2f03445bf458f863e14f22c3cb8708122e4c5938b1c8b0b2e1419d84ad09fd15f618186150a1115ce17f85450a1915c6386856f96fe035c5d280d48adb260c58e42c58d7e24ba15ec2bd058a2e0c4628b808ad31e343f6439b87362e1227cc7c30f8a0a5a187c5b309f10bae15786ba85d31efc3db829681f32e041948bb501f10b9e21f843b17210b8e75c83bb1d750b6e5068c371411002e171856905b60b9c1788d5305d6002c67682e919ea33fc683400b99fe0c3c6848d1d001634d22b4c2dd1af90b8e6c78d8d0ad20b8c6bf456985e2353c1c2838d06f30b746bd42f186f215a41ab8d1d05e20c3c68545699a660d5c68c8d0f1a2234c46928bbb1a450d5e1788cff1a0d0bd61708cf085e30b841748cf685c30d5c2b4856d05e20bd42b082e08adb14fc66445698a52335a2b0c5611702326436d8c968ac3325c02a8c988aaf38ec0038e3c8aa739d40028e768aa33ce42078f3a8a9b3e5456c8f96894f129c5c343599fc20b647f1431d9fd200247f5430f85d233ec18e8529061e336a174c3590a9a14fc174454d8a52336229fccc316fe024c66243219cd20c84733425784ae2e0a298c4c507c514ae6fa82851bed14a666880a919a5148e045807e8a4328945118b92868300041a082f705dd147e4da8c39137914560f28b9084471fb411187f08a273c244fb8f0a8a0b078c0cf433187c20cc227fcb8507820a7c02483ee89f72e1c534411b885a046c21944f9863e14ca27bc04f072913d61e2829f00720362279c1ef00fd13b62c184d10a1113ae26484e98a16139e2a28547053d13965c2839f081d138e4b78979054d13864dd8c311379137e05c80c70a71136e134829e89b3024406844d787a210bc26ac9f313f20a9a267c2a70e0a0f444de44c790162e4a260c13307fd12fe2a381330a1912f62a381330a1d12e618f8b84896b0c542a284b18a7a2f1429b405580aa2e12255c0b7053d00be0178b7e894f3efc5998fc0894321d44378b9289371fd460887f287330e645c244919b5236fa246cdf504da37da235c8e5054d03de07b8b8088132d1c20444679f520b547d5444397ae0a82215cf0908863c2a213c0f91701109615388e5137d03ce45e88c1065102ae5c08bb301e502a605480ab1701108e76e8ef088433d141698f4688233f2c208441997020afc079441590c22e0a16bc2d71fa9104616b8fd2881f12d45c2440b9ef6)) (q (ReplayFast.packedGroup 6 0x1c5c2a746d9857e1b623cec06d00d603523cdc5330a6e060c356476182f21d823ccc17b0b4e15e23cbc7430da61a423cac4e307dd1e4e5bf803101a11e462e68d7e8f1f0c7c3c5c5a70a651e2601885830f0f04dc0d0478582f21d6a3c1c045005e176a2dbc5b70b522afa3bfc48509162e423beca2108fa17c2346cb7f0d1a1b723bcc29705d21dde3a186d305d510f618a843d0be51dd669281051a451dce23e84768ee307ec0e582968edf0c7c25284368edb2e043b1c73f0e860a5a372ca190dc91d86027875a8ebf1d345c24417882e107406a475d970e26543ab475b8062176a3acc97907dd1d5e5c38b570ba91d565ab8635086d1d4e2d485788a7707140e1853a8dff2b3c37f4751830e0afc151474f85f21d32121c931048624ba3a6c3190bc9020604c80808e971fec3c087f68e77031414f46b59db23bbc78086b48d372e0c5aa869a8d9f1b3c49b473987620a7a04bc09701011cde04480a08af715ec5c847358ff60a9a379c0910de51cce7b78f7e8e6305042a383f08e5f05342f6472d9bea21dc6fb472b8c220b62394cefd1e210d6638b859885c333fc17042e586b200fc17247279d2e3ab2392cda3102a3692391c16d0e251c8606a80d10bea015c14f471f81aa015c06841d59b4607546d247199e12114c7854713853e19f401b8694898f18cc18f842d17f610e2169c4c705a62e4a31bc6370ba91c4629b8be70a751c3613a80e10a111c267b08f6e8e0721ec1534701811a139a182c8e916ee0c1237fcad90dd11bf604682790b851bee6d188111b491be631a85d48def37a437acdcb1ba50d5e1ab8b828de704dc11546f1878a03da377cbe90a711bb66fa887b1bed135678484d51e151bae10582071375083610d820d13751ba609b850e844b17a41128598842f26fc10b89b686af1e041ab46e785620b0c35646218c42150c29b46e591d207b2371c351069609d2370c1ff040209d236fc2b105451b760f981f504e91b660b682a28daf368c4048da48dab3cb45138f2e8da3395c4748e588d5b150c35646b58c9a19e43278f250ca20e4c35a46cf981e24d2366c0a90d751a6e5c188670d351b1e38680d08d8b0f1407d410f9a4a348c0878115053d1b0e18d84b08d772e0415f80f08d733c0478a40818102177235bc0510d111ad63298f590d621ace7b28f731f011ac632e855105ae18741bc841107191abe57780088d5b15045c846ab90d20a9a354cdd31bd11a9636186a48d4f2b5c49846a595ae1a8e4988c2f1265109635e82ea846b2e0c3c088670bd908b611a822d0bd907b649781ed126d0f561ea83d10e161092350c3d1054e23944de469f8f820a8234ecb81057203c2349c2970d260baa34dc7850bd90966299842d029a02a4202425184a2096455f4699913a1a5e3d288968d2b068c5de81a68233062c0c68330822f046408b8b908d271ee43da829682ef05dc13a46918d7e0baa347c4cb099209d2346c03109b11a2e53b8b8689e70f94279425b970609a404f825a8c2f22743d888968b97185c2ea44d189a2172a26cc4d916fd1a26018816f0bb51a1e18d85e48d0b22cc5c1468396fe021c068468185f2179233fc595026e067c5e481a08cfb07340e8829e89e7029404384f2831300cc0c485da8cf71cf42a746799e2a3c5c2158efd1dc23ba217dc2f905f619ce50c89b68ce3150c310853c8cd32dfc06b8baf01a5199e31981490a65199614f84e7027a14e232fcee51dfd18ee7728ef88c3f3afc76a461b86423aa2305ce931d51155e7498eae8aa7155c2a946099bf6383a303cdfb1c2918162b08de48c07373c6f246019b9e37aa1c3c3871b7d0b7616e8d9a8b7b360c6cd45a185ba36521c7cd831b290e061aa860b1d810d5619085a11d550c86190835507020e3c72f432186423a521aac5bd06aa182471245bd8b76181c70845bb8b4618146fe45a38ac2180c6f345618ac218046e84561870e15846e0438786fa0e1c6d5437d85ba0df46cb42dd86b60b746c2402d801e0034157804f07d200b22a6c40f148d01fe1598089040201fa25dc80903b6168a24bc8c90e4d125625d849687eb12ec1fa40b5897602d222bc5bd0b750f2e2de83ca861316f4184405d8b7a0172144c63b051107a633981e8877f19c424a43458ce2115a170c2e11a2a0d142a68d2a86b70b841ad83bf1a2d129e30d84a688cf119c30f465d8c36187a32dcf771f0d19667bc8f848ca73ddc7c246519eb63da2327cf29077919367838f1a8c973c1478d46499e0e3c62323cf051e31191676e8ef28c873b7c77846419d6a3b2a31fceb71d9918f61c88e9e864f386c19346399c3a0c9a318cdf31c0d18b66f88e068c5737cc70446299b8e376a313cdc91bb9002e0058db68c4b002c6da42e18c4a0b84679462599de341218ecfd906390e367eb831c870b3f647ee43799fae3f72178c2f11b3d0d1e1788d9c80170bc40058da085eb0d1c6c342f18c4a0de41c6838505ea0bc46a84625868e362a311c3471b110c767ed831c85af3f3416b44a79f7a129a30fcfbb094d171e7dc85c68c3b3edc2e344679f26119a30dcf9108cd14fe7c7853e8aa33e3429f45299f1614a21decf3707790e4e79a839288433ccc21085511e7d10862108f4a8c173a9c2d0c3211d210e4673283908717398c1c543899cc20e222a9ce5d07010c861c785a10aa6) (q (ReplayFast.packedGroup 6 0x14c1ca48f396fe03f445148f18e862052368cb8714b90bc636882f111de3662178c2f11b6123be6d18da517a236423b3ced1131a3b3a3b2c17b0ba508763b28767054d080e101821d052d23b61d88b8491d702441158bd30451239e01d8029034d238e50c893690d711f44354685857a0aac15181eb0d09225623b87ff890211e45c8474196fe122401e85968e7b1cf43a08296845f074c0e78b9081971ffc44a822f01950c3e18785b3063e23865ff853491bb35fc2de8dad1b5e07546c8838e8887110c15148db943a26ea46cc6dd05411b6e17487ec8843108431dcf111e2616c477a863a80ab1b6c02a8b808ad322f42b44815932a28d450446319bea09fc6fb462b8c6218ac6fa8df71bda37845ee8dde8f7328644c48a128ca3004400b8331062e129421645f98e7a1d0417645a5825e17e21deceb912ee3aea08dcb81066212a408d85a480b314340d281a100b2139a1c4c3bd0ca10d761ae8388868f0d1c6d846d185e236ca1c8c8151ecd0e2e1c586d107223a823d3c38b1d391e5e1c58e9a87273c9c1c945b58b6a2e123b6c87f05460afc3b6474f8dba0a92377c5d104ea13443dc43d786960f5c3a746c18f4e1e5a29dc6c101a107165758b85063e16d429941c383860714377853a8d3f1eec34f434990461c1c33d418986920622340c4c906361a020b7c04d02dd17ee10083e50bf50d661ac8b8291af13241f0831b068116f631185bc91ab0f34252831f0869234e5c0809b01e923461e6876e919f007c00c83da8b1716442c58b90919b2cc42ea48cb965a2e1a464cf25072523165c38a74918301442ed48bb8b1a150428848b9970e260c598881f0ead22d65348b86915f12b423b475b970203d45d480f68c9f193c328416f82de1d6a453c3b5111a2e42410c37d104212440ea8d90884f2e0407a8bab084d08be035806f045d228e5bf808d0add206e788842190363c8421044199702014c20c489580ee01f411747ff80e601e411747358ffe1cd2448c8b3112d223e010801f021e2dfa446ceb9111a3aea0b3c16b02ce03d21dacebb1d720ed45c243b9876a0ee45c8488d87722e1238acb830e2a21ec2f5c5e9183617aa445c54702861c42444cb81057203d2443c17502f209d2086c6ad021a044c2734075845601d411846b39706377c2df8de91bfd0d6e5bf8cff06b5136e40a86b284cf099c26d457f9bea37dc2d5887d17250d86080810306c20f122bdc57f0af51676702859d1bbe37a23dcc317079e1a02396c9890f71078639686ed054d07760ee81e11721221605185dc910720547b24881863e17ca43fc7490e8e0a5a43ac09110e7024c33944ab834a0614255486d86020a7a435ca211415219602480aa90af215c14f409381262dfa431c003089a0a7a430c04901ed217e0a3853290bb27cc153485b8072034a42cc12f0455215e00182a690a704ac11543b7876e2e42428c0491701213e01c829e909b040416f484b865201b40784849970203d4055809b108f01242734845926e07b412482a69087289c0694841970203f404e80f4907f034403980d28ee70f34252877283b7368c6d281db03c60a7a41ec0a70859068e0d080bd034502fe11580bf045d1e360a6878d0a6d20ee08081031721049e0938839827a178241bc13b053d20d645b86988f573db4329865d05ae3dcc7c085510c3a10443d047a38a8a0bfc28346d580f201cc11446b5826e168601a845982f206821adc2e106b61dd468743879442103c22c8a1085cb0b2c1534139827236445bf82e519fe16842488791070d17162e286d50f563b2476d8ec30d691ac62e286b0894f1714253464f8daa193a294c5c50a51108636a84208c4704e431145538da2154a190c1390da21e8c1908eae87131b441c4438b8da20e2a31ec6d10c790d1e09c834685eb04e417a42dd8f4604e416e42f182720bc21aac1390da21e8c1aa461b8f4604e4368861a8c0b04e43d186048b4704e43d185a287031e8c09c86d107023b52415c7a3027216822ddc7a3027216ec707482182721e8c1c3437d82721e8c1be435b82721e8c1ad42e182721e8c170456182721e8c2b08dea8c53002c31446278016189a32ec5c50cb9119e2e284668a7f171429f45518b8a1542328c7ab0ca10e4e36a8392877b1b5479583bc90371eac7ab48158f563d62407cb7f08f20352405cb7f01fe00dc06b480785720f722b3c56715b22afa402c73f133e2822400c27506620c6c21647fd853e139c180850a830b068402c81a4830306040c282748ff3159c56c8abe831b062c0c682748fcf123470147e5881e28d45c2831f08591f863e184c317211f7e0bd81a08fb722dc3dd88968fab26e461789ba8fa7263c4c882968cff00f433f47d196fe11fc01980d08f9f37d41418df6889f111c2278b908f9705d415047c9916e1fda3e3c2b905491f160bd82a88f870e941d38b908f7b024404989b68f7328645054269811a09a411941a9826e06a226ccb7f007a122426c46f38c2a1bca0d4c03d0b2a06a2102c81f104a2e0c10282b705511ede7528b851d8e3b243dac3ab1d5a3a3c74b47b39d863b141d58e8f0c151eb616b861d08221e821acc8b3105a0d62312c4a5079a10b2005c1390c4a002c0ea8d9080170d1c00547ab9ea21a2a09ccd450272351a2e2c5c517091e8e1728b7e8f433f7c18e479f8e7e) (ReplayFast.packedGroup 6 0x146c03884370a160b9c30c860f1722112422287d5053e024c4054a4d9076034a524c5190a2e291e2a387ac948b24ac07c4a4385620aa2274c1370c2a1ac449384e8948304dc28681850a4a12fc28c87ac8b4316542d04a3f9c2e0dfa51ec1f30dba0cc4343444f889e10ba480c51b12a9149e7b689010a4e2552172c45305c928e64be86050c1128de6d6898c94632afc61f4a2f8df60782515c68b0085288e0ba8122927f0cc449f4a1f8662286e36e89968a4b149428b8954942b2e1c52e4a0f813a114c2174a07863e0cc43a6893e940b12ec6d2481d8e0e2072501cec3132527f66928d23021e27cc4fdc2cb043917fe38785fe883f024420f49f5881e11b450849f1943217c226dc79706ba136a4f6c03f007a24ba4f5c4451721207640e879e8657207419549e9814610b22acc5591ef9279e2488dd486ab241455f432186420d5476249e58922180a4f1ceb91d760ef44b98b928b8f1acc6ff84910f9e076a294cf091e161c6417244118a52171c20849e18f9e1a824a6c94d0c3d277e74c8eac85cb27e417249dd8c06252a1b9cec313263ba20aac15102aa06920d0c59506e606821d8ceb907623aea4edcb8506220e8c1ce49d5933200140f0497d9b4636940ed82c910211ace6ea8ddf0d6637a44be46799dea3bbc33c49d39c260d7241bc4911baa37a23d6c43700e220da33ccf010c9a19e432788c90ca6220c7b98f810aa21eb24e8c6131721016e02a805a84d707ac307826b0b35156e18b85e48ab315642ad829e80b304dc02c470181a62dfc01b870101a9084e10982150a11062604e875a809b01340c449cd814e03c24e5c87f1415271e365842493872864509461b8c360e0430f89c187563a3a4dac60b0c3d26b64f387d493572c942ea49a99162225a4cdcd911335269e0fc882f0541266e415899a93471c6414f899d9e121134785499b89221e4441047b39d4a2e1474c8ead0f65218e7848f0b0e32218c26a48119012204415349999bea256c6fb4997825617824b0c2c9054d256602a87f0808704dc3b3402f805e010a30ec61d08211d9e30c8b2d0a11136e3b3896109b51e864b087a09043256467688208f5725843d545c58ece25842e2413999da256409c461f8ece187a190c95919da387c19046458ece1912211c76708450b7667682dc86ab33b44ac83548c3733b44ac861a8c0b33b44ac86048b4733b44ac85a2905733b441545bb99da25642dd437d99da0df2170cced05c112464ac84908ac3256467685608c532564314400b92b2002c6e38ddc85af258416b441192c210424c9c7671db1263e4ac8dc4931b25646e145db8ece3b6a04cc0990106177212dc50d00b2146c12d40438086176a355c6d30db500d643386aa805b00d40164987825a17820aec50902ba14321c0c9590ece33b475283808f5b258423387ac930312346ef497d9c02372c301497b888a0a7a4bcc27b17211b2636484248c0f181c1ae4975807a04b44b8c595034125be097890688630c6c218496d8276031c14f49699166206430b4125827a04942f04967970e26244664965826e241a4b1cb871312175430c8137045525867e386351f91189e4ac8dc50c4d257e6f7859c92bb053431a8a9f0e21256e141827f053d25666dc81f91b751f9e5c18de11bda1f9a4abceb912de3aea4aac511178214324a9c2670b852546030829e929f02342e1494991063dca0bfc489129105de0bf8176929b182c4a5c6090aa501fe05283d300fd252601c83768f8b10d45dc8436811f2dfc047848901a91dae15c87c48ed33494691876b0ed22e4a357ca3b0d5d251e6768b811a221dd41be435b99da0d6a4a2cdd51bd2240a47cc0a711f1250e3cb8eb09283148449b46e98b061ba249fc275014a10b249ec3c104f21f0a49dc9b5186e26e249cca19137d24ce0498091137124b617f85731782144222cc03108b10b9622689f305c924ae01b803b033d24a631986f9080e2e0a436c03f007a24d2358cb7f01fe1ac241ec63310790cde43683db066e0a7a493c441013a17da19bc4e7066d2496053891c92470d746ff8e1292430f3c13a491d923a10b248fc4c1086524765f9842e887b01e414f443387b610f4219809d053d246e0f582a89233018c07b41238292048a1aece1f06b9154e70f855286ff387c1bf46399c3e18e2193ce1f064d0d5670f83548c37387c30d43819c3e0e0248bc615026e141c5ff8508922b024c59889b685cb0b9414f41059702041407a430d861a1792489cb811113029c44446b196fe00dc3344643848e09042e14071886e01c421644db9d2e3acc488863f1db6190c77686471e02193c78a86531192136c35849119d661eda35dcb8100a61aea045c1370dba022c115490f826a151c28747a19dd23c0c326864f0ca6197416b87a1082218742a88f811ee6220c4648f150cf224362d88ef48deb380c2ce85bf0de9242e5c0805301f1242638c84d50006139a483c6150455241656c8a7b0d16142240bcda3102e3692481c48d1bfd240628e8f6c8d433ae475d82e30e7106ee0dd81bf0d41226e44d88a1172523fe00282a6906b209441a48fd811a036247dc78b0b4e02ee05d853c8ad31b4c2b448f98572095a04dc09b084d23de50c85f090532e141cf8bab0735209e4138829052d1dee75c84e31d75177e3bd88670ff6177a47acb850b66)))) (q (q (ReplayFast.packedGroup 6 0x1ca41c9452f894a131a293c8dd1319149676289928a372e1c176451982ea25d228bc7bb1351057e0af8b908a2318cc18f84a5140e0d2c49f44e982da12d438944db8b2a11fc01e833b097e0f041bb449980fa10ba24acd251a4627ec087446991ca27cc49c43fb8a222ef428543f583ba0a7a1c8c70b13f21f52155c2bf05550d2638b834886c30a5c0eb86da858f0b2c3504293806a17b205ac0b50aa5096e002821c829f053c5c04257939a2e020aac8870541053e05382c701e104fe4818b8282370e447b940b593ca1822017c11b029e0a640a78b870b6a046c09f868b14ba00bc05a8b830c6605d4149817906621fe44aa851b04ae029444386870dc62e120a7c02f170607ac5c38a5d005e2e0c09b85b5027e1a2c319825b15b22afa09fc7bb023502d605a87470e922e1c176411b8b6a05541fa8b87005e2e0c1b0817502f21a2c3fc833103d618cc5348a5d06ba255428c851b027e05d40bc8b830c6629744aa84bf026e0cac1ae81eb023504fe15282ad0f3612643e2813f029e1c021fac02f170e05543458b8303d618cc2da8a5d026e096c56c8abe86c32e0c0f586330b6a23dc1b08b810ff228c4266890111f105560178b830f822e1c1b081eb05520ab40c183f5026e048c0aa82a10cae2dfc279868b06562e445348b85093218cc18f86e3140e222c3c184730f8a01c44bd43f5970e29721b0c8f71702016615c83dc805f00bc5c3836114ea29cc1f983f500b20f941f0888680b316d452e81370d160d7419587f90a1a01645c243f5805e2e1c1b08a7514e60fcc52e868b07ea2dfc2da83fb15b22afa1fdc3e1026e143422c851b143d0fd652e835d026e0cac2da8abf15b2143402c8b8487e721fc39643618f7600ba1aec1370b26184c284432b8c1e150c28543218d6612346ff421f806209d205aca19141500be705802f016a087c345832102ea05e419881370f8216d43fc83550a1a05743098b8500b32dfc09b85af094a292401b819f03ba018402c4321826e3d740b687c11dea35fc17a82f1131e189c2da8f891e3a23dc50c8b811a221fe4508835505c2245c2868527097e103c30988dd1f663b842a28b7f131a043c1e28dd902721c043158dd5064e257c70b837f07160b4420582b90dce1acc243813f1c263a3c78484da85a303e4420892b09cd088625489e8843f2e1c52e40b5816a2e1210acf091e1605462248451172102d6345802f054207e4368813702a207d45c382a3030607cc221831f0b6612943718a3d055e2dfc041803117021a5406682cd05a229cc17680b50a2e1e7c04980d101ae117c2fa80ad08590686404869482a32e147c48f1d005e1b447ae8b8714d23db47058d7f05ea0bc4313898f11ee344417088dd131a376431583270886377c6f686f51c2e0dfc1c5813705462e0415f8b7f0eea04e43598e1306ba1e9c0a98e8f1d2e3acc31f89110bb619147d9840b0cf2264c67f81510341072605b871083433bd46bf8ea50f663ab42a985c512ae0b8c1d889991471054e01e897082a307246c8411b8a8a1464198813702ca2dfc08d868704ea021c040872109ce11e401b812583ba067a08dcb7f02ca118423487011492033e088810c81070d443b0406795b2255202cc4790e0100be0b285b514321a2c3688137005e11cc2f88a111702103c02c8e0b1afe0bd41788627131e28645c384730be2344417088dd131a3764315832714162e0478e813708163d747d981651dea16d47c48ad90b2a05442c98abf14d23a3c33687c103b229cc1768f6d0c7a19dc5bf8cff05660fd424a88070eea20846ef8dd50d66257c70c8e1306fe0d743cb8e9712223acc2ed863f0c8a19e44c9851700ce3c747c483fb1dc2124c776813f1e023c244944067932e142c30a806707e61b0c6c8406796fe1dd467f85951d1e164c7058d7f0c1e20ec06a80d3043e089c0ce8df51b96368c19040598a1214340ae85250c26054c28c866d0cea19dc5bf899708ae125441d805902da0a442dc8841108e03e202cc1370a12184c48b805903420274249813f085d00be3688b870d1605942da82150cae11b423284750d0e00bc34386d1026e2e1c03385b5055e05e45208ad9157e088453982ed0ec6101c38b85fd0f25019e51e8067026e2e1c2da8ad902a22afc3e0822114e60aa43b18b85063e1efc174840705661c5c19585fd04ea0354119822b12c61c7c09280cf00f2183c3aa89eb053d019e2868525097e290428c8545085a221c0338720805f2e04041813702f200bc0aa8a490a16183c5bf80311499020e51e852f0f8205d414888870ace22140518525097e020c08d42158da204dc3458a1902ca17c45088b81081e0d847058d7f05ea0bc4313898f0be2344417088dd131a376431583271422103c5c08f1d026e102c7ae8fb3170e059477a85b51f122b642ca81510b262afc5348e8f0cda1f0431e867716fe33fc24a88070eea20846ea86b312be3864709837f06ba1e5c74b89111d66176c31f864509d23b847768f010c9a193c3d5888311923c547848f0b08a2112441d849301aa1c04285821514862e421b0c5090a1a149425f8a410c2614643d6829116fe0d84522499796fe151c1b087009253193478a864f1192220c3d545178a2e24a430c850a8a5f04dc2da815514820aa456c82b1157e1efc17682b304ea265c092852d0a5e) (q (ReplayFast.packedGroup 6 0xdc41ba8596824f049c50fc313053d281e5c38825140b2cc441a40cb84ce032c14f49fb8a06140411845d7944a175a466cb87104a23322ebcb290bad27ae52e8b868183030411449e984fa08a2399cf6d08161cca2ecc36d06de034a13ec28104fa0a7a0acc15902b617624adc1030985255e4bb8b92928f023406b40cb811a032a04dcb8101fa026a49ec0ed023a0e5a488c1410a8e1c4247fc0ed023a20a2469c3c50add22fe25284769177048413348358baa31123efcb8101fa234a3dbcdff06fd1eae43b88ff12b517a638e85e88f432dfc67f89468e27006c00c801d0e251d7e76385da8ebb252c2df88f882bb05742d98b848ceb23e430285bf1295187e2c1859c800f278c00388a68c3726245c345b98696156a2cec1370349147637684fb8f9e1912266c9ed01ad121635082c90ef50d7623c86ac8657160c09b87de86430d6c1c7415d82ba26245c341838ebe09d20b2c6a10dfa229a004ca3316ba22fc004415d97060c840ae89e902ca2e0c19086d113d2057434585b5170e16e45ab835d090a2b6455f84570f8220cc151856d03060fec19584cc890b0d745c3895514561d740fc883305da0a940c1832b090a2e020b2c6d10d1616d45c3865708ca05945ab84fb15b2115c419856d07f6265c26644fb8cae11940b28b8712aa28ac4cb875d170220cc24282ec899b2e0439f8676890b1d0c33b432b96fe1b9c23c8996864305744f48b8318062e1c335817b134e160c021875c82bb2dfc2da89e9170605742dc8b8682bb16d45c18b87099a0cac41984fb1e3a12145c189e9099a1b447ae85b111720cac0fc86f31dc205947058d911afe0d6c1c782f51b321d946ef8dcb1ba637a419089d305e2375c6f6859d147e1e9c7528eb10f6e1ecc005862b071618fc2ed86490c9e2e142cf8b87106604dc2058f891f661a2c4aa815d06ba147408b87ab05da220c47888c91a2233fc78a81391e0620d44808ee88b7320bc5ab85d50d16186402181370b061eec1aa44fb95b2115e55f87bf05d90cae7058ddf1afe0bd41788485170627a426688b91b96375c6f68d911b320d6c1c787651ba6167451f8de90642274c3d3800b0c560e2c368813708163d747c48b8716ae3ecc0b285b51e3a16c427d856d0d160fec45d850906ba0cac2a285950cda045c747867511ee3a5c22b8d1119fe04e44888eb30b723a9441a863f1202182c2ed881d0c92193c3d5888311923c547818eeb0c36187c4ab897c899b169c5c24485970e382c2da8f1d13d216c46bf82f51b2236646ef8b8305e2002c7d989eb1f120d6c36888b9071e3d746e58765081604dc6eb8dd31bda18ac6f4859d064228fc4e9838b0f4e12140fc88330de63b845c28ea50b5e3ac431f87b70bb61ecc324864f05421f042b384cd14d20bb40ae835d0f5623c44418b811a22232449e8f15054a3ab478182b113f512167058ddf1afe0bd41788b8313d227ac45c8dcb1bae37b46c88d9906b60e3c3b28dd30b3a28fc6f4832113a61e9c005862b07161b4409b840b1eba3e247d98b570b6a3c742ea84fb0ada1a2c0218f6d07f60d7419585950a8a151c747810f11ee0d5474b8b811a2233fc3e089111d662e1436f83c5027220d431f85c10e0224042ed8485103a3b843d049fb9dd2229c50149eb96ae300c0bd89a70baa160c02149e9805e169c5c249e18dba0a824e6c037033d26b60f0800313310c7605185f685af0b5c18e49a98e8a19da4c9c09d01ed10565c188b1103210524c7c37f0715263638589ac889b085c42289be87eb11341fa498b9e220e4a48dc2b7123526060bd844290cf1e9c75842c7858e1dea20acb830f02219c20a496d800e2e4a480cea5170a3a644808ead1d1e0eac501415f828a057a1c6c96d17010de61bc838c882b105460b823492f7349410e8d2292f30cec45748358c06252c3e78834855705b4155497585c20e3a2e3cec70f650c8619085c71bfe12440028a2e92e300f423f80d0822f349408b8d2287eb114c22483f48843197c210413b82760c44217496d814603da4b1c48501a9251641d80d4927b2dfc3ba8d7f19fe20846e5860305ea36641ad838f0eca3754300832113a63a5c74c8e8f11e620d2494cf031e29240e02384e683bf368c0ef8da49203155c2928ea50c1523e66e585a3129626042dd48dd943224e460a89bc8f8724f413b87c2918f37d46fb852b12f12196027884787820fba41acd7f129616ec3768645940a368a31ccda310223692045c015001a022a2d2c4cb03e616921c5c63907150c9e193838a8c7b18e431e4385864e18f216bc2d707090de616b83788bb7176c322481d8bb63bba3d9c5db1dd90d1e1a3898e85e30bc44c7437f9c320dfa3b2cdaf1319107e23e841e822b2dfc01b811501ad06ee0e081ba8e5319ac3b246db8e8a20d2220c4410c660f34252809f063e10e2357c98b10391a0646386ae87af13241eb43cf879e1a022fec07d12d9080e4a286b283b30764101402d82f200b22a9c5fd0aa51b2e27c8abe8bcb2e0407f8864884b1b2c21240a1810e028212dcd251a46096c087430b861617922ddc5bb0aa515662ac8f7a8d87206444b46079bfe181a33cc61907f5186e30d861f0c62278233bca35138519361d9839c8c4f124430046098c0625f424845fd8c0a123430445f594322842222c4450985171636387d48a87) (ReplayFast.packedGroup 6 0x16ec15c83dc8b77377c5c1800b0c5a18ac2df8dcb1bad168e2d185ba8ad716d42b58abe944f289c06a45bb8eba16ea429c09110a5226608681210a11224e010801904ce02340f585c281372e0415c809a9033224c50541e983d22dfa40bc8191132205a483cb8705d91d5e0fc81eb0eae2e0a305c091120d02ae5c283af073d01060208063015514962928ea50c1522be23f88ae95db0bdc28448e78b660cb2095c1750256239a2ebcb7f010e175a574c2f106b6188a573c1430a8e14da091c6e1024609d2571c66b054129965328b8495c316d402a832c939729d453989ca90ef21dc1368b8295bf2e1c4c188cc95bb3a945c2863f0c8227043cb4a3d8e32267427f418183ea07cc13a85d100620602196cb85094a0cb2160c6dd05811cde5488a3c8bd32d5c2f443c385720f0c0bc82a887870ae41548175110e0f0c39b4adb82da0faa4d5cb47135523f607e88fc95ab1efc3bb45ad823e00ba21ac4350be602a431a8598862f014c18b85ad069a0e52568cd910b9a2aba566ca5b147d2b2e3f386f51bda2b1e2e98dde92072e042a28547078a12a407c88411205266e4cd8602923324641d048118f5a14f20dec1c1037a204209ccd1117022dfc3ba8138958b0c4c2a28a7695870e1c06a463f8c7e3a947584ac186b60e3a0d2c4f109fa069255ec0fd013a03ea55dc21b108904fe09f89d281db03b408f8436955f366451b4aad88de0a82555c4cb02511a5e4588696937326fc50e89b88e5305ec4d387291705273615682bb17210d76240835c83c7078c4e6444b889610e2444cb81095222220d1c0d3107e068a4eecded1c0522a631d87ac8bbf1e042ef481393362772406cda31b4a20344098b92902f229444b4725902e1c92188c4a506210d6644c88a884ab18d40a6825506b12aa60248396954f2e1475286a10c8128365068c3b14152a9609b818494fb2e1419d8a7c82a704dc0a94961964e2d142ea483995ae2582094c12910712a8e2dc8b8486170bcc185430d85e60c32550cb8714d129ee47383ef00ca29ea532c31714c922a64548332953f2e1414f83bb0626139254ec8e90b712a6e2328a210be113b617b84ec953318cc4004a9788fe0362104c5ed0412166254ac2af0db9254630c898910690316062895094d700cc0c049618f6229aa392c72512c2076a549c0930fa6153a448c82f11212a460bc8442811f2dfc07e808e84af0ae412b4a8b92fe17d24fbc2bd11620a8a260c4c10e7517261768b868b131d1c3a48b8705d912de03a8a4e808f011c07c4343896e17220b8c589068605c247acb8509660c7c47a49b99372024c068493f910e0a823d7c6dd05511a463d786908ea728e45e688068e770a7c273873a820f09e408346678c6624fa235c9bf13ee11aa0e6c133039a0692197c31f0ccd05c60b887528217042c197426983d609a2531c31f1515267e4878be1120125ee417851692e306fc0de877512f62e022b6c56d170d1a4e14b86d30d250d1e1a38da305e20bd46bf8bcf1b49124e50e8492830300440c042e385c62e1233bc97f0ced0c461888b8490f725c45bf45eb8bd62e0a177c33905dd1eae4cf8a6287632b7c1d846b786a21ada0f7c87b0f5502860f780a0951f007400c81da951b008c00f81da951718cc2174a89807e0342543c8e9005d0436287810d034929fe53f8b85150b0d2c1a886e106961b8c443812295032b5c3d48abe94ff13cc5bf463b873e01041ca457d826e16542be43938c760e4a53ec3c1170a0e745d6839e906b20d45c34a7b80be069a53cc61505f213b253bc53d178e14e24c0c66b130129c6018883e8e770c041fd410d830a1cea085c34f1709033e08680cf0216139a537c2830b8528ae262866b069e28aa4d4c2f90a150ad64bf89a8820f0ad408382de94db04dc3c38bc9033d29ae6218abe91832e142d98053118223d2533c40f094a2822177c31905dd0d063458340865f2e14252832e94cb2e1420784e5175a0e7205dc0bb0a65298e419879e92d325a414f4a61863e23ea1f1c29f05fe0f8a01ccb7f007203fc0694a5f8f9e076a1fac45107e9264e5c080fd132507a604480d483cf07a40f340cb84ce032c098823089db04dc27648c197d60e5a245c48b0e5506060c088c094b7374c3f38def0de910e63198438907b0cc441e4a59970a0c7c25288f501461b8a52bc4a5063e01c24f4c60f13d1208e411854e8d772e0425686ba93ef081c10587d492db27bc0a889f712d929561bf85d30d6506265c080fd031116ee6f085ba94a723a44df44af810e21e2117c4af093a08ba528cb811a221dd44154a4f898a139c3744a4d970a0e5c5f7839c8907120c5bf41a38d2a068c4a84a4583ea17ba395c5930e55290632b8663172128f615c86e1054928e60f587c691f333fc5bf8b811a221dd447c4a2b8b061e62512c019003600742c2425b8c62096a361c7450d8525a627383130a79255e252804b00a20cc43d64901826a151c28548c7810e035a450c97312ad21e609b822a8e73231c1d683b687770eec39c47c3826a09fc1144109873204241ca46c391661b0a323c74512d116e61f085b88baf25c45bf431187460c422cbc4230c8d14ae43c82a686eb0e8c1d48374876f37d46fb852b133209ec1d983b6876322842eb437584fa1f0a188c311073d0b8e501890107620b8c4cc894a86e3))) (q (ReplayFast.packedGroup 6 0x6e43bd41bf837e07043bd49858032006c35047dd94d21f743f587b08fbb05b45bf8985170201542548993104a2cc434586f90fba13a445dc1cd0e6216d445d4985918a29cc1f949798c6a12c24a8c79d053d22be41588ae924b21fc3dc49218e0e26143ea48e791ce2e12313c6271139246e2928ee88db7366436d48af9bc222bc5c14919940615c23d8c7b115ae2afa485c2c7136923d6488896891d7219c2be44f59d2e13d2457c9e7115d1d9e4f38626829718cc0a544f589ea1d9a463cb85063e12cc46048bb95b22afa0bbc27502ee1e223dac4e70d891bde5c18ddf103e1bda08ec11d0a1515f62e387b50af922be6f4889d891a248a448cdcb0de90f564bf83d4910b2dfc07e894690f716c442acef51df913de5c285a709ed20d65108463141520b657b8dcb14b5136e74b84da8c7f015431f482197020afc485481d8126289a2abce990aad031e1e989208183031c0604803871e279444786448fd30aa45e682a48d431a845c241438a8e050a3efc35b15a235fa0a1c1430a691e9618f8633096624922decd910b791c9639289e48ecf15f433dcea51d59174e1cd8bed072d0cd65c084ad0bc90cbe10c8274852b2dfc30d8a2b14320a542f8867a852b174c30d82fd140e2e1c5158a19103225445bf829b095e20d414a832f09a2282c3a28334865f04dc2c1832f0ecd0cd65c0804f0669174e51585d3170d19ee5c084b30bc9174e2e98b81131223da2e9c17b0ba50cbe30c8b2d0b3622ec37442fd863e169c262867b0f4a139c17e87df170e28ac19747df970212cc02480a712310cbe4c488f685fb0c7c2d384c5065e19ec3d284e7069e17440528b8705fa262447b47b3947e250a17ecb8109660ae417e47a780920e823d2ca2b0f4a026c5bf47a5970e262447b4797881e1294508476d918e2dfa3b2c60f13a1011e5c080ff008d1b1626289548d13160c2628954885316cc18f8b8700a612cc34482bf0d1629a45bf87310a720c3c2a284290d891a261f281470dc6051c19880530d122dfa1adc35b146e1d944778ac0897b12f41f1473d95ce0a7a394c94b03b6279237ac6271246134c370c48d0c051b6e0ea8a368d6728b450b8a128d3307544f2469782da246a188cb8506760c42349c61511d519ee2d38a768c7f014c3f644f7863e12cc27b4623947e2b7227bcb850ba213dc13a46039bbe2792300cb83116216622edc50f17c2142a2e7c9890be90b861708a370eca23bc4ba45bd95f636643b28ad11afe25d22ddc36713ce17346bf40978c52025a16ecafb05b915f676487b28ae33b2440e45619d92176a293c7a70c7d13d63d38eb289db1e5c31f44db8f2e3aca1bfce0106fd134e70089d2868f0d1c6eb4491868e3762005c34700150bc61788dd6886b0bc400543c3904218021c7c8210c050d9e4108dd486b70d6c2de436586b6188a170c2e10b790d7e3e28434868706b45494123910e048a19fc73d0d250aae4d58b8684af0cec457418b8cd61ca2094c4d3031604a2113c2c30685086619f8a6a840b29745c3420394d22e1a100c3e5110903be15e80a901de152a0d4c717105a19ea0c7cb811a221dd42b041718bf2224209ccb8506760cb204bc62b092101365c28a7314ea01345c0809714ba1a2c23f803d10f620fc04984db11d20c0c59889890ce5025e3b1872c809b0134534818f027205c40d48a5d170a2b5c5398a750f521a2c55f84730402080c016803d05de11fc15c89890dc20aa41e188871662025c363867311d2136a101ce0b11ea36441a38b831bbe16ec1938a3f0dea2b441ad8622827306a40268a69031e2e1456b8a7314ea1ea43458abf0402382c101804d14d2063c5c2898906b6188c178868b14ea29cc09c835b0c46173c568413995ea1ea456b8abf0b6a15f4293835b0c460bc457c81eb15b623dc09c42039706377c47a8d91068e16ec1938a3f0dea2b441ad8622840316d42be41a986be0d941b1836714ba1a2c25f813711fa0e3c284822709e901360b8804d0cd61624396404d8352013415f8171179a1ebc56d821914ba13b20d4c18f02e22f341ad86231b220d1c1008d91068e05c40c786db1a220b843118ad115ea04e457c898f0db63444170862315a220943d28bcd0d66080c6f088b10352262450c8967100627d442a87f700aa095a100ce0b15e20c9c51f8ad11bb21d4c57b4171831e15c40b686d90556081444e87a502da1a2c53a8a7315ae1db434c86970fd22e0c55f81ff040205c22b8c68b031e1f7c6c88347031e05ec2b886db1a220b843118ad115ea3764565838b027229522b8c18f0ae22b441ad86228fbf29a453a8a73170a2a042da857d0ae22b441ad86228afb209444e86db10fe1a6434b84b3057a2e0c3ef85e513122b1414f888b166218d42ea457195d2382c57a8dd9064e28fc51c8af68a4f28fc1934491959a0c9a0c7c18f06b6149a1c7c68b14ba15ca0c7c9791c1635fc17a82f115ea37641938a3f15ee2be415c83dd02da36441c782b907ba368c0c7819114ba2cc44c4868b151a15f42b983c512fa28642b88244871f12441ad838e92f32e1457f8519005a2c0423f833112f12c0639687490e8e0bb257fc29d02a52bf65c18de1091a18b257dc2e10c452be66ec8dd512bd052e0a5830e95ef2e0c6ef85bf13b92bd60058dd90c551bd66ec8ded0de92bce1e280d895e3) (q (ReplayFast.packedGroup 6 0x10467c484108c973e2432e44a79f12129a2b0c5610c95108e211864a8c931d7c32448f18ac219222b8c9e712bd1496292857091d71494775489194063baa2ddca8916fd10a630c8a8308510f762dd83dc8d330bb45c345d38b762242020c04117090d9e34c899a831f063c5c08d110eea0d9a23dc65708f507fe0ff8a2284e3174c5c2426f84e209ba2ddc2dd0b75204e44389e080132bbc00445ab9b96223c3e78812864b16ac19289d491cf283c27f45159b4636940ef851491c325845c34255970e2cc440f82548f4f0c7c50783c10f4e0a7a461c88705510b7616e830e8ccf0c7c25286668cf323a433c48c1813a25a245dc6e707f51e662e8879880c3221c3c1405780c2015a3ccc583098a1e62215cef508561ae21afc2bd05620b9c1af489183aa2242295cb8711750ef675c8ebb077a09bc250852b172522ee62085d48bd307042f448b3863e18ea456c9d90bd5119e5c38a6887070d9c6f442b787060ada1e9cf6d0816194c233431d87a60c72395cd7f0aa511ee23d872a8d3720945c188b10d35229e77a842b0a8521de0f0894c839b07344c5470390ee1c0a451c595125917a64c2827d114d178609781f30bc115562f48b8280af015c34a41cf8b1a142428781210aaa0a7a083c1cf020d21f6273829f127a0fea1cdcb8506320ce41cd486382da069a028cb850b6601441a8832c909716043da47e78dc604223efcb851702014c460884b143d099613282308a6b3bf44c2837283c337d46fb85ab03c221f419244b7826e12da218c5b511c20712171c53517fe14ca0e9cdcb06ca0bc41878a5b1bbe374c6f48b831b2235fc56084311d4a250c19b8e971d5a0b8c0e9439980c2067a02cc7c10f760162020cb81009201041cc46ef8a461bba376cdcb136a07044c286a113321bb22bec5c70afa07044c2899912451cce13788a08e531b740aa46f5857a18fa2b4c2e90ad11bb644783808dc307d436e868f15d91ad63dd8ac915ca2afa304cdcb0e3226743138728866f372c1878dd31b2235fc560833685c70b8c3048a0289d316542744627931e18c44314609838206fc304453f8f6e1b841bf451d866210b2274c1f303ea235c35a827488cf3d74205846688631edc3e787b706fe1bb432289e487bb0cdc1ee86270f220f0a10dc21b0bd50f7644e83379bbe37a45c189230a3a1bd2187c3650fbd0ade19b829e84ab2e1c5ab8254827312443f340a3814604e415b816d07b9031e13a80c7086109564c185d4828f00c406c413982722e1c5344139970a2e0c45c8b870e660c3c0a0868b14e629d425a853f0d5e1d8c48382550e5a0abc18781410d160c7c25881470b660cc44ab807109d21afc50c85d302720eec353473397062e1c40f863512cd0ea63c980c682ff0ea40bf453f97020f1441044679ec23e0439984670a7e187416b47e39f121f8a040c6dd04ea0cc40404337862a0cda441cb8714d119de3b18676902b1d8c40a48718c3a0b5a1f3c2bf07cd213e38b83428ed3034c451884e8aa33e242a843a5915a230c5c942d58e86282208bc11705aa1da21bbc3a5090e0dda323c8f105d90ad677083728147028c15a864703122e042598b848c8f028c4bf88b9140e2e0c5c2864710e2103c2f244bd8b2a12f2438c335151520e618c8a768fff075455747eb9dfa06dc1b942dd83aa0b723f1c65b0fc50de630e83788fbb3d843ee47e38cba3e041bc85510c39196644186588fbb220c7ba47259e063c5a325cf010c9518b67808f16886b10d4316400b801618b2314c6290c5918ae21a862a8e27002c31546cd8c5218aa32ecfb30cb9119e7d984668c3b3ecc30e43438126153a139c00f143506ce0d9834284df09cc137897310e2128427143c386ce0f0a10cc00d04311a463a486908d9323ac5c2436786b60d9a35dc6110c1a20ec20b464781462b7c34586350c8d19ee2c6850e8c8f16cc47a44df89be05a216ec2dd146d180621186488b1300c4442442991d2142a1f3c4b300a62af2051cb87014626242c48a191415028e0518a2b17090d260058afc861b33fc52842db8e4a252a149c3bb072d02d66ef80b48147028c5c34255881e129416d41d38cf615c20e6c9b5130a14a20a7c58d1075023e2ca808f0981028e5348b850296028c41c80a31706191c5c28b81057e2dfc5c084b300a60c7c41280f1013a011c27389670d1625e2051ca69170a2dfc0e680a3029e2dfc0b686b7063e16cc5c1882516620d241f3868b14ea29cc2fc82ed0ce21cc427c82eb0c02095401f862f0d2a20fc0e981cf0ffd028e2528b810d76062415f842901460c320e6c1cd0d9a2e0212ac73102da1c4c5c188b309ce13a41f8863504aa0a4c36482968d9b1d1439641cd96fe2e1402984b3057e2af40b681cc85271cc40b687131706139c39183f1000a053414943e787ce0cc437c8147061d0c3635b85b312061a3c1f88731028e1c8c371830d04e90d264c88348839b2cc44128a1913121be434584b509d219f40e687310d2a2b640ae88e913d9053e534814f0fd61ec209ccb850b6604e2300ca5709d1053e4128b7f00aa053c3dd8b3113121be434584b502da22ec3918b8511ce11c452b4359904a0d620a7c14f0e8a1cb20a7cb81029e12cc5c2414f80aa053c3ee88250fc62c34366860093570f1c46d498f9bee21dc6fa41c18046008435041b7836e) (ReplayFast.packedGroup 6 0x26c2738b81057212b45158a190146110c3e087c70e6e07e418c84c911c2259c319871114ee25745a782470b6a1a740828abf00aa18fc5648ad30fe608dc0f883d905a510765c38a7287f32e1419e804c86f3013423f8b85067622fa1a4c59706f108b618f85df0a92129440f87810ff622f424d874b045a0d5c2da8ae10c6a02a429e83510996147219eca7f0ee50726445868a831f0e2477e898b027f3db47ae840b027d05fe458887f0c2d04fe4a487e282672cc440f886907221bac3aa85ea811f063c5c08607158e0fe2026cb87009a231453983f2809b2e1c534817f0692165401e8b850a4e2e040268b8716622624345808f03462e0c40f86f90266262459884330a8a151c1e383c50faa034c1b1813e82670cf409985470392067a19ec31f09660cf4010883f141e26aa19ec33d003a0bfc0ae8968867b0f041e383c5053e19cc069804911d20d8c0ae83a083472e0425985e5014e026c53186331116139c21d829f086616b2047ca5d0d16023a0bfc3490b2a00f45c28527009a2e1c0bd8a69067a2e0425982fd02fe131418f85a71706207c59889890df2107447d858f0a8a068c1e387a711b518de2cb84f509b3193c35c84d8883b0cf43d48b8109660bf4262831f1706207c37c8ab70f16163c47d814d0a8a1ba427f417f867a1604181817f05fa23045c18635103e23d2047c7410d621074047462d8d7606e42484527970e262447b44d9919204e209fc31f0966239a09ccf6d0816129a026cb8714ba3d7470584d904aa028c6c8862d1a2216f409c8a3f17062e043ba8b85013618dc1a483ab1106102c6f085b116623b847b68995009a3c7467f8791027e2a2c4c68527081e3a9432285e50d92139c300864f094e232449483730c6610cc39589de8c5b2e1c3164637970a2e1c12a8b83132a2cc4441891b1702026c3b5863903f218da31cc4c50b4e10ec2f2840f0be918b651a88050c8d136626c83488c0b024c2dd453591d2085a248cef51dc21ae431685350a510fe65c08d110eea18121a4c349170e1cb43a48747120d0fde319843a87072e0415c84b3078a21221a4c3f7170e2624598838306923bd47058ee11d1e3c740518d9107f22e1c4c48383143217c43a98b8087f329742fa88f71eba103c5c08d111226029c2de875f01fe03f42488559070a2e141fc8b8714d10fe67b6863309ce298c23483910c720b1c2198d7f12ea15c451f84ed1d4a250c2e384230c9e129c46486b913460fe2219ca810d1612e21c1c3491dea382c1fb8ee11d1e3c740518d911706377c2df800b070a2e1c5988989103e240c7b6840b07060fdc5c18b87103e240c4b3863513121a2c7478e0b014636442df8ddf00160e141a48ef514323b8478e8b851d4a0c7c2c7878f0b4e23ec2a2814d021e285447b8ab9156e1e5c7ae8cff1a220c3c3ff83fd105a248c51f84f50e4e13b4211864f0dea3d742a48f6d10f6177c21946f58dd20cac01b89688707297447b8f5d19fe2e04688830f0ffe29443ba882d070628fc49184ed170a13d4211864f094e232435c862d1e121c6477e8391058e0dcc3938ea48dd31bd45c046bb9dc213d439386119dc21ae431687eb09a90d2644183f71d4a2e144bf85b11c163b847478f1d014636447b68b8704aa2cc45c18349131a0e14308825517062e1c5c285a712fe173c47b840f013613142f286330875184652e88f71eba0c3c5c08d110136102c09c8775058e28fc32089430b8e180432784a7119224a41b9872719fe1914457460d8b0604dc44c86e887ef220c1fb8b87132a23dc5c28b8107ee2e1c52e860d01361ac4319868b0876222c39d85af0b3e1aea306c8b9170510ee445896888671ae42428978880303fc07e84c087fb0c3c6c8882b07050fde5c283f70f4a2e0448d8b8687f3222c34543f7970a2e1c5348b83170e207c1fb863512cd0fde3458961170625c45c3881f075312cc18f891d013a1ac427387110a7a1e342d7859f08020fe439d83fb027a0ff41fb83a88803167c2d7831f0966220448f8433087e10ec2c980b7017217041af883b05bd0fe6306861107f210044a2497986e6232477e894910360f4a4b8cb8714b925865c0891b170d1e4668885bd1b2229441c1c3830f2220da460c4c509660c7c2d388fb118224724afcd9112ea266c4b888028b1f169c2c743d594320f524a6c5a7063e20a233cc9bd0cf21f52484c3ad12b51bd64c986f5108121ee2a485df12111c96494887b0e4924f641687b2925b1ab429e491b931227c213bc2770bd1240e5c38989140923d65c38b311312175244ec4f512460d6c35442db838206fc2b482da90e30dcc2b4894a8e270d1c389449189221c4a3ffc6db09211d7e32e84908e131d9c269c89d0c06134a2b4c1c1130a26621e1caeb0ad1046e38488c90236193c1e1441191921ae43168609082112366f08b83091a10d232dc6b90cb50de632783788cb7193c46484a68cb3155c48d455182ba0e5a27dc8f1121a1582253c9490cb2192c249887086f31ae432988c90c96252424983788823155c48d8efc874f2e142cf83a7073d0f0e7bf865b0aa2104425382d686fb0df41e1853f09f61eda1eecdcb07b90ef60db81bf077910c6575843081330f940fa809884e7005c0ba82728db70d943ff830e8cbb16f457d86da8aa33e0c2a844939f0215421dfc3bf0925))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc5c38b31170a129418f8633024610ec018806b0b89044e5c18b87103e2e1418f84e70a7a18d44b340cd8c662b9c408409f801601345c2831f0cc6195c45c8b830c6607fc53b8ae712d2033c04f845d14e20cc204fc04d11722e0c04f8b87130601fc5988b85094a0c7c263843912421f5403b82ed103a17ec15789bf153a048a03fc105009a2e1418f800b0cc6195c23e818f006e0334345807f1706057412a840d0836234406c852d0222044c04d40cd8d16063c01b8019009a002c5c3847d170a12941e68b31063e198c32b817f1706207c06686350eaa14f420980cf01b1033606685d4831f1a2c0c785b5009a002c5c3866b08fa2e1452e8b31020a01fc5c1815d103e09545f1840d11aa234437c899108ae2b643ce84c080ff110403f418f8d16013423e8b85031e2e0c12a81a1119e1e7446a41a1809a2e145c3818f1706207c18f84e70a7a18d44b3418f8c66110421d4185816e04f410f869480ff0f5c18f863300fe048c5738a85110e1e143c182b682ff0f5c31981ff00fe048c21d86e300c10416026800b0cd61ea456b81050b6a2afa082c00b009a19ac0828b83170a0c7c3458b87094a1ea456b8b31103e0954239847513122afc31d86f9148e12e20a7cb8110820274158844e820b01340058b87170a18cc0e48a75020904b601b863b08c2034a082c6330cd61ea45c38ad714e6129418f847308ea2afc21985b50a8a22a433b838281df277c32c89c106e503364c48b86812b18cc18a842f0b5a29da035c453085e01b403580d8811f165c2e384d881132b6456b84588017053c0518d91170e02545c18b8501121a6c18f8415103e22c411a8635009a0d5c0548625094a10b467f87ff15ee263c6ef800b061e1b5c0668a51106e1edc1c58b8101060cc450a8a2b14e63d7432883e5110e23147708b4716a23bd43dd81b90d6a05fc43f8d7f0a32145c40b808f1d1e227c7528add09ea1c9c4f1851308460dcc248818e819b2e1c04a8b850146053c044869b063e10545c1881f116208d431a804d06ae02a4252842d14e619441f28887118a1eec3c0822d0e2e0bb4369833f0f9200fc0d04095830a2e1c044814f170622e40518781103e01345c284a51312259c481868b0c6a0c7c51580951702041407740958346005c0ba87cb025a025415189f703e210c4299871106ae2a0405485190199068e5c28b87029e2e0c40f831f12ce18d43458989009a06145c08083011222e459882cb0662295c11082750dc6156c18582fb053e00dc1e340cd819a10ba0c2cb870112053c5c188b9103e01345c284a5014622f411a8357063e18d405487170ca210b41f2893f120e1a2c15787bf0da60cc4111809503890336165802f0b5a13c40d28305030a202406681e7060d03be18f847b0ee60d2c1a883cd094a1b8c3478887127e025407782a303e2064c1af414f809a2e14252831f03fe068c0f4804d170a0cf40a7829503fe068c45b87bb170e209459889890e8a0d644b386b506661a2c3dc86b304c2227c5c9825d0faa237438388e90a360abc28841e99702020c41e41a3970e053c56f88c513ae29cc492414f809a2e1404482cb170e0cf40a781331522110c0ba8331166212944c48a7f08ee120423c831f0c66199c26487c514ae156c18588e905f60a7c46e8093006e18ec22880d7022217020a7cb8103d61f1a099c41d118a19da077c31f127e0a8c36f80950586026e31081f1172102265c3898903462e1c04d8b83103e2e1402680890f7622c451586b501de2e14026820514561ad409987bb170e207c1ac87450d861acc44f84090d02161a099cb8104062e1c40f877306a2041434783a90c6a2332077cb311432259c4628a7310fe225c40b89c3113e102412588dd137623943858707054e10941764089970e068c04d8b83103e2e1402680891662240c4b388c50d1618d4515831f01de2e0409981750f960a8c36f8095058610c429b85331502151c2a2835d005e0f14474887301a904ce0268b85170e026c0d180891706207c4b388c5120603bc5c08083063e2d4431a868b094a0cc41bc875514ae04cc11080030dc609d427388bf0b7214f424088e90dca16bc2cf88dd15922b4c4b640ef970a0c7c31a8a7314322cc402684a517061abc3bc876305da00fc35e81c70266117c1f083e50c0a034c44387d5048a087415180ef09ad04ce50c8b31170604cc3aa8469054d02265c3804d170a068c252809b1706207c23e83cd0ee60d441a5846708f60c7c0a78b85009a1dcc1a58351046e01345c3847d056602240f44237910e23620a7cb81124e0414443893f0dc61a3c15186df012a0b0c31081f105ce2e444ad83b3075a0dec332410597020c7c52e847b079a129418e8221087e18d431785cb0d1604140a7840083e3167c2a083f083d329cc53a85bb0ef1068e04d88b91705041623e81e881372e1c4c481f101360fe45c281ff170e29cc3458a0705fa231446688250f762cc402686b5020a068c43f82af06b2270c3ed86b30a36098444f8707172609743ea41f1970e2624026809b088605d45488b8707f22e14082c331094a2cc453f8a69063e18cc3338071086e1324234839115ce0c2c42b409b970e26541fc8b3107aa231420e809b10fe1eec46689c3084a2714490851a81372e1c1fc8b3107aa000c4418b85009a2654462841d0cee) (q (ReplayFast.packedGroup 6 0xe2c56e804d0d920f741f98e0a813b16f45bf800b1b961aa457d82f10c5629747ae8ea51dea3c7467f899b06fe0e2c56e8039128601ac04786270c0d00e67478363007101c65c084b3001602340388993013a03ac0a7410b96aa2dfc5ab80691dc2012c52e8f5d1eda18d45c28b810966002c18f8157170a0c7c5c0809f1a220f1441085bd0016372c25989131bbe1aa457d8d9104060bc42058ea503e607d4147828b1c16025c51f8add0216012431d839d0b6a017c0328a810d29055e08c829f011a027424c85c2829f013c21786dd00fa170a08ccb85009218ec1ce85b500be01945408695026e1f043fc819e82172e042598ef5053e268c4cc8993013a248c02788010d923c74026409f970a2e04259832310820a7a025c0690d162d545ab8b85063e2dfc31a85a714c2163c005804b170212cc113809f170a2c341a78353069a1b7450c85750aee071204fc39f0c76055c14f808d108202740a782b1085e06540cc86550bfa15ec2e1828b0af1012e5c28b0d0096299c3a1873f05d9012e53a8a730ec6042c55c8ab716ae2e143458b550c6a1e3c0a680550232012c04f411994e629d43b18b850d16163c530831f0f5a2ae455b8b850d161e3c0a6858f14c20464396410b82161cb208ccb85063e19ac08c86850fda06841024027810a009c1984069843e2d545ab8b85063e151410e868b0c6a163c52e8b0d0a7a16d454085ad14e629d43c68b0516fe088c01788e905e6088456c887f150204dc5c2831f08b21b743b18a190ce62e043cb81fb0be610bc1b08069057a230a110cb8516aa1a2c31a8b570a8a163c18f853d0b6a2a045868a5d044600bc474821f160a115c0fd8672843f2d545ab8b85063e151434586350b1e2c3429e85b5150216b45338437085e01a41168c2d043a2e145aa868b0c6a2d5c2a2858f063e2c3429e85b5150216b45338437085e01a452e82230e5a0f84443802f0e22094c054878d00422c145a88b470a02167411087bb11622afc44b87f5080a2b2411c821f0975088631a8b5516ae2e1418f8b0d0d1615142c7853d0b6a2a042d68a67086e10bc0348220845b1bfc55f87bb0441088e0108023003a185439d4221960a2c345ab8b7f0e5a00bc1f0847308be23a444388d910ea1e4a10fc521041908763458b550c6a12d2102cb85063e255c085420385e2296c4ee8a5f155d07a64fe882a83cf00f454b41d1806e0744431406b9eba250c77a806a83bb2dfc48b81c980161bcc17c86dc838b272c15041a5801607cc42941a38abe15741f840c3818608a20d0c5a909ba217a0c7cd0f1702372c3848923105605fe4c7825a827707cc4b7406b8e4e24642b0864f00d604e2099c0a30846193c2088138824710d431585bf1b960bc2089c0370732034a088c08d01fa0352082c6150606267c20f40ed91d221d2067c2bd11621fa2066c025034d02564ef809481471b24752409592322704292407f82760252035c8c900c310ac01a404d8b2e196a01ac7271dea18b2005c00b170e29a2005c68b00160134082806b006e00d40308112806b00d422e83e107ca221c02b80d2806b028c026800b006a16d45c38061170604140ae88e904aa01ac01b801d00362e142cf866b00fe2cc4252831f0cc6195c3b7842d0152033453a8a7311d22e0c40f8003166222f41ab80cf13222c343e982e90b321b4c22b878d0fe22b6427e8504819f26e41c8885c819b2e0402480ff078e0ca4158815112750186035800b009a2e140ff8061009a2e1403584a5063e2e1c066804d170a01ac19a8132819b1f144c48105006e2e1401a859f00fe01340058b870cc6195c335802f11d223740a8811101a6035c241891480d7002c026847300d603345c38b83103e18d44b340cd801601340358b8304aa028c01a8b85094a29245c385b5020a0574474859f00fe0c7c331865701da01c43b787110f1a0a7c05c80b7019a29cc5c188bd00ee1abc17640cd9702029c0a8898911b9029e158884c80ef06b4355406b8016013403f8b87166204145c284a5063e198c32b863303fe2b9c03b845d13120f841f28331110e0abc041803117021b1c34a87d507ea01ac5c38b31139e29cc41385d480d701ac53184e701521c44123824d055217e4411851a80ef002c026866b0c662e1418f8ae7020a07fc01a84a5170e029c026800b0cae198c5c2831f094a00d42cf863315ce01dc09940a780e21f1414f85ad01da264428882af05d901de5c08889014e0f14225883a806b1a2c026800b170a0c7c0828077006e00d4252846f07c20f944438695007601941d04035819a044c005804d019a2e0c12a8077006e000c03f8b85094a0c7c5c386630cae14f43b780cf006a22f442880f2806b10b40548533029a2e0c40f8b3104b2166401a8b0d11ca27cc4dc4113970e2e0c40f863512cd0336005804d170a0c7c33880770c6607fc53b8533019a013400586570cc6033c2a08b85006e01fc5c38b311306034c06b845d08f20d7404981dd139a1f5416f82410a5d03360308633094a0c7c21680a5150a18ea030c46f07c20f94030833080ef01dc345409f917a1fb203bc00b009a2e1c5988b85094a0c7c3318657013e033422e898907c20f940918b830226207c37c879d0a7a10bc067807701a903360268b87013e2e1418f84a5019a2e0c40f811314ae18d44b34123809a) (ReplayFast.packedGroup 6 0x28fc49184ed113a180432780ed129633fc4cd40ed9e3a196449488c901d6206c32f8ea5136903ae7ae8b870fba29a41e940df951e031c30d817b00162b8c06f82951705037e5c3882f017214ac30c84b6818f2e1c0018b8301be19ac06340df80062e0c0bd844300060a545c140cd89a21832063c98902f60a5440388f7170102f605e8b86811702440058a790c2a04ec0458176806318545478a8d07b6077c6d28da303ca1a2c39d807905021dfc31780c7006219a2064ca8d151e368c48b8137033a08a4345873b00f219a205ec1f903d602f429540c394d22e1a060cb8101fa208205ec003170502ee0288330816f000c05b40b9905e000c2ea40b7880e1752059cdcb06e60b6c07740b184da1c0c5c140af85661b8a056c48105b1029e5c280df01fa211a04ec03f110902165c283bb15520a7a03dc0c902b605cc5c84077958a04245c1804f0f562e02038c98911ed01b65c3882f00062624295406980160244165800300ee2e0452e81350c2a182c1148069018201b40fc81eb04fe17ac054868b14d201c4287850b1352176c3878ad911d21b74259804f07e203c447185b505161e5454080cc80ef29740058091000604d430a860b018208a40fc81eb04fe17ac38b80718c2a1a2c17689a9152901b605c80b1045101ae0058b7e80d302f4061405d8dba216413a40578e720ebc1db402594da04dc012868f0e19013627484af0097221c0a940359dc23bd42118f6d1eba102c3278349027e189c46489230069000e0258a5d14e629d45828b0d0d162d545ab8b85063e3a945bf86350016372c001863115ce04d42a389111bbe1c446c8862901720d1c4ee8057061e1aa43db838b15ba017418f8ae71bbe2dfc00586311b9624446c8834713ba0c3c35487b71e3a151c38880b9016e02ec2d7859f0c2a23dc1f984331702382c19b80a70099017602d822880af2d540018b850d1618d40258a5d0a8e2d5c18f80bb0b6a2dfc09a8b05161a015c049809100ba26dc474802f0a1a1ea456c8abe80bb2d545c2863516ae0c7c34580030a8e1c4409e805700ba1dbc252842f066202a461682af05da28040d9405d970a2d54001868b0c6a29742a38711027a2dfc02b80870dc6129418f80b9016e02ec2d7859f160a2c3402e80a700b6184c0af815107de24cc02788e90662060a02ecb55170a0c7c34586350006244404980bb0b6a151c4ae8a73161a30b45c088bd00ee1e7c176405b8a8e04d45bf80ed0a15013677086c90036102c7ae8ef51eda01342948215036e184c035899f1d1d015e5aa8b7f00962d5c5c2831f0d1618d40018ae7001624442a38711027a02e405b80bb0b3e04d400f801b00d2170c11481f50c2a184c307805700b616bc2cf883b101e029c2e0405b80b6004421981790309016e5c286e3094a0c7c198827510020bbc05680b3015e01741e5834500b60e740a283c908aa1d64172405796aa2dfc005804b00062e1434586350a8e1c4405c81350452185430786130b8607d45ab84a5063e2b9c09e80bb003e01a4586876f085e0cc41f08b7f170a16bc2cf87d100ae20ec05680b306120c14219802e80072dfc0348b57170a0c7c31a8003053e023403884a514ae015c03d806d085d01c60388b0d11ed015e22f80d4808b01bc24c400380e22c3447b80450d1609cc097800300e22c345c28085013a05240a68b7f0016169409781f3000601c45c2831f0f52015c04985c30456058430980eb117a29cc5c2831f0b6a01dc3f682ed00aa1c5c202827b0b82127c32640eb8c76103c25285ce80af01c445e800314e62e1418f80eb161a2e14616840f094a0b5402b40eb8c7616d403b87ab05d9027653d84a511ed01160018b7f00962c14586868b16ae2e1418f84a50c7616d404e8029008a00ac3b680d7108609d454e87bc813b0e7402f806301ae210c3de88e9150200ba02bc79f05d9000e04e807116aa2dfc005804b00d22c14586868b16ae2e1418f8c2d0c6a03dc049808d010e0a7c00180f9094a0d44371812f0b4a1f5445e8273029a02140a4810b14e629d4075845b0dba2ab40d482ed067e00fc35f805701a5042e3b7834b085a1b744f989ef13f202a415384050e0621bc118810b15ae1ea4540874b0ad62b9402a827104be017c03183b101a61184150410b954a13bc280815d0a7903e648d807081ef01c45bf8069170a03dc48d80eb0016116c1a886dd0b861c7c21e80d481ef01c45398a7500d22c345ab8b85063e18d43b188350e4102760388a7514e62dfc5ab8b8501221d8c0348b0d063e18d4533877d123a1c7c4a8407196aa2dfc52e868b16ae2e14616863517020ea45aa8b7f00162d5c5c28b81096601a41e289131bbe372c6888afb10423644101810f00960c7c31a8ee1021601c4350829f013a0d441a586dd16aa2dfc005804b170a2d5c0348b81078a12cc31a831f021601c414f8049071a043c68888211226377c6e58afb1b22080c77086a1013a1b8c097814f01f20ac416180f7015203cc0018b05161a1a2c0ab80930faa27cc224845113f20a9c3c084050e0608c430985c11259055e5c08b5716fe01a45c28635063e042c038880b053d053e68885bd1b961aa457d80691b22080c178862b17022d545bf810f009629742058f5d14e629d45ab8b85063e3a9477a8f6d0c6a3c242f984711e3a33fc4cd8a5106fe))) (q (ReplayFast.packedGroup 6 0x2e0c10283ed033a0aac12a8a1903be1ec435a86cf04c6093c44d409f97060fb4001819d0baa18640368b8503de2dfc466868b121e04dc28785450322010c12581df143223a418f84a5040a22c406f8459013e0a7c01b819f00ca04dc5c28787033e221c14e829907c20384120847709ca036c2d7835c813f2e145c183ed063e1294046807504520174147807d00de0a0c1f080e1013e085610a85f681bf2b5c06f424b970a0c7c5c183ed000606742ea861903aa233412a8b7f03de0cec02683690445013646b804c820b2e0c001819d119a2dfc1f685d5136626bc12a8b8500d21864345806d03de024423e824b0b761c7c20f810509fa1bfc497425581e207ba129cb8506260e8c1cb424b8c2a1c7c06a86d50305092600a82c0845706c40d683c282c305845bf41938456192a07cc00b032501ce03980f881fb03f45bf40e58ed22dfa053c0e5014d063e36d818e820b04145bf424789c219e20b9c17316fd0176005805c8227044c5bf415b8036056a0a4c14916fd05160a28b7e822304445bf42458ba608b2034cb7f00d22e1a056c657015904ee005813a825307cc09442418016166a04ac095170903be0778b848477002c4494237801609aa091c123091908d60058dcb06ca0bc2119ca5b012e188a116cd9110560f72115c61d05ad06360c68ae28017002c5bf422793122e1a05cc0b9170d02de05b8b8684472e1c4c487b10b6a29d4272887f138501c60388b868007000c5c3422192362e1a10fca5d170d08765348b86843726245c342158aaa2e1a106c815170d05c60b88b868317062c5c3420b85da2e1a103ca69170d08164bd8b8684031eac5c3404380862e1a0fdc457170d07be3968b8683bf1ee45c341db880e2e1a0eaca73170d07265848b86838b2c945c341b396522e1a0d4c831170d06864198b86833b26245c3419994ba2e1a0caca75170d064e1598717068601720c8cb7f001607d4257418585e613aa0c1c6150ff905de324864f1252232409c411b9dc213ec3928421023505ce36a894682d719f44314161810e03420afc03714d9056e00c801d09fd03f607e80ff07c5055e5c083c5096610620a9cb7f0f821ea40a9414f95ae0b120a4c10312c5043e0878b80828f007c00d82f71095051607f885a827f197c1c940b38e4e02ca087c0ff10c103d61768b8681e328ac5c240ed970a169c45940df8f9a24ba031cb811a221dd416e405f80be018c06c40cd857a22c43d740c996fe0234119807d00de17da045c087040100d66c88320806310ac248402f96fe00d40f58b87131236946d185cd006212ec0ed80c9019a04dc045800b151e28643458a6909ce0c5431980f10a7a12e429b819115b200bc55f89fb0f7608ec1544035970e2e0c00189891b4a368c01884bb03b603340458a8f143200d4049809101da03d201acb87131228645c180031b4a368c0ea80310976033409b800b03be1bec5468a8f01ee07bc34584e7006a03c40c88593021e1864108860f027e02e40c9810301be0aa209fcb8700061864108860f0baa02e428a89a702d60aa2087ca8f09ce36946d184bb151a21e439d81f90bd6082c1038678806b2a3c01880cd170e2624273868b026e28646d28da30976035c0ce850f0a1a105c01a40f58d162c2427386790416086a076c091026e2e1c3de86eb0baa08344748a69106603b2078c3ff0a1e143401ac6190a6900c609b8b87001602341348b830006262407c8ac3170e262400581d50b9a033409b82691706000c046802112fa022c06488e501e22864539810f03ea07cc53a8031170e29a2018c0f700fa01bc07c87cf11de372c1a38ddf13ba1c4c747863d0dae0b243bd888f1afe17dc0858f1d00e20fcc68880f519fe03547058ea503a60a341fe837d0062190401a410f970e262407c86f300ea18644df824910da035a07bc5c301ee08a2085c45f028e0cc207cc0790daa170c07bc61903f21752078c08d026e15bc5c3800b04d22e0c001808d00f21b542e1861903f226242ea40c99432032206fc2cd050e0a2416740c981922e1c4c186fb0dae0f4406681370116002c06f8aa10eae26ec4df809311d2170c23588e5054e25f4058870501db15146d2868b0a1a2b6422b85b50fae1f645c28ac50809037e30c85cd019a04dc00580df0b42165437087a300ea076a06fc619019a04dc06f80ed0b9a04dc06f8459170e2ca4592861901921bec36b83d100162a3c474851f012621e411481f903d61b745c18b0505e607bc0ed897d0bd61c745c0809d126a25ac004880c81db14245ff850681bf186406486fb0dae0f4409b8b870016368c0ce80df11d2147c0498879045207e40f58b050e2a191436a80d681bf1864066800b1b46067409b8a8f0d160fec273808d0daa035a064cb871306033409b800b0df62a3c04886f30d2618540fc8757170608a458281ef0bd61c6c17682af03920322066cb8714b9031e34586fe81172e142e6817b0016031c04581f903e607d45c3868b131202f42ea8619026e183404686d5045201bc5158799051a01c4213408b8c3617340bd800b01be27ac09b87890116186425780750199022e0ea85cd02f6054c50c86d7151a1214747808b1dc23d7478e8b87018e23bc0058dcb068e1c4c37d84d51afe2a3c2ea88191c160e1448d8b811a221dd43a9865d1706377c52d86f713aa) (q (ReplayFast.packedGroup 6 0x2ad448286ff121e04cc0908f1d015a00ec3a18b81078a12a438084790dce0b4206dcb7f000a382c0058dcb1afe0bd4178835b012e3a3c27684f5018e06b450c8ef5125e07b447189ed03960cac4e181fb04a2093c75282630afe01844a583890cb2129c09f8efd0399031632c854280772dfc00286ff02422b644878191026e009450c89c3081e04345bf800b026e00fc0e38173033e036c27380c5007603cc3f8410d8eee24d41758055170a264c1dd810d07de0384443407396fe175429582af012226bc03981dd15b224bc0e5886b0a7504165bf8b85170212cc3ba8d111056364456d8317030100c601881b90209088e4698b7e843b224409f88a71dc1086e30982d8842b04ec3774047808e2dfa107c0ef1df9082e010801d05fe212a102c91909f508060fc81eb0b3107de0e8870883c71c9446441d1861a2dfa0e1c5ab0c89069e2be8422830b1ecc2be416f84ee1a820b6c94d170905ae6e5891905b614920b4c3b30092128c1f7415f95f60bc452d89dd02fe0b720accdcb06ce0914393887101dd050e6ef8b831b2220b44ee8a2f155d02ce6e58709016504ae77a89a30d71047627a86008217246427d4107970a023404387e7053d041677a842b0c21037e1e08375129d03766e5872701de0dcc4a581c1037e032c4be860281b704dc5bf8ad90dfe078c27340c78846243430040b58b660e6c2d2832e813f23ac08d4073934226cc2ea406b800a00965bf806b026e07440b68227016a2e0436c83eb100e2e0c00180250cae027c010808d020e01cc4f4849d045e29042c6859c813f198c32b8137044e07e400185d50c32030c3458b7f170207442738429018e1b7423a816e804b01ac0b68b7f016a2e041f585a503ea04dc11381f9100e2e0c00185d50c32030c33f8e8f1b9635fc17a82f10c56382c1c28d1105c2296c51f84ed0d16377c36c877503a23c7450c85f5081e33fc3d0838f048a136c03984e70852027c1fd813716fe074433f8e8f1eba15d40128ad913da07b40b589d503822674180894b1dc2155c292865902ed027e04f89ed02de05ac0c286dc818f04dc5bf81d109ce0fec0e7809f030a0374391867d02d612c40a0815902d227b441d820f144d01ce035808d00e603dc037875a816b01c445a8b7f170a01ac34b8b83000604dc11385a5016a023407b81d5032a01f403786770ec6299c05d85f6816b2dfc5c2868b026e07440b684e7016a17bc1548475170a16cc0e1832c816b2dfc35b85b30b4a07d434586dd0dc60f8418c830b09be1c8a057ca270999027e5bf8ad90dfe057c2734099888e0a7a02fc6750aa62e0a023cb81057e011a015cdcb1332099c05a402980be0fbc015802901b101fe2078a350bc901de17c830104ea162414f400583aa065443f800480db121c2224067957e28c434580668047031c55f400580da04dc011800516fe07bc5c287bb006e077c207831f14fe18ec53d85b50ff224ac03f819e8047008c002821d16fe2e1403b8be70d1608ec319873c80ff01941f740778046001410e8b8516fe0c7c319814304760a7a036c00503d609543d885b50d16002c0118005043a07bc5c2806d170a077c207831f14fe18ea036cb7f12a602341fb4023843a15145c2800504aa07bc25286330f76008c036868b09722afc56c800b0c661514388861916fe086c10f861512aa077c474893910ea2724321807e80db151434582550f76001431984b90dfe2afa011c6330a8a10ca002c255043a2e0c00183ed033a0aac2ea868b03aa06cc04f8ad9026e165450c81df004600142a2842903da24dc03b85ff054e1eec1278b83157e09442da826317260fc425088a50e5d008e01181ef170a12945c183ed16fe000c0ce88cd0baa18640c8809900da0a7a03bc24f170613e436582510b6a098c5c983f1114a053444b82390bd901b603681ef00ee027c56c8b85063e129412a87bb157e16d41cf827102561b8a011c06d043a2dfc5c183ed0006067446681ef0baa186450c809f0b2a04dc56c8b85063e129408281d50d160954165801b003e008c2a3842913da02bc2ff8845137a024c114827f03ee17aa057cb850d9616d41cf866508c61a0c371406d843a2e0c1f68003033a01b42ea861903be286404f8595026e2b640d981d50d160aac12a80af01b60b2c2a38429126e138c2ff86cb0b6a098c1f888a1029a229413785ec81b72e0c001819d119a01dc04f8ad903de0fb45bf85d50c3209543dd8137170a0c7c2528abf0b6a064404c829f006e18ec032834b110e069a057c545023902665c183ed026e000c046807500e608a414781f305320a6c03e806f050621040858685042901de5c281ef04aa075418f809f00ee0cec1b5822280ef2e0c00183ed0d1606742ea8077026a151c21480da80ef09543d885b503de2e0c10e8b7f07da027c56c8b85063e1294001819d0baa1864345807701b623a44d885b901322dfc159854f040202bc5c3854f0f5602a45c0804f09661bc2057c0a904ea0174087808d0cc9026607a82af01be023404c805c80ef09540ef81ef170608741f6809f00061a2c0ce85d50a8a08145c284a5063e2b643d885b50042037c10582b3143204bc28185b9015e26c413a86e3170a01dc5c340af804200743d885b5170a1b3c1628a9f015e082a102c42901b5037e5c286910d7e015414986a281b7) (ReplayFast.packedGroup 6 0x3ac0ad80a7015a095c0478097004e013c1f7402796fe11fc5c2831f074e025c1f780270c42026c3f0806d013102b65c284b301d628f400288c71c1600b40058dcb1b220d1c51f830f14b5013e027868e811f02b45bf402d9e3a002c6e5800f170a22d401688c71b221c4c36880b11dc23bd47ae80051c160eac752802f064e2b74047886700e20c3c0fb40eb970a00141508339110d02b63098591015902c65bf8b8509660244244813b07d20f3c13a8033009e276c579405d96fe2e141f484ad04ae0f8413a805d10c900b65bf8b850da20014016803d026e1654058868f01d62e0c00181f90ada1b82075c2a502aa0ce417b895506ee1b9a02ecb7f08fe023447e803300b9039609f83890271037e005833681b7235c02340b196fe123c10d409796fe002c06f400f8da22dfc00784c5000a082c1e2856f16fe160410583c50bb203944aa8487091e1b9c10987e8808f2dfc36e808b04e9003e07886d1001d004674780c70b8e250c752400f800a382c6ef800b1b96004418786a9001e00bc26980439b2201c40e8400f96fe3d740028e0b1d1e002c6e580111b221c4c1c28347061e20b451f84ed1e3a003c0ce84db00861c6404680711a22011c058864f03de17d406d8b7f081e210415e899300aa0b245c18eb91d761dec4b98b850f02025c0fe89d90bc6125c525854d04c61ba420187ef02fa06f430f40db817a3a9478e8e8f0e4e26d44758725119203ac2108ee1042a2e1205ec00b000a382c6ef8cff0b55025e5bf800b011a2e0c0018096816323c47528726812f080453785e6808f3a3c27a8ee1042a2e12021c17b16fe1a8474780051c16002c6e580111b220d1c187882d147e136c7ae8713070a13b478e800f012e011c07f80b1170a3a94259804300921c9c770838d040a24641b984d10c9e1c9405e88c903f2036c15084210caa26d40768d910016372c0178ddf03a22792076c94b00ae0c7c52640bd96fe03fc5c18003170a12cc024810f01e602a42cc814d01da17842e840b1943206742f840479d1e136c0028e0b0016372c0088d910e260e1427689a30d423d7450c8f1d001e06745c28ea500861c9c770820512320dcc32787251192284445a8f5d033a3db4273894907a6206c77e8ef5149e2724344861914a5010e5bf8091042900465bf80051432003c0ce8187057e1d443d780b10442010c0c48047053e0bcc05e400f8022003c00684f681b73d743ee88b507a503164848b7e8183002c6e586cd070a3a9455386010b8e0c3c49e40bd804200742b187b48163067405e82a8812f198416182a2810b066403540739582372c40181c300772dfc4a5817f00bd00265bf8775000a00ec7478b83000606742ea86190a563d7415781b1035e002c6e58e0b038a06cc50c85b100e63b840588b7f1706000c0ce803b00e63b8450c85d5036607143ba81af1d1e1a2c2958f5d036200140058dcb1c16005400b8677116a00246888f6d15f60bc404b8e8f000a382c6ef81af036219dc6888afb02460e140058dcb05e228642d8802f010a35fc012835b006a296c354853f0e1213b408e8b7f1d1e286402180f1010a35fc1ad80051c1600bc0058dcb004a00d43848ddf0d522bec1788a5b0a7e13d44f28d910636102c3ba8f5d170a16e41a582f3023226644a586590e4a0e24253813f19fe0e0204bcf1d141a28445c28ea5039633fc51489d900c617ac52d8233077a28fc4a185c7018e193c04b8725119204e455a85d112621ccc0b640b18dba08d436683850182022c02e8275031a024c046812f116a06ec118867700123db438a8d110816169457d8143147e13b40588cff045a047427a8b851d4a0b1c6c88d1114323a3c6ef8b83000a002c6e5802f1c16072c67f809713361c941c484a7027e26d44a5875d03c21a9c6bf40b1807606745c18003138e270c05888ac81832dfc002823514322e0c00185d5036607140d78e8f0a563d740d8800b1b96382c78e820d141a284475281cb19fe28cc51489d900c617ac52d8233077a28fc4a185c7018e193c67f8ea51d1e3d746ef8b830016372c0178e0b116a025c39288c9027203ac55a81050842090c49889e510ed025e5bf8ddf0016372c67f80630d5234447478b831c160dcc0ac87270f4208b44918d7f008e0c943534085829e23a4551403b9706000c0ce803b00e63b82021c40f0952284201dcb83000606742ea86190d1614ac45a81b3143200ec36086bf15ae053c353824311d226944808f0b00862adc5bf8b81170a02143cb82c9018221044c98735057a2562042cb850f2e169c18f83bb010a05b400e85650a61010e5bf8e8f000a382c6ef8d1115f6048c1c2800b1b960bc44808b81035a3d741578b8303f62e1475285b515de1e5c0f089dd147e13b402189230d5216f402380c100a621f2021cb7f1dea165c2058f6d09ea1c9c030863707123c7425385b913161b7477e808b06e6017404686a0807706cc45a840b1eda3bd474786190d163d746ef8b83000a002c6e5802f1c1635fc012813705ea0d6c01a82f114b61aa404b89e50a7e1c2427684f5018e00ec47488e5134a10a40218f0b0a8a160c35c89ad0712252c06284a680772dfc0028e0b0016372c6bf82f505e20d6c04b8e8f1bbe1aa452d802f116a009401a853f09da1c244f2813708163db477a868b1eba2e0c06d8ad91562)))) (q (q (ReplayFast.packedGroup 6 0x36441a38f5d1d4a1dd46ef8cff0072034c1b2830f1536080c1198d1103a228fc116815912861c9c27a872502160e2446484a680272dfc0098015078a006401b880b0122034c0048163170a05a4024800f033a2a6c1c3815b06520efc161866f0cd900665bf8013000a382c0058dcb1b221c4c1a38ddf002a26644ee8a3f064e2b7414f819d001e2e0c0048a15026e000c04680f700de27a41e28f1d116a102c7b68f5d1d4a2e143ba807100863444213816701aa219c67f856f03a202f414681631d1e155c04a86f302ca3b844da81590235005600980051c163c740078a15116a1a2c005813708163db46e58d91068e3d74752801d004207044ce85451146060c7478ee1061e20b40608a3f0c9e250c25385c711921c941b980430e4d004e5bf80091706067450a8b850ec21a2c09b8003002600540158019004e0234043829f007a221c13a82a9019a261c1f680b9029a18642f68241039e09ec1428a40804f2dfc0098015005600645c2800f1706067400486570cc612b43b0868b001604dc752800310f203dc30c860f017205941548175006a2dfc5c2802b001e002400586630cae21e43078165002612b47528027078a038c41d83af07dd009e00588790c32009c06b4035806a009c21380d900de117414f830b008d00f61f0830a806b2dfc5c283c5020220ec18985c1015500664058b7f170a0064256804907de0eec07f8329006e210c5128137006a2e140078319023100d65bf80871706221c1548a7b0f7605c43e686a680572dfc00a8b85095a00240078b83033a28543b0868b000607e436e85d506320f84185861902322dfc3318657001604dc14f808d045227a413c8a410d5a19ea00acb7f0012198c32b8b85095a2e0c0ce87610d16002c09b8003033606ac081816908f200ac0fc86dd0baa0c641eb83e10e9a0c2c1a08619002a23a414f803f143224d4497808d07721bfc11485fd098500ae5bf8479170a05a400984ad0d162dfc0078a1500161bcc1da81371d4a2e1400a80270c3201d414f84e7018a047c1fd402796fe00f4747803f1706067450a800b0de63b8445a840b1eda372c6c883470e263d7401780031bbe175405c81a90342075470582a9052e0e140cb86411afe037c01a835b0e4e1d9c4f2857106e60dfc4a184f502161c941c484a7027e26d456a88f880272dfc5c2802707c21324185801302d211e4088829e80272dfc013819d00122e1445a84c907c20c2c1e2874d11d20c6432b828d056212b40158a1d009e02343de829f0c3204b4120859f00f6004c3cd404f8012195c45a86e7004e13245c28319051a0ac400588790c1e1704009853880572e1400784ad0232044414f402796fe0024146808b16fe2e14004828d052212b43b0868f04ea261c0a6801308f204445c2816900120a3414882bd053e049c1d680c510520fbc08f85b500aa100c0ae401596fe040c0ce8b8501b2210c47e8093053e139c12384490189004e5bf800f033a002450a86570dce053414682b10cc62e1400986190c1e1d942e0858d12aa23a447f83c5002a02343de829f006e210a00acb7f078a2e0c001819d001217540d081d505d217242c6814d05220af409b8a27002a02740f3858d029e24bc2ce8ab103ca1fd200ac585029e12aa009c2bd026e2e0c00182410dfe143c2c6807b17220a142f681a1097207ea004cb7f033a003c5c28027005a004c0058b830006005409b8089009e0014046881301ee2ac4559806f050601f401581f9042217ac1aa80e70bee1c6c004869880572dfc005804f033a0234013800f002a2b5c09b8b8300062e14044800501ee09e438c8e8f1bbe372c0178d7f05ea02146c88aaf0d520bc441687cf0f6e048c31e8add15b22b3c45a81dd1dc2382c491811d1d4a1c9c4a1857d004200647ae82a500ea0b0c30985e9006a0dcc015805d8e4a26d4072404f96fe003c5c1801515ae04dc0448ad9002606740278b7f0026005409b80890d1e2b3c56c805d16fe003c00a8ad7170a0c6409b8ad9033a00b401b892b0232067c07080650aa1017614f84e705e62552027c6dd110e204c34f8aa50172139c5588619004500b620784ad0be9005600a80050db100560028b7f0016372c6c88347001e22d40138e8f1d4a1dd40ce802f1bbe382c0168b7f170a12b400780130d1600541a5831907c204643a6830b053e23a41e2808d015d00b678e80710bea1b44688840f1eba0c3c345882d046633fc0e88a3f045a250c393802d16fe3d7400980271d1e3a945c2800f001600bc6ef816b09f6193c09c88c90e4a02cc77080910c2a1ac40a4873b0916069403b88bb108100b66bf81d300be13ec376864f11d6078c09c401596fe020c3944013801a004c00a80470016005400680271d1e3a940078dcb1e3a01c400286d1116a34447058a450e9e08d47ae85bd05620b0c4168233147e250c0218727005a0ed444687650321010e0388d110b7a0014705800b1b9600bc0218708805b246427d864f0272232439285230569009e5bf80050da2009c0068015010e1d3c15882c30d1600b42b782231782183c081858b0ae500b62b7859501f9009e5c28b830da20014705819d0016372c0018ddf0966231c6c88347004e07e40f9868b0baa0fa430c815b147a01740168a3f13ba1f3c25e402796fe2e1445a84b3000a0a9415082b10586) (q (ReplayFast.packedGroup 6 0x3a3c0008a151eba22d42e482af04ea04bc2d2860b1b2216f477086a9105a08cc67f8a3f031e250c39386c9034e00c41c481390d8235fc49f88870026257c23a8a7b134600ec107898a800300547478b8301e22e142528ea5001e3bd41f68e0b0016372c0048d0f15f60bc46ef800107c20d2c0ed8017170600040ed8b8506960f8400a8a150d16156c474806b1432053a00bc5bd0d5220b41198cff147e13241eb868712863b8447481a716fe2e0c1f68e0b0016372c0048d0f15f60bc42de882d147e3b840178ddf0d5236440c786c90e4e00c45c0822b03f206740cc81c91eba0e2409c8a190d82085c6bf8073026e03bc064890b027d00565c2801507c20bba00acb7f170a0cec047847f1706068407884a5001a003c0fc804b040e0c7c1d38a810d1617242da82af062218ec13a866516fe0c7c0058021011a1bf42e1827d008a01f403c862f0fc100365bf8b851d4a03c45c18a151eba22d47b68009170222f4205800d07ca002c12480a9010e003c77a83ed1c1606840d481f91b96343c57d82f1005e377c00a8b83034200245c086c10b9100566bf80250de60b846c88ee103aa1724354882d046625d417480df0da628fc4f28cff0bae219c051803b1d1e069c03080ef07123bf42538763138e262c2a581150a51003e5c181a900122e0433b81d4801322d400486d1001e1a2c09a85470036002400a8b830da2068400781d505d2172434585470032005c0a382f700ce25542da8b8507d20c641b5882880372dfc04383710a1a0dbc1b6816080332dfc157868b0a8e012c13a8129027a0fc42da8a80801f1a2c0078009002a07bc3688547003218640ea81d9003601ac0a08ad70b6e0fc200dcb7f001e3c745c186d11eba0014705800b001218c46ef801503f208d44ee8a3f1b9618a41c58e8f09da04d43058ee100e2067467f80630d52248c27a80c70c9e07bc0d085c903ae07540ec8d111432151c16587751336252c32c8725119204e455a8ab7019e11343f688e9029a068c36240198016002400a81f90da2067405f805b039100560048b83001e1b442a38135033a000c2ea86190d1607540ca85db121e10a456c81ef143224bc0e5877101ea07f42f58b7f0596067400587c301222aec4de400f8da200643e087bb0d16003c16186630545003e5bf800b001218c46ef8dcb001e36441a389dd00321eec7058a3f0c520c9c56e8b83170a00540348ee11d4a054c7478943005e1ea46bf82f5155e1aa42be80c7124622d400985470036007c2ac8f5d1eda020c09882cb033a000c00e81f903ea1b742ea86e300020f843a6861908520ba456086ff13ca252c07787250712194c0c98493129204fc4da8a190dca06fc26a84cf10aa262a00ecb7f001600243188ddf1b96003c6c8834713ba00643dd8e0b147e18a41938add17062e1400a80691dc23a940a98e8f128600bc3d48d7f05ea2abc354857d018e248c3df87c1116a3d74098801b033a1a7c52186570b9206d456080b713ca18644a5823101ba17a402e401980322dfc0048013170a020c264804680332dfc5c18003033a00642ea81f907da009c00580090c62377c6e5800f1b220d1c4ee8e0b147e18a41938add002a22d400985470036007c2ac8f5d170a01a47708f6d010604c4752802f003a2b6456b86ff097e35fc30988e905ea2abc35489230d92031c06d8e8f158227944a580ef0e4a0e2432981930926252409f89b510ea05bc07b401d96fe00245c18003033a00642ea81f9002a004c5c2806901060b2c045801c804f0b0c33182a4803b067413a86e307c21d3417788e91432113200cc1c916fe18645c280830012003c00a8013032209d42a3868f0dfe04c4214899f06322e0c37181b3038a12b416588e3157e00642da8aef115622841cf4019916a2e0c0018abf0b6a2b9457783950a720e7c02a814d0bda08243fb84e3047e250200ac009003e006c0ce8b830006062c2ea86191196293a009c1f302ea2aaa008c1591df9003e5c280090b661a2c061873080132dfc0ce800f170a002400882bf00a6004c01688b5002a16941e2841901f62964038401596fe2e0c0ce8a15003a26740e08e8f1eba3a945c2800b1b96377c03585b30b4a0c4c56b8109072e23b435186a519fe00fc35f89d506ca18a417889dd0c7a190400a8b7f020e118406840159e3a01c400288e300c6382c46f86a9147e02dc491894313661c9c48c8ee106e605da009cb7f170a0044029819d0012004c1e080151536051414f85b3016a094c07483de802b2dfc5c2801102ae12cc00e8011057e1f7a009cb7f00220f9c5c240118026004423a800880232dfc0078b83033a002450a800b026e372c6c88347116a3d747528b850006377c78e80051c16005418786a9105a08cc51f801916fe002c6e58d91068e0014705800f002a0c3c1198a15026e3a943ba8021002228542a2868b114500460088ee10d16060a008c1c1000a382c0058dcb1b220d1c67f830f105a28fc78e8a15116a102c7b68f5d1bbe3a3c00880711286193c68881d10b8e129c0ac81e280330a7c4cc808d022223cc49180f702c62a6c74788670e4e09e40378d11017a02541e28b7f08163db4005842702ce0a342f489b50de6027a00acb7f002600dc40580911dc22dfc07f8985003a00147058f1d001e06740048a15116a102c7b6800b1b96) (ReplayFast.packedGroup 5 0x1772008c0010012103c45a800d05722e0451a8b8514fe2dfc00084f305220aec156823703fe05e4198868f1532225412681f0801b000400388b5001227fc001819d000a002c0f5880705520a845c082ad057611cc32b8a35170a18cc3f2831f0ede093411e82e30862170c2cf809302a22a0454389bc8013087c00081df000a07ac00484750f8e2e0439f87430b91002600081df000a07ac004846d0f8e2e0439f87430b91002600081df000a07ac00484730f8e2e0439f87430b9100260ef800d03be002439f87430b91002600085b5116a00145c08009100d00360008b7f000a002c0038a81026e08dc0ce81eb0d1606540ea8763170228e440380a100b2009c23286570ace221c008899712aa0034011401196fe044c01b847909020492006c61911d20bcc43a895280132dfc0008b8502f208ec5c080410142139c3478839110d001e00080050ea62e040ce898111ed000e0008b7f001602440f58964800300040048071170100065bf80011dc2002c048847d12ca2e141eb868c80032dfc0788b83000606740008195002600245c0800703aa33fc6ef8d0f15f6048c0058dcb05e216f44168e8f0c7a1aa445a8d910baa232c7ae802f1d4a005400286771c163bd451f818f001a108c39380610712003c00b8b7f0012343c5c0800b1bbe07044c281b7037e14a424a898b1056004200bc21d06e626d477e898b1e123c2c4ce81e90c11005632084ed0ad21eda009cb7f00262dfc5c1819d000206540048b8103aa1d8c23f82af0066172442780d080272e0c001819d000206540048b8103aa1d8c2ea86190016235c02680f90d8203d2003c00700262e12003c0071709004e5bf8b830006067400085d511961864345899f0b4a235c2528219063e020453e400f9eba04e2003ce8f1706000c0ce80010baa06cc1558ddf0012343c57d8123170212940028e0b070a004c56b8ea5032a2864103800f0d16075451f8763063e16942d98051017613b44a189c30d661cc400a8b7f00122e04078819d1706000c00081d50ec6270c51d85d511960c7c34586710cee3bd475284a51d1e3d740d982ab1a1e002c6e58ddf0cae198c23a8117000e0e7c31d85c700ae268c09580c7071204e44c58efd06e61c9c49186a919fe0b7200ac5ef148a1b74371855b14ca00f431d88e9053e0b1447182c901ea25dc2718717074a0892009cb830006067400085d511960092007cb7f0016372c0048d0f1702377c67f815e801b3a945c2800b1b9600246878afb05e2377c354882d030900065bf800d001e3bd45c183ed1c1606840fc80f10016372c0048d0f15f60bc45c0802f1bbe2e1475284a5002a))) (q (ReplayFast.packedGroup 2 0x1c942d180ee801b22d4000814b17090026000800503d6004415284750cae11cc3318465001a00240018b7f00022e1400989ff081e067400581eb026e05e4443868f06321d3418588e9002a024c43a89bd0c320994065807f0c761f142cf8150802b2dfc00081eb001600a44a9401396fe00040f58087014a) (q (ReplayFast.packedGroup 1 0x240388b810eea3444006821f1eba00140058dcb1b220d1c70586db0466296c51f88b51d4a3c74770802f045a1b24063864f0c66003c21988c91afe) (ReplayFast.packedGroup 0 0x2dfc0008b850012067411d80710bea103c2f284e719fe2dfc0008003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000808082064000000800010000000000400a0008000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000808082064000000800010000000000400a0008000001820200004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000808082064000000800010000000000400a0008000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 87, 101, 103, 114, 156, 175, 202, 205, 206, 213, 219, 227, 235, 250] 0x4000808082064000000800010000000000400a0008000001820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j9.mp hpred)
