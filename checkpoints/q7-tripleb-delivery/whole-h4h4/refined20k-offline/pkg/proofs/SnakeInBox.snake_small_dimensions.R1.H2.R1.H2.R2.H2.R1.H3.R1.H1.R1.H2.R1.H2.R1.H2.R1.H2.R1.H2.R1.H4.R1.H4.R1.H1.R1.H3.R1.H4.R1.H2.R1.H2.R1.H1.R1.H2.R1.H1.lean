import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023045e8b9)) (.fork (leaf 0xf21642b855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c5b8a7)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xba16c2a81d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb8569236)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844e891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2022043f87d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c31847) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x122894)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x87)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1de39c53867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc157b2f4)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdedb624c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21642b819) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11218f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x10e1dd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da394668c5)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x103163) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121812)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d636c6584b)) (.fork (leaf 0xba1542681d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023fc60881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbd5732e4)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x10d1ef)) (.fork (leaf 0x14624c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1b616c2581b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf61dc39863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb4561234)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd45a1246)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3344e88d)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe0dba372)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a631461883)) (.fork (leaf 0xc21642b819) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e23c4580f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa34c62895)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f897) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239464869)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b63346588b)) (.fork (leaf 0xc21742a84d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16e2644b893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc29833) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xba56d236)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x16629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2022043c871) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd9dac248)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10f1c5)) (.fork (leaf 0x1b617c2d81b) (leaf 0x12a824))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c698c7)) (.fork (leaf 0xce18c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0x10b13f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd259d338)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5d03a)) (.fork (leaf 0x1422744681d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc357f23c)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdfdb836e)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21642a849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x108a0f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac668cb)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ce1a433863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xce595242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xc217c2d857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x20238460881)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xbf57723a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1161ef)) (.fork (leaf 0x15224444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdcdb2362)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19231c62889)) (.fork (leaf 0xc21742d84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x112a23)) (.fork (leaf 0x1aa25449815) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc31853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb6565234)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1021842c851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b42682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be35c4f897)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b855) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10e18d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac568ab)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12222408809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e434859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc214427849) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d6334658c3)) (.fork (leaf 0xba16c2681d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x115195) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc31833) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb956b236)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f861) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b617c2d84b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a625449883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xb155b2b4)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1aa3144a855)) (.fork (leaf 0xee19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd159b244)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x5702e)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11e88c)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf61cc35863)) (.fork (leaf 0x1131a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdf5b736c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235462895)) (.fork (leaf 0xee1a433863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f460881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11d80a)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1121ef)) (.fork (leaf 0x18628c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10d1c7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61dc39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb5563234)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ce19c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x15a29416825)) (.fork (leaf 0x14227c48821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd55a3246)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b635c698c3)) (.fork (leaf 0x10aa13) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc39857) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11f88e)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3544e895)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xf21642b849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10d18f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea35469895)) (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2844f88f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742681d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61ec39833) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbc5712e0)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235464859)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde19c27847)) (.fork (leaf 0x16629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14622c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b616c2981b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb355f2bc)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x123816)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635469893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x73066)) (.fork (leaf 0x17a2844e81d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc2a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc3d802fe)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc4087f)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13a2444688b) (leaf 0x144858))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe05b9370)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21642a819) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c436869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ba35462855)) (.fork (leaf 0x1ce1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcf597242)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466891)) (.fork (leaf 0xc217c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1de39c638a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc05792f0)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12681c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0xba16c2a84d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11b806)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844e899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x10218428821) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11620c05803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xee1cc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc758730c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1da1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da394568a5)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe35bf37c)) (leaf 0x37c3f8600bf1742d85703e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 14 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045e8a1)) (.fork (leaf 0xb215c2a819) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec568ab)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b2354698c5)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x18620c21803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e43b839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc31853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb8d6a236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043f879) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca33462845)) (.fork (leaf 0x1b61742d81b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16625449883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x116a2b)) (.fork (leaf 0xee1d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xb0d5a2b2)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ce1bc33863) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd0d9a244)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x4e01c)) (.fork (leaf 0x17a2844e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11e80c)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d479873)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b21e42c857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11518f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10c163) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4781f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x121892)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023f470881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c63867)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1101ef)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61dc39853) (leaf 0x139842))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb4d62234)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ce1dc33827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd4da2246)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635469893)) (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11f80e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d44e895)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12781e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631c61883)) (.fork (leaf 0x1b21842c857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa34c62855)) (.fork (leaf 0xe61ac31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1be2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d63346588b)) (.fork (leaf 0xc21742a81d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbbd702de)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe15c27847)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846e8a1)) (.fork (leaf 0xea1cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb2d5e2ba)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c69857)) (.fork (leaf 0x1ce19c31847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd2d9e33a)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xbe15c2781f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6704e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f44087d)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe05b924c)) (leaf 0x1141bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c437851) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ce1dc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xced96242)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e2344668c9)) (.fork (leaf 0xc217c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbfd782ee)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61bc35863) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x19224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdd5b324a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 4 4 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xc21742d81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb6d66234)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844e899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021842c821) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a473869)) (.fork (leaf 0xfe1dc39857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc758723e)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee35c5b897)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe35bf24e)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18e31461883)) (.fork (leaf 0xc21642b849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc5a8b3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235469855)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e434839) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1742d81d) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec39863) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb9d6c236)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x15629451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043f841) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x10e1c5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16625c49883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61d439863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb1d5c2b6)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1dc33863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae35469893)) (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x5b036)) (.fork (leaf 0x17a2844e88d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac2582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023c440871)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15623c45883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdfdb824c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 13 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21642a849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219c31827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1742681d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c470881)) (.fork (leaf 0x16e27c4b817) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11d88a)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d61b435863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x114a27)) (.fork (leaf 0x13224444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1111c7)) (.fork (leaf 0xc21742d855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb5d64234)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c63857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021842e851) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2744a81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc658523e)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23746d89d)) (.fork (leaf 0x1da1b43584d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2dc4f897)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a632c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11018f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xde19c2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea35469855)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10e1e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742a84d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3a473867)) (.fork (leaf 0xe618c29833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbcd722e2)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee19c2b847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18622c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61d439833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11a804)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4c821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x10c17b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x123896)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635469853)) (.fork (leaf 0xfe17c2b81f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x79072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc4581300)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43582d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2b44e88d)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2444688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe0dba24c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a228448889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021c434851) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1be36c6b8d3)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3746a895)) (.fork (leaf 0xee1bc33863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x122814)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0xc217c2781f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x7)) (.fork (leaf 0x1722844c889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12689c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1742d855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc39853) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb7d68236)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215422815) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21bc3584f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe3dc037e)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ea176c84302d90a86150896a85d729a43f9874f0f790ba63e987b885cf0dc453542d5991e329213fca1f04fd0b162878372858705540b842c18db21b3a15fce9103163a4a15ecded080a37ba15dc7d314d10ae61cd855a856b37246ec41879c4a061c71342ad9d660ab2159cad90abd0ac63c58a66855f29ac2858370850b0a1475e42ad850a3aea152c97112de29ea151c46d14d50a865128a1b14f50a7e2b08ac30aad0a764b38a6c85371c144d342978dba05c2144c56d0ab90a1e532850b03b10a1675b818d1d710a0e3ac875702d90a0642388e884ff289c53d41df83be299213ec8810eaa18aa13dc87f02d909e61ba8a6a84ef06342c542758ab629ba139c30305fa05aa138c40307fe05ba0ecc1d914c909ae45e826a84df23ec4798a7a84db0edc1dc816a84d722fc0b84269823604740b742678aae09961da83b302d5098e2288261811203da12fc3a9074e05aa12ec37b070205ba12dced91dd107b60f68d3e84b307b469e425783da34ea12ac1ed1a71094e0f68d36832f065c6294251832e3142127c197189d09360cb8c4c8497065c62541ad835a3112120c1ad188508ee0d68c40845b06b461f4229835a30f20d8c1b1184d089e0d88c24844b06c4611422383623082110c1b1183d087e0058c16839b07345e3421d839a2f1210bc1cd1785084e0e68bc0821b04345d341c7838e2e5a107c1c7172907260e48b88835307245c3419996f206640d48b6a841b06645b3420794c220c2102ca610de1080e52e86e28403298430541ff94ba180a0fec3af02d507ee535850703f30b941b641f58d621acc53d407b80f605aa0f9cd511aa607be1738a6a83db34cc0008d3483c3075453241d3811201fa0e5cb9f01322e820e1c65714cd06c660d8177183906b661c8c3b02b729940ad8a670dde29b20cecc29156a30aa0cbcc4702fe31220cacc07180a2abc5ef410382062fca005cbcb001606bc0e68c01032a2edc5e38bd7001607340868c01032a300c5f58bed17be2f4c5e281d3176906565f98bad154a2eba005c1e103da07345e481af1776072c5d581c7173a070c0cb819d035a06c40ca800b1dce3b94596400b80162cea0cac195169106c60d88b52835b06b45b0419d833a2dc20cbc1971701070e0e18b8e83db2f2c5ed41e1839a06bc0868bef17e22f7c5e58bd7178e2ee40e9cba7173e2a7c5d0419983322d540b98b56833306645ac41cd977a05e45df41af821a072c5d4410d839a074c0d781a903322dec5be8b7516d22dac5b28b59021a2d5a0e9c1c9171507360e38b988397072c0e481c31719072e0e38b9a83932e0c0018b84838f2e440ba8b928387065c0d78b7e832f06740cb8b6e833b06b40ce8b5e835b06c40d68b50836306c40e18ee51dc62caa0e1c00b167106c60ca8b46835f065c0d48b6c832f06740cb8b5c833b06b40ce8b4e835b06b40d78ee31dc22ca20d7c00b166d06b60ca8b448353065c0cc8b5a832f06740cb8b4c833b06740d48ee11dbe2c9a0d4c00b166906760ca8b428333065c5a58199033a3b7476d8b22833b002c5984199832a2cfa0cbc19703323b7c76e8b248333002c59941979682065652f8b3c8017296c597400980122bb4005419180122bac005418d80122ba4005418b80122b9c005418780122b7c005400780122b1c0054005800a2a2c003417f800a2a240034179800a2a1c0034003800a2a14003400180022a0c001417780022a040014175800229fc0014173800229f4001417194c2297453b416f94be296c53a416d94ba2984539416b94b6297c53841699486002a0b3ca3b001505964ed800a82c724a40054161924e002a0afc9250015057641e800682ab20ec00341539072001a0a6c8010015052637d800682871bdc00341418dea001a09fc6cb000504f6364800282771b1c00141398cbe001a093c65d000d049632d80068247196400341218c52000a08cc61b000d045e30c8006822b185c00341118c2a001a087c5e7000504362f180028217001c2ef80048213001c2ee8004820f001c2ed800481e7001c2ec800481e3001c2eb800481db000c2ea800081d7000c2e9800081cf000c2e8800081cb000c2e7800081c7000c2e6800081c3000c2e5800081bf16ec00440dd8b72002206dc5b1001103662c4800881af161400440d58a3e0022069c47d0011034623d8008819f0be400240cb85ea0012063c2f10009030e177800481770bac00240b985d2001205bc2c3000102d615e800081670aec00040b185720002057c2b5001102b6157800881570ab400440a982f20012053c177000902960ba8004814705cc002409f82e2001204dc16f0009025e0b68004810b05ac002408382d2001203ec167000901ee0a0800080f302ec00240778172001203ac0b7000901ce05a800480e302cc002406d81620012035c0af000901a6056800480cf02ac002406581520012031c07d0001018603d800080bf01dc000405d80ea000202dc06d0009012e0358004809301a4002402f80ce0012016c063000900ae0308004805301740024027805e0002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x396c73544b99cb239aa25bce391c9112d671c8e468967382412b44b19bd637ea257cde91bf512b66f58df8895737a46fc44a99b92376a253cda11b6d12966d18db68943368c6dc449f849a362a0f6cd0303d9127668281ec8937335c676449999b233ba24bccad198112566578cc28017002c64e44938016326a248cbf704510666248819917a112465e68be4839b3b040e642519d7e0732120cec11d89089e75f8ec4838f071c64241cb838e320a005c1c70016321a0e4c1cb18d5071e248822704a209040e481c7186912460e58c6e891f072c63641cd9d860732142ceb505090cc6752833089073a8c19843a59d420e9223fce9f07490afe73d82be88fb39e415f42f59cee0bd219cce7505e90966738825884af385c12b42559c2a09520c3ce13030e0ce470f4187830e38aa23dcdbf08f336a41c3cd93067f07cc6be424d9a9e093211dcd4d047508b66a5822c867b351c11141f384a60cf419f8d4503e6355219fc33f1ac50cf619e8d7083db34540f642139a26084a107cd11041d0d06686820c84a711dc12983411a160e1c68d4341868234a223bccf508eb337c239ccc908e332cc1a2cca3066f3234196cc79049708846324229981606a2110c329065a092c1148c2d18120882196c32d18b10ca65fa825b979a2f820d0cb65034108765b181a0839b096c0e6821d1d9d07360e68ed684b7096c194821d1d990ca60e68ed4857f0afc74783371d090afe15f8e9885eb0bd474683371d050bd615f8e9684b3096474583371d01096615f8e9484af095c19c8e2284af061c717425584aa0ce47104255830e38b2127c24f06723872127c1871c510936126824f03e63572127c33f1ad5093619e8d78847708ec12681f31ab5093619f8d6884770cf46bb422d845a08ec0f98d5884770cfc6b3422d867a35d2111c223045a07cc6ab422d867e3592111c33d1ae507b60f68223070e348a111c3411a61084e12c8213070e3482109c3411a5d083e12b820f070e347a107c3411a59083612a820d070e3472106c3411a55072e0e5824f039230c411d41cb865a31720d4c1a9049a08b41118c2e83530cb462d41a184260ca40e5820f035208341a2419f833e068405282f484cf29bc2be826688df05d4318862a88db05d431c862a80ff05d4043807e86e729b42be837288c71edc53442c182ee0b0222fc1750c5509f60ba827c854f0d24153445d80e601941f9445980ce01dc1f9445583722acc0dd40bd82f202f2224c55f14dd111e2ab8a6e887b1584537443b896e29b221cc78914cd10de3c28a66885b1e1c53344238f06299a003c0071009107e0008810883b25ac536418d831a28f220dc005108110664b48a6c832306442da44178f7a29a2209c7b914d1102e0bc8660840b056c10242c780020b1a0a2c1770289101e0bf86fc880b05d403f43ed82e600c20edc1db14c90bee00282fa87d712e453643e3898229b21f0c4bd14d905ee0bf817a8317062c29041d783ae2992037c00300dd0f6e0bb86ce856f001c15b436f86de29aa1e4c191148d0dde1bb8a6a86db0db453543c593ee29ba004c009149d0f0e4f88a6e878327e453743bf93e629ba1dec55914dd0ee60ba862a876f1eec53442258f6e29a210bc0090b7d07261128217181e30446038c05032a047c5f98bf717c62f2c0e44217876e085c5e581c917ca2f3410983290396083c0d48345041a2d8c5488b64876f085c5ef8be31796072218bc311062e05aa1d9c8e5162e23aa1d8c39704e20f5a1d7c8cb119e29ea1b8ca6b06da0dc416c83a9809605ba1a2c34516ed0cc61988eac874b0cc47554217842e2ff20e5c1cb17450ca61948bb0874326b44d9827e872b3a1c4e68e88872736941c18da68723336c3cb8cdc871f37b44608dee871b0d34061834e8713214418988e6870f34641a48d16870b1e04533437581ee2a9c07a437385ca13021b5c355151e0d420eec1dd14c90d96285818309d50d8e380870902d90d7e51f860486931fec53343478caa1a5214fc29f14dd087e0a8828f036d06c61b98a6a835f1c2c386816c835b05cc2f5419d90da21a40b6419788020ff453c410d91d22c6c472400b833a0d1c0cb81ad038e30dc0d8800b179604345e9821f032a2f9a005c21f032a06bc5f58bff001630621a3c32d18c106766398c71068e06746314347838e30cc1208251044f0cb462f41c7844e0d1c10b8bff038e06bc5f64347982a085c5fd8bf31826301c5588c04842f071c5f48bcb039306645e741c7833204345ea4199842e0d1c1a481c703920d140cc434983962e921a3c32917650d165358a6516ea01645b943419a4a001c693433f9abe00146b0433d9ada21446b743399c320a8c70d43379cfa13f473f43319d520c34753421d9d92064476541cd9da2002476941af821a2f640e68329035e2eda086c21d0662072c086433186522ed2196cc5514d21c3c62b432b82ae078c0ee4329975a070c5d7432792762c4c49e4325872a0e3c0b741fd875607f2191c55d14dd0c36504856f14dd0c2e0c18307829e078c0de4305891a122c0b542f989de13cc53c42f794d60a8c1bb41238d2e048c34a42f584ba0d3a179c09501ed0bc672e89771cbd0bbe4da884513490abe1198a9b046d07562608ab7097502ee44088e48107299453582af0a160a1c1b681d50176020c0b7427b9102)) (q (ReplayFast.packedGroup 6 0x2994027850b05ce016c14341b789ea06da2efc5df000605ba322c93915fa24fa320c74f145627ea0dbc041036d05660ac843a8c7b20bc20f463b940e27ea145c12f051603d231cc14b051e08c2318c90311cd18b6228855e8a43210c29045cf8b9e05b2315c843083d18a651489fa8c4f1f2c3e881b88c4b03dc03680f88c4706dc04d81b88c431a5c57b869a813f08c404f82348bd30b3c1aa40cf819e05ba02cc05914d510f6537843d091a17a4182443d94de15b4224843d0412097a2f4c25f0a0117560ca82290baa2fca1e5c3cb15ae0f322c5c39b096715b41e6421d94ca055c0f181da834306842f48e311b6a371c6d7858a8393087463b8a6518c616ec0e48c7f1925089e0d08226891f17a4259424f9c6217a41274259834209620c3c5e9030d0cf610e848e865b165419e422d8b2a08b2022c21d008a0cb467e423b8b2a08ea24fc595093d072e10e81ca8c3f08740e441c7843a071a110c21d008a0882125c21d008a092a30ec045043a0cb467b4229843a01141144195843a01140ca44978016125a24ac00b092907ce10e8595008a07ca23ec1a108f90afe0d082be8907068424142f583420bd219cc1a1067112de71884b6896b38c425a42558bd2095212bc5e91c16095a30dce311c6918667188e368c2f26b44d98a7a81fb0b941f740fb81fa2a3407d461590e221cc0b64613818e05ba208ccdb04923372204c409082229e2308c381007a0d4a307ca6f0e9e28b41e1460b8e9e299a302cc070d5230120d4cdcb057a06a2301ca690e9e29a417587f316061eda300ce671cd20bc47268e508bff39742ef8e5e82e7011410e8c7702e517f61be837f14f117ee12e82db06ed17e647c88e68bdf181c2f781ac85e7010422882f28bef29ac1c98db28beb0e4c6d745f3850a11fc15685e68bdb108c583838483331fcc3a681988bd725dc2698a6c89270a8c1b643958a16145c4238251936a26a2005c21d0926002c2dd8c748017072c005421d9852054461541a1872a29b41288a64808b087402281a08bd3383c2298e0c8bcf3b1c0e645e58c9e0ee22f1c50709d5178653682e50a0e10ea2efc98b131205c22eec4530882239a2edc64f0d390b1653582e50589176651589fa8baf0a8c48d83f88a27144c28489a88bab301c08f8c048ba7015453545d1888210d22e7c819126d1736172846107f1014e02983ed806a0fb22e5c699022a1a52023ca2d0b020fe2019c033008e0fb222fc64f08bd172617082c6807300e41f64081813a02022e3c6ad0d5629ea2c5cdc51bae37942c545c59026107a0fbcc8903ee322a0d4cdd11bc237ca0ccc64f070906560cc81950351170e04784ca8b8336bc2dfcd831b3116f672e898b1cbd00b607d802d01ed16ee64481eb191510566f684151bdd16e671f8e508b6f1e8c0b845b5996232e213bc21104ed16ce097816e828310b40a083848b6326f44d245ad902e107a2d4c129056d169e18a830f02d5162e25884790966381425a82550b1516763c7859c85c70b8c536455b94ce1e442ad45a5980e30142d0c12d0b3f04cc0b742e385c607522cec79514f5165e6f28df48103020420245959a820b446a1459180aa140a1b1c3631349162e25c8e37044e390c2c4ce551ccd094674385131d11089e23e8339050a11fc11382ad04a1161e3c981708b0b32e466745838be206b22bfc149028610e22bcc9b50a4915de2b683bc8adf19441dc45258a36149228ec51d14cd158606480cd02d5157e27a80410699157606480cd09b1156e37584388ab326bc4d44557871a132c0dc4137826e04d453c454f844a2c0c20b446588ca031421a45438e4a1c7c193453f8e061bfc0b6453d806a0bca29cc14b02b20512295c12502721a62160c6ff0581149649f893d103a1b7c0b845219032107a28fc7cb0e0a1f0a28ec64b0f260ac61588b010859146e4b9897502e11466323846e8a23079c01f84548a1b1c144db89aa898b0c2406684c485e70a3c1794503806a03340c083ec8a0329bc2b6820b064513b63e184e98fe6299a270c28f010e03da26fc7ef0f8a105a26ec1e303ce09c226dc18504490a6614c841689b31224243816a899f06d455c81b6899b06fc265c1e303ce05ba0eac1d514d9132614982ea898f0a3c0a581b6898b00dc0cd83ec86330c6418d816a8987213c472447b91fe23e427a8041069d11e615e8df481230244124822e81ff03fc54e80f888ef38f4727424f9c66384412744759be237fa0f9c1f31bc511ce6e68dde88e336ac6e043879afe36521a0cd7f1b350cf61a0833c868b338467b433f99c233f2110c22119950cde65a8cca84a732d4668417382e63292111cc67190108366338c7a83e707cc23d8dce83e707cc23c8dc283e707cc1c38dac83e707cc19f8d9683e707cc106822304a635220f9c1f31b01083619b820d08ee343a19bc32d08ea33e2196c24b08e6338a125c22108e23332110c221068a32da110c173066e329a0b9c173065a32420b9c173049631f20e9c1750026097c0e94173845208846344031801e00340b9805304e600c2260c9230c25124649186448663275c3724329947220da155ca410de50aa651f898e84b70aac1544199833212420d4c19917ee06a41948c0c84530664114825b17f10afe15f833089070afc241447d88fa120a25fce5b1cd912f672c8e6c8977) (ReplayFast.packedGroup 6 0x20ac2e246fd875a111423246e98e9a1ba22e0cd9114d635ec1c985c08dd3194c37e440f882a05bc6f6840f1bdd17d66c88a6b1b0a36642fa40099242002231ace671ca21ba42f9445f8c6a117a3bac81f0ee91eee66d824919b91e16365891b11e105160a581448aef29bc1d185768eff05e40b8471584ba0d74035447f88fe0ab2367c86112361b3a389c2930825179e3c285e683431c4c3c281a082e71dfc5e58172844f1e1411344718e2611c2022cbcb0efe0112254c71309510ad638982b484432f2c3bf822084972f2c3bf824a8c3b2f2c3bf861c832b2f2c0ca42d58efe0b5224bc77f092d002e3bf800b195a330a0f9c7130efe2f2c38a81f2850b1e1414242ad8f0a0ab23dcc7131b891ed63bf8caa8f671dfc65447b18e26371a3d7c1af0825161e3c885868be71e1424185f2846f053c34780a5046d1eb6274822487970c3404a83ca8f5729bc14f820904c91e960a889388f37339c65883368f3326dc38289a48db713f40dc46d78db61b5a19fc33f041d1e5e27e89a48d9329bc50386c88f1b2b441a5478b82de097416483528f1326d44d2451f8fe61cdc28f404b80ee012c344421788d2085a053c0a7014606fa3c3c1370d39182e2be860b14dd1e16533878514da3abc51a8eb08f0b3abc2c08eb0892b1dfc65584948cfb335433e47838692105a124c249048a05ba3c0c18514c91dfe64f8ca10ea329a43a88a668efb13f43ba477b807e0e0433847798cce39523bbc271079d1dd64b9893e868b0d1419645d584e20e6c1eb4229979608a42ea477391f21dc60ce88e68edf145c6ce462b90ea18aa3b5c845109605b23b3c9b5127d1d8639f874102d9181612e823f0bf908a630282288ebf195445d475d94da1364172815887b71c2c1ed4419853a2c5420c475b82a224da192cda5064a369a3a9c20f19ca33ea1ccc39902d51d261f78ad707e1083e38a820e865b1c5419642138e2a084a24ec715093907b638a81ec8857109c21583ee87a705bc13882cf07a5170e48188f087ab0f541e882cf0b851d1e2b285690dfd1d1653682e506e6025c21d40ff807603fa39ec2a30bae01ac344465990ee196239ac05f00c60fba399c91b021901ae1fc806b07dd1cc62be858107891cbe3e687c28e5b082c1da80a100fd1cae1c78ddc8b6b33a433e83910b69134626885eb02dd177e2f585de8ad715ac0c847278f8e1f5453d455f88a623e42af45df89a2177a392c08d02011c8e04b83e28e3f29ac1bb8a9703611c76535850f00ae0db238dc6ed07b5176639e85d889ab13b426a89a68e330e7c1e14717896e29ba38acd090526341a0e3c1c718ee31fa389cdbd073e36ea276c4ed14d51ad61868a0507a11abe35786b502e11936220864c8e2319542e5465b91f2114c32d80c7079909860b5856104c10b5e16b82c68e1f023c07a807707a5160e4248582831f063c029470788a201041ba41d38cd2074a381c939162224f237fc1e903ca29e237ec63507711bee6318223192632542dd8c7504191be651880088def28ac39e8a0713f51bd640b819d083d1bce13d88e48de31fcc34c46ef812a08c2304c60905cd1ba673182f4896f21ac25b46e790ee246c47246e599b6091466e46e387a62a841ea44b7940a12da36cc7f304490d8e4db8362893312646628cd28daf281c49b461991f221ac4784595909e269225bca6f077e2c3c1e044b597e62f2c0ca425784ae12da116c2570969083e107822c8397072c64b41c7838e326225bc619096d093630c8e44847708ec2ca824d1b191b5611d8d888a2f08ec6c342559c0e0952276c51714c9020e3a287050f9613b202dc05b01051af607986bc80a7030402946d388c229aa26fc4df14d114e63a0863707710fb60be853883a700340e9405180a20fb217ec48705f915be43c856e8da31cec3178649077106660cc8a668a9f153c5344643813229743214223867a088a13ec65304f91b3e47e88ea8d9b0e5c2e645ed8bda299a365c84f109a05b2364c743077d1b1e537830507791b165028a6e8d87120453646c19c0a095235fc4fb03211af628d86df12711aee36d83da88cf119c21a448f891e12d21f6c0c103020fb235cc4f50bfa19c202cc05914c91ade032806904691ace427884d0d4d186e6f981878c3638040c346b18fa61a8a356c9851cbd1aae0398079046901b6036807504691a9e3a6874b02d91806010801f0b49179e71d8e3f1cae12fc23e82850bce0ab423f860106710f2650983c88d4b29a414986a3876e2c3420944759036107a127c475049d1a8653c850503d2076234dc84d035d0bb642482ec889329bc1de8add08911a3e0df8a9303791a2e33f816d109a2392319c6330e761722344c0cb02dd1a1e1188071046d1a165338cc50722333c67245d597be1752195c32b14c91a0e020828f01e91a061d1856d0ac514f622080cd0a7919fe43a887902d9172643c865307710bf61d382cd05fa172233ecceb198a333a33bc51b083119ce53581b115960b9a2fcc86b0bf119c61a88ac9069d00be017804b01e919ae05084048cd302fc060816a8ccf18647214665831206da331c50b03c119863e789c30791197e04a865a8cbb2b241e844d189a225dc536465b88a623e41e84659945a27ea1f9c3f515960fca32bc3d5153a0f3a328c7f30709193622988e6850f23440c6405b94d6))) (q (q (ReplayFast.packedGroup 6 0x13ec1ae4031818200c205fc0bf0e590b063a586ed0581081e0f7820684030164100420382a2080a236c6ed05a51066105808704610d9e346840a867f301c602853b0b490cb60a8878485f71fcc20b42d394ce195432840d781ae13b44238250858f0b4c16342b782fa131a135c18102fa05aa0dec61d0659035e0208a6b067e111417d8a6909fa0bfc1aa80d714d60a3c27689a90706111402089a711c21a6c533884f109a29b4353826b0ca60adc23683750fe6172c28d81bd0dd6106219fca6714d6010414784ed01ae29a419f826b109a213c3538a6d0fe6195448d88eb08a60bec3c184fd035e0adc2e4846d113e226c1ba893f0b96146a135c6e904d50cfe276836684d71a6c4d3884f109a29b437486a70d961c6c37689310831083e672833e837b09ac28d81bd02e10116022820e8f0b26d441089368f0713b44d1841b10a20d3239cc4ab1bca123c6fa86c10b13392c5368e3b05e21622129c2d504a5135647e8784883713f426a41bd905a207c20d41bb837a2a340dd41c983921eca37dc6fb0f651b666d887b88d7726d4385876b135119ae3f9836086af11141ab464985ca1f9231bc25d06a905fe6038c0502fe1692050c46b0141184639b86d88bb3079c03745398c9e14e22d6c70b035e1dac2d645a98a3a156c0b8456b811219aa2a2ca190a6114ee00286ae8a6306fc0a8893686cf26a447384fd06cd148e02e80f68a0b1fcc3db41e583ca1f62268c24d1ca912d637586ae892b1ce435d44719af629ac6c8839308e111be5328c770b76092a11fcc6314ca31dc2dd823e88af3664183444d8fe60892221c8f9108e239a206c03b037d0ec667f821286d339742688e5e86cf114c17d43618e6e1f3420b40d781ae29942878a6a86bb163c221856a86b701043de435199261eca17dc2fb06990d2e1bd85e881430ed405042b98ada0ae219ac6370e750c1e6d787b881af035c38b8a6682ff05fc35742fb86b60d2a15bc64908dd08fe10682d483a302541d841a38412082c0b540d781ae13b442382508253176453340dd80d201e41f940d789da04a43c080dd02521e0406b804114d60a3c27689a709fa0a541a8836114ca14540e88ab902fa06040da8265029e068c12e85750c0a16a42fe412981ae29b40208a6b14d213b453285150a0a04a4428835b060626a427e84c708aa0a541a5826504e60794226820b14ce29e43eb8566825329b453480d714ca29ac54c851500820a3c27682fb0fea13f427d89a9134e2134427869b02520eb422286fd08c223841aa880106ba0df43ef8a67037e1a9c3f9864f02a214642e58306825329a42768a6b01ae299428a82fb0fea13f44d389a90d3605d4147884d109e2a640208791025206ac3084129837e053c0a5826502d61fc416f8279066a09743f0808d00d6299c11f81290a76148c35380f5056e08d43e68782860f146c19342fb94d60e4c6c88d7b14d2299454c8cf118c6187c0e384950f6a014425a86fb0f6632fc24c81ed093e129c2818dfd0b7631dc10682d5197619f467f82130a2e36746d987b109521e6a06ec8511345035e02084ed01ae1e044d189a710a213f4228834c81af03740208a6b051e13b453285050fc614c4428836706b60da44d484fd060e131c22a85110696099413981e508ae113453c87ef0fbe035c20682fa8a631f8c535854514d6037453287e30fea13f44078a6b15320374020828f075a1114230858f06aa20041ae837d0fbe06fc0a7814b04ba0204298480f94d213b44d389a90fc629ac5328a9900820a3c34d81750f2214c40a586108a8b08242a485448feb01042638455069a0d441328457089a0d741bd83610fbd020606480808fbf132c3ef86fe8fc729ac1c98d911af629a45328cf118c6187c0e384950f6a0c0c02884b50df61ecc65f849903da127c2538a990a0637f42dd8c77041a0b5465d867d19fe084c28b8d9d1b661ec4254879b94ce1e6c3f187f48a632004535816b04ca1fc416f853104f201ac265825d101b053c0df479185460d84475845306a91846535828f0d1e078c2b686108e771cec2f24611812a114430885d4814302841f746df8e9a117a203c6eb12ea1b7c3c88406846708cc559823490170b5465d47f594da39bc3fa87d71d390e9616a8336855b0ab4731825907491fd67258a6d1c760bc43fa4809874a0ab2403cd851b3120166d787b91ba117d62fa87b8900720843b3480194d60b641bd8278894b053c12e41a19bba334c2da8cff0426145c6678ce5094a367467d8db3041e1ec46c184a91b3206823f1ccfb0fc51ffe65d879a8ffb083c65d8cfb0f3733143428ccf0f351fd66ee8dd70fe91fee6f0861a8e2b33ec10742fb82de097417d40cf87f201ac06741a38346053c38a83508feb37942588479091e1b0425c86671caa399c19c85f28a8b082c2a2816b0fe30b7c16347ef881202741fb40d78aea035c1fc45678aea159c19147e580d609722b5c2910ad51f8e10785c18b821ee23f0c25d00d6148c2ba86bf0bf90d561aa8a9306a51f7e2ba806a8b1312e43338589044d1f766e98de1057a37ca3edca650a1629aa3ecc28d03711aee37686ba8b6704a42d94579943215e22ecca0b0bb100c601b80308faf28143204295852a115c2b547d184de23c23e0c8f9108e23c23dfca17142229ea238c38708e11ef6222834c8b8b) (ReplayFast.packedGroup 6 0x1ffc6588cc500890b063a8854e852f1dac23a816c852b1b9419f405b8602016a0fec461009e01540fe80ce84cf0bb42e141e181960de20c9c34903c1063602a816a80b7016c38b8a6682930eac187412386f6217a056c2b50955016e53387f30dba153c3a586cb00b62b94056800f0b46048c02d8ae5015a003c0a441238246239a0a4c915123a1fcc36e88690a7e0edc3ea87c7054a153c3a5819d0bde26dc41a850d0c0a21742a1881f111227240b881ad0e4e192c3d08366815b1fcc02d854f0b461b743a586cb0219016e056848114da0b0402d86dd0d95016e056848b091a20942408a6d00b60634056848114da016c43688690a7e0b040ce85ef122a24743f983b70faa1f1c152885d0a8606b43468691136e20ec2868605103e22244e4817102921c9a0c6c8e70247245448e87f30e0a26dc41d8b13024505263d0840a815b13a402d800f015a1ef42b684488247245448e88fb0fe60edc3e382a50dba0b04286883b1392206c449872702da288c0c685ef0f420a5a056c4e910d615b4224405b80b60434438405b8dfa1fcc02d85a3021a1b742a7874b0d95016e02d84810916123453688250582043441f851911d5016e133886f10d60a7c2be8a6d058206741dd886b10de0a7c2be8a6d058206742bd858109d2159c0a487f10f72142c4db87050fe60a5423088e3104a17bc0c9829702f2192c091852b106e1824211805b0bfa056c05643bb909e0432133c87b09d21ee428589b70e0a1fcc1d684c50dba180c2a783b7053e099c3a587d50f8e160441886cb0776216c30287751036224c47989cb13921a9c1528a7b0bde21940c6487b821a21c228cc84d109e1462438c705109a213c353850490cb1e840b8482588c20eb441242958b1a0a52431c44504da119a121c37b0702090a36ec7f30db9063e0c7816a8dbb1d342a746058dba25d419345198fe60b040b686a70c9e179444d85188487090c302485f85b20dda133ca6f14da20a4133485d9106221432242978a3624f43ba8296815b02b40ed41498292299a42dc6cb0a1905260a484b690b31f4c3e14855809e0e2c1bc41f183e205ba173c04f05cd2126095813102dd028e051822e908305bc12e804f06f120962b084450869091e48d83b283c3056c0f04243848e090c0b743ed84120fb23a2c5bb06a11ab6536857d0e890f1e3568e5c80ff082c03f43bb8d9623c2061c0b9018606c20a4c3bb016a12341e3856106260eb42d184610ba1050e0a1814908450eee1e385a3104a13a41dd48318e0a1b2c28683b711e2272c4798830907f21b4365810c907b23f407b483b8e0a0b042a783b70e9a20c241cc13100dd20d63828831076d1786536857d0bc1003e151850b14da003c0fd45198a320ee42e5889f0a3619121e3c3c7090229b441a8a67021a1fcc160854f0e9a1b2a10bc57b042d20de02c80570d2920d61e3848114da0b4448a891d14ce1fcc160854f0e9a1c1441883b6878f0c04382883514ce0434282874b0e9a1b2a1ddc3c707760ef241aca670fe620d415181fb14da247448a82d10a0a0edc3a5874d106120d6382883489d31d44274854e906b015c02c850b14ce1fcc41c8a67106a0b0441b4839801e1a54327810d0a0a1d2c365400f94da0154027857d05ca003c3a282f704ca19aa41bc05900ae1fcc34a864f0d96043241ac91d122a299c3f982d1076e14143a5874d106120ce05c80c305ed20c63ea87c7054a26dc36589ab0c8a2724506872689e313d41b2429589e20a521a3c7f3068d20a6536857d001d1c7e05c80c30e3d209e02783810ce520965338602898b0154262482388c210d240bcce5042508ae115821b04e91076114835d17bd0a7620e8b01053911b65338a3308d920560d7849502d9204e354810081f3010422280f885630ac453348118caa10b2407c6ab02dd20266d984a88f230d141c887908feb1e44110839106891fbe0f1868e8fcf208442b4457851e06da187c30f0fe109065358d910726115a0e6c24103991f963e687c28fc7193c34a435780820d5a3eec7dd04a9119e06284668fc31b546ce47db807611523a4c1c30e911f661528a7b137e24ea029c053017e05aa3ebc91d0df1162611685888f7b281432047138e2608c239cc6eb0e711ee61868a050891035e3ed80d68f6f281432041a194d636441c981a08b1309542c4428987360a223d6ca050cb1099e2be87ab04cd1a1634287148d5f301c3578c048aef15dc57187ac8f6b2b8c1de40d381a629e23d9c19504191ec66d986ea8f5b0e8c144472f8ada025411a44778e6e1cba06bc0d714ca143c53542599c8239447348339057e09040e6880904b2399471d8476809b0134037479b9bce37d23c8ccb1198a06f23c1c91b11d51816302823d0bf91d76733873d9cba177c72f472d945a27ea37ac2fd04c605aa126c24d0bcd0f5622883d4801f004c007875c893f1d443d641d3802600540e9449d908603b437a423b893a08ea0f6c1ed04750a160f6849e84830a1412044a98f6212a2376c7b11bad1bae3d88dd48397072c3da41c7838e1ed2109cd0104251af664a87b28b0316045368a3514cd074622081d08cd7246c39e46118c2229a21b0c36114d114162828a688acf159c53742b9857229ba328c36114d1187608486bc896f12dc537453b85261f9a1aec66b14d10cd643683348183)) (q (ReplayFast.packedGroup 6 0x214417284610a1e0db2359c7990d661d023dac86d0dbd16a62c085a8808b31dc5328c6300890f163a783c48f5f043447e884f033a23aa3d6c51b01a91e9619a84950d951e8642382508f2f2814401478d90a20c044d1460b8c161cc235fc15112750ace537857d05650a6e276850b053519160a884ce8c6f21b422f434d808213f41a645e9807e079c0dc44d78f4a191449f84fd099d04e632a87f30d02246c09c85e88283299c3f9865502810d363c6834c881315cc35f42cb85960b1a196c4d70f2d0b6e535825d0a1e0b9c20441b184ba0b6c0d840bd846a08e4186832c8127053c31b40718d56024c03880bc8eef13f44db851086a70dec1a9434d89fa01041a64775812a15b42af4771927e2bfc49d472991d22c7c47346e18dc21ca23abc847136a269224ac70b09291d56386868a8d2f016434b4009945e1fdc4e580088bf717ec53740458b7601123a2c64f035d17be53582ff0bdd1d0638288588e5b09c41e741df937a077a393c12d0e47023c07a41d994ca079c0ec471d94ce1d3c169471785be0e22389c84f0359178e24085e2849b1b040c3825704991bf6276867285d329a438282e88ddf211c3c446e9831e06e2373c2d10a3624e2372c293008203da371c41d047d1a8e27a81e308a90d4e16783528ad739542b5424987fe0924138437394da141c2408372824b10e4092838483bf211c35141dd94ca077454c81de8dbb29a439b829c8d471c144d2469f909a26a2346c4431b2235ec3b746818caa246c3f98698853b29a4382850481ab0a7453640d381aa034a32ec15702dd115e0c184568bc713d418085e28c8f027c3bb462f87360efa2fdca070c1d17e62408680827704ec1e844b194d611ac172871c881317ec0b742279ba2379c258848f09721024113454d94de1ed419140ef82b60e12074c0e901de0f321e4c3a3079107ee31786470771042e2a681fa8213042c08486ae83ff1204536886b14d228143208a668397072c64481c70c3e318c55f8c8a8087010c0ff41f78d3617e209ec7f303ed034609e80d08cb70bfc431465785fe209226ac86109a918f643587b68c771d3c3d6463590ee1cb2045c20b0115048e0918a6a89e30c042784631904e29aa316c7f70fad15de2bb8a6e85130a2453744778fe611da223c4ed139d0ace53782b3088d183e53783c516420efa0ebc1d714d10b5e44082d68c131a8c5344591862a1642302c8670dd11276072849c83e3007400c81f0898f010426345fd8082133a2fcc70d035e1c2c0ce84748ab30b3c1ff86e2816f27242ac407b813215ba013c0b7004e01ea015c37700560db22c4ce3b0b110d9e1b38a6e8be728345098a7a8bdf09742eb45e98b9605c22c4cddd08f206a42c445d794d609e454c83768b6329ac42884f08ad738ec71f856a8b271d0c50383c48ad729b472582f10c69157e16683cc8a9b0c4c53541d9809e07620c8c59303210926124814f045d152e27a867083af0edc58482248327064c55c81d68a6f024c20183d08a5329ac287805702561c7208fc695023e1a7a1d9c2a308c20eca1c5ca6b009e00bc1c5451994de21dc30741fb94d611840fd44ff84ba090c049823289cf299c2ce87370561132638285b08813399c72a86670d820af46fa43f3861a15b41e2438994d60a8c17b8a9904f10dae391843a862f206431e42d78eaa1792145ca6b0e3e0dec1b5423785920b5a0f4c41103e1062e3a1863a827700b4138400f801e29ac2858a648093024c28c8232801f168c024800f0a9614a429b854d027629a40c587590eae1b2a0c5c9a10a0a299a09dca6b0dce13d41808a65030604ec53386030992144411b816f0d6e1aac1f9413b86f60b6417b88e908a617a2024c847009103460a8813b0e2501262a68529001e168c0f48631025205441478095013e1cbc2a5858d0b3217e41d988e70c9a0a8c32f865b079a01e406c816f05a200bc01d80f5051629ac01480d100920be453c838b09fe062c172837114da139c4bb8455138e24ea0f4c9ef0ad62204534887f035d074e3ed816e82530a3c377400f801e29aa038c0710a31003e532854b0a52003c435887f110229a43a181d30f5d003e00785a30251074e0c184f50082189c0c7c4dd07a904a6534874311ca26842828a6680cb074c18b818e801f246c1c4854b0a5214dc2c6859915ca0c0402084f50546060c53485d7001e157c3e5862703ca132c0f4806508120f3c43581288baf031c05c85d68abf0bac533438994d60e24229854b0a52157c04a83cc8bdb09ec37b455f8602157a1c4c38910fe29a43a18881035e15ae2828a668713168c4738a6b0712211c31640fb811203ea028c66900a215ac0b54567940e21dc314444b94ce1fcc2f64097812e033a1fac2cf0ba904ae568836e80e7023c225812b01e90196039806507e9155e3658770879f19741e7451980f2197428c4543867a299463b8c7f0e8914fe65c8a6719aa16d228cc07900e20f3a286c46109d30b9403544c5808218942ab409d813a05aa224ce67080b0ce42f943c98882119a1e1c74107710eee4db89a4837b331c0de438b94d60dbc56a827883170e2c0c543ab94de09ec1df41f78e6e136a045c00d04be022c20241f19912322c53281f703e10d9e3a783c2861f09c432b42ed812a0a3c38342d591f60f22022c229067a31fc1a8820d05aa) (q (ReplayFast.packedGroup 6 0x117e348845e9087050c6e8435198fe0d421fbc3f70ead075e0c281d6862f210c43a831687ef043c1fb485b85a21dc22b3c7430acd1f9642d865114cd11267258a6d1c760bc42f6866709723a74224473f8e7e1c2c3f2486786260d92376c3070dd9219642385428c6b281c31a48638fc220ea42fcd830dd5094e405825290bb29ac53684b10fb6169a375c6e50dd5089e6e582268a5329ac172846b0a51216e3f98a66817302e406383f090b3114c22088ee89cb1e0427289a2907f21ac4fd483b87261ec21c7c38f1bba3782259c095096520e638589a4884b2144151842511c920d6535836f0a1e2992037c1e7009e01ba371cd830dc5148653781a30aed0fde0b6867f105e14821f8c3f115ba0fda388c16d035e1c6a37ccd8506810f8653683eb15c60f821ccc39d073102a648d87f30e21028e05480a2887f272c37c4437861a10fa0c9c42d032610da3e6c18309ea14423d6ce5d130e397a2efc4f50bbd13a62be84e88f530e4c535445b88b612a2375c6eb08b736446cc437794d60df422d83768f4f048c0b7479191fe111447346bd807a05ba111c2230d7a31dc1064627899620e40b745458526189c27e85448edb0c34503832286a316ec1a84721922a23d447840a18afa0b9405040fd8afa03f238ac39b0afa068c11b46fb923620da15cca6f0afa0ae2361ccc50749148e0308522832b065435e8c770f65125e24b86c28db308a419b84990c7a1b62375cdb50dd51bb66da86ec895336d425446d59b661bb21b0c6d506c11b9636a8d9e8a2f145c1b046e38a2e367a109cce70425198e67387148397072c65e400b8396002a0e3c1c719790cde0e38cbe8453071c005417382e60cda111c22904450cf6114833c832b065411140fb802a03ea2fcc5a30bf106263318a64824f0bfc093414583120512330c7cd0dc9164e2c98a6e8c872854330463b8692070c089869c84eb09d453745b58c9e1d341dc4543923619fc478441394ce1cdc31d87cb0e0a104a20ec67f048d092e6788c770396299c662824b083a07b42a185b4850323d414040bb908e02ea31dcc770396072431d8cf103da0ec453386e30c851b7653582ff03f11b0e24c86c28db30ec40f646c38f5a07b22dac5b5076119de0ca833c8c8732fc65d867c850b33c41428643001618ec5338499197a32c453487f30ca22f7c11486dd0df5190e63b81ca8c7b299c66283910fad18ee0058cbf093116d665f8cd30b6909a613481008c731fcc328424b998a299c005849b09320e446588cbc837b092c0de460382a224da045c0130115064e532834902b6064a2fec0950ada15561048638837b1e440de45418af61bfa297c29302a21c842fe451d872e1562187c39b061d12466ee81a881f7158407d445d94ce1cdc3f9851c88b316ec53243878cee29b211bc56d042309d400784810ac5050e36c8d91070d049e2228466806f299c104883502ea155401b816b0eea20d40ba8209006e05ac5348a650d8615542a0855310a218f431d8a6d0a1e08dc17086ad0c6205bc22c845d08a21a0a01bca69106a299436185550a82154c3a88851006e015428282eb05ae193c3f98603132a0a4c04c8181024e18f431d8a6d0a1e0b9416286ad04ba114441d41278eda026414985550a5e1d441e78451079a03d416880c700ee132c0df853104221afc4f189fd028610b4093814d0f4e190c24887a89077116407a483594d21d4434d850490631dd40d1455f88a2157a361ca670d860bac33a82d68d8729a434d86c28ebf20b439c47178a1e07e2361ca690ea208943f98a668d6321344278a690d361782146ca690e0a0a322b9ca330ebd10fe503854c832315cc148843f0321178653486a70a09177e18485a309d505162468144851b1ac453441678d861782083c71714d503ce138816f051a0fe2078c10701e203cc0b3894302ca177c4c6479f8f3e299a414cd9114d60e4c25344499caa11222b5ce4b097215aa0cfc19f03691dd6228877483f329ac23081f8902328b4408472582361c921c6c04109ea1114184838c862329ac16f83108fef19a4080431186220db21fac01d07e91eb629f83b08e731eb4536427586462b9413a46638306198a1e9c63107a517de6e58d910daa0d846ce82b50bee38ec39c42178a2a085a39ccdcb057a1ce2250c3010c610a8653682a505410f8e06783e287db12241f64361894236446ce423f86c22fcc0ca86fb047e1fda413cce9198a334a22fc91509cd0d861b08bdf04521bec11f87f686c329ac1b08cc5039232c465c8ccf19e21c546728ac314ce29a453287510a0a209c385845f000200c40d1445f835e117c26682cf07362092266c28f0f7600ec266436194ce29a43f98360841b08a410648278ea21e04282446d88da19fa06bc19d01ad2096011801d061d207640e89730ee1133666d84110422133210dc0b9018e0fe210ac21b042a133a3ffcc7f06a11f8e3f1816c8ffb0ec467847f799e21ff23dcca6b0042008c3dc43cb90de0eb4473428d85b229aa0cbc451079503fe0cb8271051a04bc07f47f194d21fcc20b47db94da143c41447d799a633a23eac72911d621e4365434d936a0d3213cca6b04f20dbc276878c88bf03840ce845e879728141e5471987361c623e3c30509e11dae0d7876b0f111ef61cd856d079d1ee623085ee8f6f2144258474180b2) (ReplayFast.packedGroup 6 0x26cc16a4051936a23e43f340438086014409b800714cd04560a3868e800f045c303811514321cdc0038495066a1fcc09587a50532206c09d8a6b0f4a181c24a819d025611d40f7881b0fe6045c39b8299022a001c0208a1900b21b4c17f87f106da1f3c27684d70c5a25bc4b8845f0fa104ee0208557021a23cc47d891d054a135a09bca670086016453680ba82570cd440a411385a2035a081c04100b21cdc3f9851f0f4a0a64078810d122a247434887f30e6e286422e82b10a36161c3ca878f103e1df430b8645128103c639b851f027a0cd4535804114320bfc23087f10a0a20040d781f7103620ac2a284cb0c3a1dfa05dca6b0a1e1b741728065021a0cd434d87370a09019653582a30256124a028c0410086286402c8a670e6e0cd43f9829900a2117428d84d7103606bc282405194d629b428786dd05ca1ac408682a309262b4441a404380ca044c0218e6f14ce014424a86070bda0a5c081405194ce0bb40544043808613d40c1804114ce1cdc08984510a3e02ec3f98a6b18c60a64278830106961314245848d01e215846fe8050825b1d0c24a85ed021e1412089c065025a299c089845d0a3e04f439b87f3053204dc737849508a229ac0818a070bda043c2ca821109fa0d3429786e682072f7c533851f18c6088c2dd84511d3a04ec405809505e6040c63b87b28277377415e8dcb0086104c53583931b22129c15a84ab17be0cf4533851f18c6088c19b863d072233146bd8ccf102e1dbc3d88de519e21a142e085888207040c34141378a360e6c02084f5036e188c0dc85e902a209c40f583d5080e0c340b8893d1272054c4c980d482270194002ca671466125439b804108ba147c48d81410a3605c4002882d01e213f427a81110225049e1d18126825b0194020845114ce117439b87f30a360a641cd843709ae0b4425941138ee219fc0ae8572817729ac047c48109e10226284808880cb019453540898902177a032ca6d08a2023c228806509fa26dc1a68041059e03c4533406594da0194044810f0b2902260448a6d00ca246c28780590afa0b941cd80bb10a221343db82c506da1d842348a6706fe143c228813b0fe604f43408323053208742b485650082097409b8722811f15f4172808f09fa26dc1a68041059e01cc533408f94da019402c811114da143c533813d043a29b41cd857d0a1e21bc0478851084a20e413d8296811f29b428782c50c620974138808f0f7901ce1cd87370fe604f414c86230bd206e4138816f07f20f5403984690e8d0446087859481e3114439b87f3027a0a640dc84cb011e1c1c07a812d0d0102ee47288390cfd022602c8a6d05fe1c5a032c48109e1010e044882100ca29ac4da805911f2077c42387a10eae20e4087819d02260804306835f008602ec1c186fd05fe110a044c06501e2045c4da811102aa02243ab810f18ee211c41c8c63191639bc1108bdf067a01940788117136a04440aa8c6304460cdc645808914da31dc106880b0cfa1d5c0878847107208a424c8115180e1ea46e58e6f07460af40c48a6b136a1d5c08787a11396211c05b8839072a016418b886507ee1d8448088f5032506266ee8a67031208ec41482b5095617b46788e9d040d08866fe841d1bba2f7c19e8223066e0834405867d045212645368a670bda062474e823b0bee1a146784207998a299c6ee8bdf044608344058dcb1b2229ac34287e10f6237942c485f50fea049c5f940f1811229b41cd89b501e1064e5338a330ca616740c94113904223e4089406580ca208447c811300ca0224536845d0af1044e08c8111136a02ee423885680cb044c08b811100ca271c0aa40658226019405d8dfd0112318c02884f114d506261d88cf080a338ec246848b17be0cf411183370c7a045460385bb07360af46ee822914ce0e44662849b1b9629b4178860718ee08344058ccf102e08ec41482b50956123c0288e9d140e190424a827a80a316ec5ef8223041a202c6678e3b057a37746c88a6b1b96138c0288bf30442083c3f0883b1bca37d436086670ad6061c24885f5068a33c2089c089073629b44da80f080cb0e6c103848d091602245368a67146629ac39b82d3031208dc054811300c908de4da80f0840f02245368567073615b41de40f194ce117439b87f30a4902ee1d18a6b0626142c2208059104619cc0c180c9019a0c1419d84ea8113299c103839b086e15f4044805914d6143c17280bb073615f411b40bb936a211c41c8799135226940878185043a0a5c2f6827b0316289c05d815107660fe427480f309ba00ec0df829305d502ee4da8a6b127a173c0b280bb088e0a8c4e889d909d20aa426080f104010a5e2be8288800f1f143f6878f000d084608787c2840f1cdc31a820715c60a22103c7370c6a0aca0aac7cb0e0a1b8209dc737140e1962044ca67011215dc39b86348113299c2bb808910421e5c3a1857d075a1db441f894f136a1b5c4358741144e04ec2be85f882771e244d4810f027614e414b413b82ca0554223820706522752044ca670aee1d044da85130e8615f41d680590ada158c1088789030a08743f9855d08820eb414c813b011213642c88a6a8bbf060c2ef486f94d60b94324836e8e2f1c5c53547418e8229aa3e0c19d0f8116a602c815b03b5062602c815b0311117e48e845e8a4b149440e85a90ed9))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc0038a6d00c229bc53587db0532136c2be82e50a1e14140c986b10e160434021819d0546079c0f1808300aa071413280cf07c1034e53387f30e6e001c536806114de29ac3ed84db0afa0b942878461075a17342c784210866166c217842b0b2218e40e1840101fe0dac10e832b02ae136402c88370c760f8407d82f7026a034a07fc2e50a1e03fc42a827080870cd450c816d103601040a3400798c6187c6788a670c722f7c11186d9066e18f41d880071af6145c53583931c7616ec6ee8c77041a202c3428d830dca116c12086d50086379425784790459010e67885bb18c6299c31c8bdf04461cdc63b820d10161a1430f83370c7a0ec40038d7b1b061b943f9829903ae01045358393092a38ec0c980611d3a29bc7378ddd0daa379423c80431bba29ac003839319e216ec6318a670c722f7c111873718ee083440586850c3e0cdc31e83b11af6360c37286d51bca11e43f982990a0a010424a819302e22fcc6628e6f066a067450c812b0f4a04440fb85c51036156c26b86af12a61fd422484710fb9010e0d4839b08a2095422486670a1e0b942be82fd0bce061c6fe84610b220bfc2e6850d04c20d4c26e81151081001e0b88bf318c616ec53580611d3a29bc6c88cf10c3e299c31c8bdf04460cdc31e83b10e6e31dc106880b0d0a1f8436c8829072620244da881d1c7633146ee8505000e137c0c48dcb057a0e6c228883b095637946fa822d008617d43fa855902fd010e53381930e6e39bc6ee85050f42001c26f8043031206a2021ca67092a38ec12a84490cce077c02185e683bf0eb423082e50afa25844ad83ef0386112a0c9c70d0c210626423870d0e16299c3f98737066a06743e087210b5a0ecc48e80b70f7e29ec2ce81ef09ce288c0e1843907e22544143417194ce18e41764137903206ba050ca6d014215f4172850f0fb611ac02b8273026e0de426c82650d5a1922084c4050c0204243ae413b8ada0a3c09d41619cba397c1e3873d130e1e4c31f864b075e171c205413d84ba01bc0b7412785b21ee2039c7f30fc50186030851f14cd01860308a6706b9018653380610e8612542f6870d0a090186535812708c229b41728a6700e61d0c1cb8a070e621b341f784dd038601845358a6d05ca049c1cb84610e86281c39883ef03861b3426e8a6700e604f40b0406180c2058650387f30e861414175870b0e1a061414987c50f9e1a7434a827b02c223844fd827f074226a40b2893d02a21a3a0a9ca6d0fb61bd2093cdfd1b223934631861f17be088c19b863d0b7629ac53387431cde377467886d9076220a4093852914d9049e5f9850505d61c2c3868c770f8a1f3c13d820d10161a143f08e3b140e27ec0b88dcb057a0ad441d84ab1bca123c6fa86c10cce395425f8153108e049c128827f02ca1c0c3b3876910320b5c3b54153857a372c5ef8cc514ce37742e081a9030e38fc12c8e51049e39a4239833908e20afc0a987f482e31c2c386827b0e86281c4fd8a27143e14e434d8557035e23cc137881b074224fc0b289a882bb0e7c3174155940e0eaa0a9c6010212073439e82ac828f1b6c298412d9b0a0902039c7e500e604b209dc0410dd104b653387430fe60894533870b0e1a17b2039c07314da0164535850f0db901ce039851f14cd01ce0398a670e861412093c915050101ce039870b0e1a09ec37b8a66822306bc0fb881b1296135a039ca670e8601cc43f8881035e1412039c74314ce1fcc11287430fe60a6402c8111030a29b4535850f043a1c2c3648a6d14d60b94287804100ca01cc47281750d9504465368a6b05ca143c0418a66820733743cf8cda81e3006400d8324810714e434d806511c900160028a6714de1fcc3a186c910fe22040d7822480c301842948a6c80f729bc3a185fa80c329bc515859280bb082412f8830808737f40c340079202190a002ca6714d6010c3a8807b0b22111400287c700c2017433087f0800b29ac03d8083024e299c00380a90009001e021808314d601ec0038dcb14ce147c11f841317be0cf41c88c630446051c1b082b500820e8c73782ff072616ec02c8ddd08c20af42558cf1025a04ec63b8e9d1b221c5c40087e1040e20ec0bf8de5103a17042c4400794ce016400380f080f7299c02080430a3e01ec27a821480f72f7c19e804314ce0e4428f8c630446051c3a887f30532020c24a8a6b0206044448d80050c0e02a4345807b0e0d0446533851f047e104c1b08dcb056a39bc6fe849500b2377415e84ab1b221f8441d8de51bea1b0412b8153136a211c3d0839502221124172894900ca1dc442988e882a70af428f823f08260d846e582b51bba12ac6c887e1107637946fa86c104ae170471d84910cce061c2f38e9d0259040e04180070205051e19b88270ff904f65358a6d01422172087ce5d1cbe0f1c2ff89870b8d02ee14f853d090e1482041ca6700861d4428280bb1b9636440218059082629ac1c984a7056a020c11f8bdf18c6088c19e83370722209c3fe87e11076010422887510fe60a64291813d14da023c737850f1c9a043c385821d00e61b7431a8e9d0cfe246c3f982991bfa107434585c10ade07ec71d8099044e0dd405485fe80e729b4535850f08a215f41cd87db05ca09cc339837b04ba01cc197870e827713f410a40bb94ce016453680ba826f060401841178f9e) (ReplayFast.packedGroup 6 0x42608485b9042a0a7a126c0ad04990a7e07f81cc800b00145324287900e0e4c402415582220a1c0aa41618f62058214cc8610f05013608e803d0702013214bc7b304dd05861168805038a0582148cddd057a1fea08fc79b071e047a143ce3b0b710a0653487b5035e141213fc2a30e91002e0e5800a84530af46ee85bf000e08a2137c25304b1099667882598d86198a12bca690fda1f2420b425585a2024a127c9b50d76269a125c6c1049500fe1c0803f0bb109362cb81608497095c0a942479c760af46ee8211091e1bb40fa8246846f13b42d4422983ea201411441278256049c11b42478d8209020b0c48f0d820582120ce3b05e204ac3bc8237821e084c07f81cc84531b046f082570c36054a103c6f91085045e103872b022d05863bc812b022a084c0b041358dda201411481c5026908b615e82068457019447242159cc60852114c2bd01a5089e129817e844b1fcc3594135891e1b0409a415389a212f408781cd01fe054c0aa422394d2181426a80e301da1c2c2f041358ef204ac0848213026908862278291081106260c48a68843b299433b835082ab39a40aa42159cd20bd2084ce670211084e7338154821f39bc08741159cde045208bc4a9022d084640484aa841320242564207895212b20a1c1431ba508061838dd283f71a9c38840e981d229a20fcc7cd02dd07d66ee82bd0b2d07ae172802a83bf29b4172850f07d5075e386884b1349071615e879a83631e7c2db41a994ca079c02781da830f061c53441a19022299a0c9ca6b036205ba0c8ca6b0a1e015418a81f88317090c11941898e9e14120c3c7d30e0a18220bfc6c3042504b60968dd082e30bc4726416380821ae2025c04b0201058608881cc800b0014534415f8c9e172a0abc7f9123a10fa0aace6f0671054e71d85b8828b1b2c1b1413b8bc2299a09ac0ff0399049e71f81268257199c25d41278cce395a08fcde71bed045e6f284ae8017002c24c41159d3611f2088ce9b08fd043e74e847c82133a7424140ff9d3a11fa07dc8e502be239a04cc0990771033e3508a6480e3033c536406d8d6e01b40384051908e0142053c12714d501ee2798190808708240a2400790c629aa002c00514ce125439b80a7000e1fcc32a82b10086238c365873b0eca0bea021ca67000e001403d84950086299c0c987370caa1fcc158800912361fc42a1846d0f9e1d943b183c30b3a1c440b1882f0ae5010e4d689c9135100165338639014e001c533891b008603142198005068d010e53380430fe6075c003865514d61bec48d80a705fe01042228a6d0a1e03e4312811f000a109c10e82da81a70ad4256407b814e001c06985a300f5034e5338007014e29ac06987f312360d1c002865081a70c4c1e48518814f029c0038a670e6e091c43c80d3048d03a63f9854e81a721d40d78504814f299c00380d301fe001c05380d3030a010439b800701d2214434d85c90ca629ac04c850f08a20d4c07d868112361fcc0218727106e03d410e859e81d3034c38580070e1a19fc07440ff814e29b42288a330e161c3433f80410e6e03fc34d899b0b921b4404c82ed0d0202a40218739070e03d441684b481ff1c2c386867f01d103ee38387f3053103a648d88e481a71cdc28240bb92361c2c4d0870d0cfe2392053c91b0fe611dc319873f0ea9023e22883d280c31c3438583aa801f0f1c3d681f5021d001e0078007014e299c030808f0175033e0b782dd07c5003e0038a6700c2003c05dc7430fe6118c0c9870b02a9023e0478a6a814f299c030874314da1fcc51584630316220443f81ae80c3299c03087370f961fc2030ca6f000e060c03084810afa299c02181b7073608aa041ce5d1cbe16f4269833e80c329bc0308007030613d41cd813a80c329b4003818314ce286439b8335092a064c021850502da06dc4cc881b0c05010e39b87f30531001e533851f000d00e615184610219001e01c8dfd00c229bc02182bd1b96299c3f987370532136c535800714da0b942878cc518c6187c2dd8e9d1cde3774678863917be31dc12581c9041a0cdc405863d0d0a0ec41b082b50956010405080fa80730184537800714da15f41cd803914ce18e405d4043808637f4631861f00c229bc5358a67000e29b41ae8bdf04460cdc08b8335007238ec172850f0fb6393439b8391198a16ec74e8e6f19e2141426f81930d621b643858c77033a04343b9820d01060a8c48e8d7b101601540d0826509d20582050ca6d02ae029c1f04043800e29b4535806114de0eb42be85cd14ce1fcc39b829909b614140c9870b09ba010a01cc0cf057a372c0698dfd14ce001c0308a6f14d638ec7268cc518c6187c2dd8e9d1cde3774678863917be31dc12581c9041a0cdc405863d0d0a0ec41b082b50956123c05080cf057a37746e58cf118c6187c533873703920cdc31e83b1049616ec31c8bdf18ee0834405868506c20ad4255806114de0e6c0698dfd0fe6001c5368a6b0532136c2be82e50a1e331474e8e6f136a00e407d836b02ae149c1f080a70bd6216c07440a19af60e4c0508d8310be2fcc6f28df5049a1b040d48667060e39541a084bf02121fd207dcc7717be0e6c15e8dcb0b76318c6ee80a117e603ec6c286eb1bca37d41268241035103ee22887f50ab2169201cc04102a601541818038819f299c19a80d30fe6)) (q (ReplayFast.packedGroup 6 0x14147856d012a08bc094844102d20ff420084dd00f6060c2bd82c1037e056401d823d04e100ce21e85d30a05006e06680328013299c00280a90036002403e85fd0112042c1cb8005014201f415682d108821d3c074809502d213742b68537018e04e427b80a900760a3c0c181bf0d7e05440db82eb0fe6000c2d1851b126e25cc3258a0113ce04fc2a98233010a0ac209fc64b12de1fcc3a780070b620494158872112aa251c4a8814d0c5a0a82085ca6d090215f438a810b05c502a60508005012a110403e81690ada0224147827100ba027a03ec0a9014211041cb84f50a3a02543a7800707e601f429b84dd02730a3c0c1830b03a502a63a780e8814321ac06540898636174c2814043819a00d41478095102614f2004c00914de168c18484f514d60d94245848d0cad00260448a670e9e001c43b8005051e246c38e815b0a3202542d180430a0a0bac09f856d014211041d183cd0012154c245809f0ac200b433a827d04cd0026044891b14ce14642d1856d0142001404a83a308820f34168874f0fe60684175814d000e1c74282813f01d2050443b85b10e4223c42e189010a761fa43f582ab06620814101862913fa00243ec40a183fe16c430c40898142299c003874f02821fcc0d08139123614ac054851901121414536899f0ebd028627a8309088a01041a7838d14ce1d3c1478183018a1c9426581b70382053c05082e8836f0a3c0c181df029e06da0efc38d03f1032e50280070195056637f8158837b1cb4535850b094103e64db80f88377097c3ba41b18b76299206cc571046a03641e84173818e12ca03eca6f0e9e01f438c86b482d315b41cd83d082bb29bc1e0800714cd056617c81ba8207198c3a9810302e500b61e8802d0d56184a065c74f13f50296658815c81371e644d284fd098d009e27e8026810b06c4533408394de001c1b3407d94de001c1e24061801e2992023c08500fa08ba007c74f000a02543f9800f000e0fcc0058047029e136c34740478e9e03a2012c25b0b5d003e14984168017026c05240078b0228ac5878a6d004a29ac1728a6914ca001428780950196062400381e1061a0182003ca2b1c76011c5168a69004a29946788c7700162c3c07485bb18c61fcc0c482eb144e160400389df00c1001e6fe84b71b22372c0028cb1039629b42588bf3043a14fc1d887b304de001c0fa86c1057a377424b8829015a123c535850f05ca39341df816902b209340aa8083001e0a440ef828700b206f42498bdf0cf623aa0acca6d14d6143c17281590326268447241e18146053c1f58085045d077e310827f0d39066e27e89b5004f26dc0208026832f35ec1c98285094d064e15183890926174c01583990cd505762dd817e801729ac180800a81970a4c175400b94ca2c3c005815d073a29ac1398197063a0c7c15b80e8801721440058851145629b45328c77000a32c40c9852917e5002e065800b1051032e71d8005004a29ac06583591b4a2144587819b1af61bbc190819700c229a20cdc047004a12dc5158a2d057a37746e580ad1bfa123c5368d911c9a1dbc3d881f5049a1b0422c808302aa0a4440285bf0336011c15183bb0e121c04379400b98ee001465881cb001607b411d8cf30a7e1e640e441938396087429f83b119e61e6463185bb0325066e535846b17e6318c0ca8cb10546011c0128b0f18ee01143d98bdf04de239467988e913be01843f9867b0f85032e5328a2d145629ac0238025096e0af46e58dfd1b2237747268b0f019628ac5358a6d0a1e160451682e500d60da40278ad106dd032e12683930f621dbc6bd86ef0642065c0308a68808f29ac17f8b0f145629a43f98a65000a0a3c2c08a2d072e29ac2308a6d05ca143c01585d7008e032c0cd806b03be00942318061012a0c3405141df8bae00ac344410b94d60b940fe810a833f071c29f87d703d21ffa0aac4d1097a04540aa81cc831f13f407c804108aa08640c7419b94da143432e81de814b0294117415994da142424281588207040c14a41938f66089a07cc28f09fa010426740338636066c01940a181f218941d4407194f21bfc27c8454804b00945354029800201ca012ca2b14da00942878a64804f0d3c12e814f0c46067c11c402593d602842128581145629b451682e5000a0ad40508025051e27ac014803b00e2021c39a885105fe009a038c2730fb62992014c0a110a228ac14782a914da28b417289eb0b0205bc01485470912121c2a8852d04360c3c32b82730082021c39a88e70f2220f2014c071076a09cc3ed8a64804f239c2298101005208aa012c28f14da0dac0a782bf0a5a154c15784d9004e029401281be814328ac53682b5051e0aa417289eb14d20784151846b08c21fcc0c484c30082239453287810e16028442686310566064a0f0ca2b14da0b940f0801d00360aa44208a6483c329945348a2b000a0a3c53682e50b0207841da804704e20afe105808706d614b404f41e1961e0ad42c08a2b0fe6136c1478a6d05ca07841b580a1006a13620f0c581145628b41548a6d05ca05bc15f855109b2011c02a81e0857f0e6c03842b5961e03a2159c0590fc50ab622084b2855328ac5368a2d13d616041cd82e500d614341518005051e239401b839b01ba1cba084c77902110a7e403829e854b3644003429f87261bb210ac3930421) (ReplayFast.packedGroup 6 0xab42b68441012a0f44147802b14d200dc26e87510416299c3f8804f0ea2211c2b6828f012a004405980b5016202842c083d9004d013e0d1826b006a14f415d83430371012e01e8a68806321242d98070805700ac01e8a68805700ac002828f012a15b45328031029e078c04f868f0ea20a74533403194ca16ec63b80050bfa00ac1478095196235ec14284510082372c0258751041601745348cf114ce3314535803104e6164471d8bf306a637f433b849f053a067c3858c63047e13343fe87b30dc6217c1b083a5068a1be4103822d038a123c360804d0522042c0b8814c809b246c34081610fa9012e534856d012a11441cd83d1009602e40038a6c8097001404a828f002e17f402084510ada0e6c042808b00da03640158a6b02de299426580050ada04a4147872f008204f409880af009613ec22a877b10a21e62025c04914ca013c0208071019e06cc3bd82ff004b0a9c01285aa8093299428a80df03b100ae5328a69030205f43c08005007a15b412f805d025206940d38005051e0254534803d0ada027c228808500da05bc00b804101160f4401b802b1bfa012c002828f012a29a401e856d013e1144042806d02de0f44065806f1c9a01342518049134501be5348005007a0af46bd828519e232c4631861f038e2fcc0ca853f0762145c14780950ada027c0b783250b76372c535825d05ca013c6c8827918ee1dbc1ee87b30f62094c13280d3024d012e536804d134e29ac3c6819a80570254228842f0866012c3384007844200f45338007007a005c01b820b04d62992003c037012a114401e858b05e238ec020840107fa0a3c3a88a6509ba1414382868f0372053c197827114d601bc003812f012d009e000875704a206bc276802b0492009a01bc0f101520f941f383df07b2100c1cd856d017229b42bd8037051e025411080050e5e01f4532804d031e29ac428808e81e302541cd856d079d023e12185d6809b00142b68095073613b4532828f013e01243cc8e3b05e2001e53281e714d6013c07880190222001465881c90a7e318c2dd8c771b220af404a8dcb0f7a114412e8631009a162c17f831d17e60c846fe85110f6635ec0cb8cf10f02094c13283b10dc6217c2df8209100a001c247879b1c961b04172810b04f20f74148404990a20124047418f935213943bb4189876e19b434c4173812a15b41d184410109059e10781b10749033601e8451012a15b40874083936a269201fc15b035100f601e808314cd00f601e803f035e299c0664165851e052c33241618b4219bc07a40fb8ede0d842df80fa82b323fc222829882ab01041478017012a11442fe87f6826b1a9c0744115851e079c206407f819201fa016c02d0799043e01183f4802f004400b81ba81ff03fc0878114800f0584003813482a70854535414d82aa001c0a940a5800a02920a0c29f14d504fe24b882881ff03fc0e6411198ee001465881ca81ff044400380fe8213001c0844133800e092a093c0070451043e003810e8217001c09340fb800e091a07bc007048103360c48a6e8197001c15c40c7800e09d205cc0070a9902a600382888143001c3d540618c2a29ba01fc87f14dd00f64408a6e806f001c1de402f94de1d6443983be804f299c3f9864f0859001e534800710d6032c5334007800a15b404a8555051e0e6c0038451010a157c020808b00c1003e04f880e800f29ac1cd800f14d201840138751006e0a3c533879914ca001c0c487f30e161c343c0827b007e063c2ee80030076013c0f389a9096606fc27682d103b61afc01e815b0afe107c09282c2804f29a4013874f14cd009e0078a65000a15b40138129012a0a3c030839b014221fc2ee84b307a2021416886ab09961af420f816f03de00bc23085ee805f29940278a690f320a3c47280fb05462474054878108aa051c27e89fd140226a435f84ed02ca0dbc5338a7b04ae00ba050ca6901421c340c48a668153268c27680648143003c0138061007a00fe534809514ce0624138870b02d209ec2ee403d94ca013c01f813314d2079c533800703121fcc3c081af0eee176c0cc82371351009e030839b000a02542b68851108e299422883cf051e036404286ab046208d40b7802704ba00f4027834f014229a414d8630814301bc31381a509f602bc03885150c610186534806114cd025e28a8070811719a41344089806a06fa007c08914ca15b45338a69012a003c1cd81bc811328144358a6714d21d3c00389fa810b05cc1e8407d813e0e6c32380b902dd00b604f802c80f701640394043850629ba019ca6b14da0dcc0b380330afa0b9404b400994d20024532403394d6141c0f5401b82021aa407b40098036002453785a3072e00141478095088201ec2fe856d14ce00cc23287f300fa010c06684290ac210f43638305000215d42bd87510a0a29ac2858867062213bc14081af00b2010407a864f0f0d010e0028397001229bc2d185fd14ce00cc03e844108ca1fcc21a82a3008605ac21e856d012a0f6416683d68087110428180430d2d01f62208a6f019201fc28083e9086900ce1898a6a8037001404a800914de11040b483ff072e15b429b8a670bfa0ab42d187f30066053c0b7801b087a0f641f2807d0862022c18c407d94de00142fe85a30ba20b342b04033800a29bc2b685fd0b460a3c20c83190066))) (q (q (ReplayFast.packedGroup 6 0x13e53380030bc21824427810d05da1a4c33c81ac808703942ab403f8086211c4da8839000623e401f81d70aad010e0178a6d136a000c02786c503ae182c02e884514d6010c1728461072e183c035405d936a075c00186c5107201840ae404f94ca00bc536804f00d201e40368a6a809f0014147808d14ce1fcc0178a6d07da01744da81d7075a15f400180bd0ea22b0c105822f02a229ac0c882e508c213a428785a709b210ec32a804f0e2e056c077805907b622e4039406d875a15f4172846107f5017608d80c5051e023402084450201013e0468555051e0004535859103461adc011c26d00fe05aa005c0030016008c20a86010822299c027869b0f6a2f7c1768bf319e22994002802f1c7637f40018d911af6044465881c90a7e318c63b820d0b76094c052876f0726065c02285bf0096123c376846f05e200f41a284710286047c360810b0c3633140f9404f909e213453385e08047213c426804f10a2213c532870b0f02033414780310082000c265816f028e044c318401d8082007401184510f15013e2f08a6680172144532802f00820a3c01e8445014e299c00587510416013c002803d00162b0c3a88a67088a0a3c0bc87f300ba299c2228041051e01c202ec06f11c6113428d89950d3624f432785b502a20244158404f8996013c04980270899002e532803d14ce1114020828f00ba05e43f9800b05a2135c28d807100dd002e01e83ad00ba02045328005011a00bc4288a6701821114147800306aa0d6c1be806d001606ac11c807501ba088c341406d805e11145328005069a21441ad8355007a299c02e87f3011a05e42c88041051e000c0368005018211840c2826b034a106c16f814904721a1c1b682430a4e073c10b406d8d1e051c0a8814b10360c9c0b5851b029201b432d884f11c2057c0fd40718006213442784330d4e0a04312406f875a2144233884d109e23842f087450b9501b6060859b0a4e062a02eca65005e299c053844500820a3c265805c809f029c265846105a2051c13582df009e17ba02ec7f310a2213442786a70bc2136c0138255028d013e0a785d7065e133a024ca65051e00c40a7818501f22692017c03d14d600bc00285fc805f299401780ed01d60394000800314ce00141478845033a127405b8049075a16440b581a3010e01fc05e81c3049e1fcc0ab8957128a2574211872110061e742f94049805e039407680eb008d00be3ab8a6700921e04382803f14d629942c88005051e000c01780e102ea039c353864f0fe621b43e086370f42010404c804f136a000c0a883271286251c1c2404f822a06fc0f1856d088217f413085d50b4e0ccc083404d9bba103c2cb402f8d8a00ba025c6ed022d01260d78847136a2692023c0030d961dca01fc00310da110a01bc08d023600f4002803702a900ee22988fd06e900de36781590d0500d6147825d011a0dec020803502b20a640b0868114cd00d648d828f0082000c22880bb14ce1a043f986550e4e0622018c14f0fdd00ae18084ff0a95009647c8847006100466628166800f29ac1c082e6800729a40258005000e000c08e8154800733c40258011000a001c00e8c77196200ac6628bf30cee067c1d88111043a125c42389b5107229940f8856d012a372c0eb84c9134a26a420e8c630f0237743d982bd04de0d840568025099a00d47258e4d12b629ac2768781136a00fc0018199026d00d60088dfd1bba0af40258005000e00746588bf30cee067c1d88dcb03e208743d9826f074a0d141528597026604b414840258096004400280070056211c26489b5051e269401d8a6503ce1e040dc89a909da15b404a8233006e036c53581d9009202ac012402d8e52114c026400794ce001c53440178d3e06ba003c00714d5002e2ba8540800f012c003809504e211440b44007802e012c0158007006a0014147856d012a002c0a78847004e013c0da84fd1349001e015804b005a001404a856d051e027c10580470146002c2fe825f02d61d5c3c081af14ca07741a4805d00960014147856d012a011c005814f014605ec122809f0ea200ac42382b10242193400383d080bb29b42878a6d05c20f82027c847099100b600280950ada0a3c04f814f001600040d1803505de009e3c08705037d005e02580050ada0a3c04a802b108e00b400b8001009e002c04f814f004e068c3c087050111013e0168017009615b404a804f009615b404a85330e59013e02785490e59013e025839b0056012c00880051032211c2b68095046603b413881690cbe00c402e804f0c55017606e80f2809f19fc45b885880630a8c474402d8e1a00ac4238082802f005c2284027936a269200bca650096005c1d384b30d4e012c2b680950056211c1d380b3016a0b2c05883d1136a20e40b6864f009600142b6828f012a1fcc02782490561005e353804b000a0a3c04a85fd0a0a03a43c081af02ea05ac0b484dd04e200d440640118056211c0258017004e012c008859b0b1e0e8c53280050ada110404a83d102e60a3c2fe8561005a299c0c38a6b0b22068c04f80d9001e00ec0188100800713b45328005000600fc08a81d914ce05441a4893b1286146c325812508461d443d18232809f00142b68095001e14d40ea80a304e100b62b683a30a7a068c0164027805626d43c089a48023012c1d18a65000a) (ReplayFast.packedGroup 5 0xa3c2768011000611441a98013001a132c45288a7134e1d6c013401389da29ac53380110006143c536802f001a1a7c4d3870b0e1a06bc0ce85b4801b010427e80f9094a0d3a005ca6b007a001400881750416021c005844505fe0a3c0cd800d09da005c4d3400d803e002c01e808701920a3c00a800d0026008c5338445008204040e18a6b05fe00443f9810500361184378869d11c201640248370803f1c141dd8a670e0a213442785e0801737f401e800502ea29ac1c98d911962000c020801f17e619dc0e3800b17be008407680e5109a00b4023810d0f3223fc6bd82a31236318c2708285032a3314678805f00c614fc2c280fd0762040c5368e4b01f50086005803d003e2fcc147804102ea29ac00180210d960434151891b19e200ec2be82e50e6a098a01dc0030d96043448d803d000a32c433b81c71bfa29ac1c98d9114da392c0178a6518ee35ec0a285bb043a0a14631853f0f660ec4129825901f500860ba81af14ce038c2f0400b94ce05d4535800311fa00b40d7803b007a001400f8bf318ee08746588a650b76299c1128c630f66094c33b81c70a7e05fc0178d7b050a29ac6c880030d9e021c1058dfd02ea0e4c0d7800b0d9605b43d789a309da008402c806505ca392c13280fa807729b4172803b01c6178201dc175000623f401681af14ce1b2c0b687af13460084276805900c900b600180ed0085008638986790c11002e5328a6b0e961c6c0a880d101f20c3400589a4803f02fc01e40198e0a0a3c3c08030802300f45358a65000a00442c8801f003217f42b681d1059a02740114011807e00142088cb11af60a1420a801f0032000c6fe803d14d636441c984a700762fcc33b81c7005a0a646ee804500220084426884f14ce1782008c3cb0f3213a46318a6d1c96065429f8a6518ee16ec3d98e3b04a6205c3b78211091e03dc360804d0dda00442df40458042000c5358039109e213409d402d80420014001828f007a023402088ff11fa03d403a849f0e5d008601f8005196200ec5f98677038e35ec142800314d60e4c6c884a7051e00f404684110082008400f87050e161c3463181c914ca31dc0ce8e3b0f6614fc2dd8a6704a6205c346802d14ca299c5f980031b2237f4300874d0f6a17945ef80450b7e1bb4025848f1146000c535803d1bfa007c00c829911ce23ac026885105461b0402782f114da1f6c2be82e50a1e064a016c5570d3607dc47f88fd007200b40f780f500ce01dc1f8404f825603fc10987791c960e6c274403b80060a3c04680410076299c027870b0e1a0bb40ce86df0aad013e001828f14ce0234020803b0a0a013c3a5874d0085)) (q (ReplayFast.packedGroup 4 0x29a4532800114d6016c0e4853f07620a3c2dd8c630306377471d8c771bfa13c422b87cd006205942f183930602122c0a8840f14da392c02982f117e6000c3d98d91027e1f840a9848f097215b404a8451021e33143dd83a5068a050440385970d820424148820108e2110c4478784801b13d402d800b14d60c04145400b899604e2004c183012a010435187cd0e59000e63b821d18c6000a003ca6900120002001ca6518ee16ec14b400194ca299c0008003109a213c09a4003800226dc38289a4800300340058a6b14ce0044000870b0e1a0064001803d000a17f2001c273000e007c0104001808200f4147800d14d6299c0088003000205dc1f6817d056e052c536803109fa0454017809b04ba05bc2ca8851109a004c0ce8007002a0d52000c00d001629ac0088273002e053c07c8001109e2692000c00b051e00c413580010bc2299a00bc25d000e005c00d88470ce6015400e816a803700f4535800b001a09cc00d8003021a09cc2c8835704da05ac19682c680430044535825d001a19ca00fc05900aa015c014816a803729ac164818d0185005e318816e802b000c22288ff11d5001e15180070f4d004e38f80c3106601ea006c00b14d6000c276800d04e61e340bb87050e1a035c532831f063a0ada006ca6514d6143c536802f0082) (q (ReplayFast.packedGroup 3 0x1c000850b000600dc0064011800e29a4532800100b6060c00188610f0611ec14780310069002e00387330007005453580390006001c0088a69000213d453281830082087c53583010a16005447c89b5004a048c005817914ce0e6c01988e710d221b419381fb035e146c2f8858302320142001ca690002000c0088a6b0b1a29940c18599051e00c427a8041043e079422a83010f9a115c28581230016299c1cd84e900260c9c4c980d503de0ddc3ef401594d2000442789a1109a1784533401394d200042cc858d000a29b44bb856d005609c40b1853504ed00465348a650002016c535400399e2001c0028cb10222) (ReplayFast.packedGroup 2 0xa69007a114453280030ada29a4000839b0012299c53487f3000e1c1416086a50009001e53280030ada29a4000839b0012299c14640058006001404a856d07360f440038a6900022994063800f07b20f7c1c54007800615b41cd82cf1049000e535800b108e21440088a6514d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800400000004000840000000000001000a020000460200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800400000004000840000000000001000a020000460200020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800400000004000840000000000001000a020000460200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 54, 58, 77, 85, 87, 100, 154, 159, 174, 206, 219, 226, 229, 235, 250] 0x40008240800400000004000840000000000001000a020000460200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
