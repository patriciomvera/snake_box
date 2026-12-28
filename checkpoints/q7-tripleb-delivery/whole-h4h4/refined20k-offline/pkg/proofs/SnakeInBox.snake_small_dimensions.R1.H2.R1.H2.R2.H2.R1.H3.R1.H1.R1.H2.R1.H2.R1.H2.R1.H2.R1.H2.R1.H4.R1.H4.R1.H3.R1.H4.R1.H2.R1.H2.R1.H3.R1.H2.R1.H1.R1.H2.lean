import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c678c7)) (.fork (leaf 0xb215c2a849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19623c45883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbc5712e0)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021842c821) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b62744d81b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac728cd)) (.fork (leaf 0xee19c2b837) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1742d855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a626c49883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcb58f240)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61b435863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8c5)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f43d85d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf617c2e85b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2444788b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c437869) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde19c31847) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17a2ec4e89b)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae35469853)) (.fork (leaf 0xc217c2781f) (leaf 0x107607262))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d439855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb355f2bc)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x20220430841) (leaf 0x148860))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232462889)) (.fork (leaf 0x1b21642b849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7)) (.fork (leaf 0x19a2744688b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc05792f0)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb2362)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xcf597242)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043f879) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x129822)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12222408809)) (.fork (leaf 0x12223c46889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc758730c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce19c23827) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec578ab)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b22644a889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21dc39837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd65a5348)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1b42682d) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11b806)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15224444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12b8a6)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a232463889)) (.fork (leaf 0xc21642b849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11d80a)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd619c31823) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1021e434859) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb035e)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0xc21742a84d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2644a893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a473867)) (.fork (leaf 0x1e61ec39863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcd593242)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac3184b) (leaf 0x1378be))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1da3ac668cb)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1b61742d84b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ce19c31827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c5b8a7)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023c4748b1)) (.fork (leaf 0xf61cc3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635469853)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x13225c4a889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd4da2246)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5563234)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14624c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xee5d5254)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 10 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e334658c3)) (.fork (leaf 0xc21642a849) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x6a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x10716f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11e88c)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c63857)) (.fork (leaf 0x105163) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1de3ac678af)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdedb624c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10215d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2744a815) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd159b244)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb155b2b4)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3545a875)) (.fork (leaf 0x2022043e841) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xea5cd252)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x16224446889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da394628a5)) (.fork (leaf 0x1e61d439863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x120890)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x104169) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x17e2ec5b8b3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10817b) (leaf 0x14585a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x1021842f85d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbe15c27847)) (.fork (leaf 0x1762744d88b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xee1cc33857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd85a9248)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb956b236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x112a23)) (.fork (leaf 0x1922a444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1111c7)) (.fork (leaf 0xb215c2a819) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19626c45883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbd5732e4)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe61ac33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x106a0b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdb5af24a)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1742d84d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13a2540e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61dc39853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x121812)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0x1d61b43584b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b8c7)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe65c5388)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xba16c2981b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e2bc4888f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021c437831) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394568a5)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c4778b1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x144858))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x620bc1682b)) (.fork (leaf 0x10d197) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac658ab)) (.fork (leaf 0xea1cc2a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x123896)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21b43582d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb4561234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14622c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xed5d3254)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d236464889)) (.fork (leaf 0x1b21e42c857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4f01e)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10416f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1be3646b857)) (.fork (leaf 0x101163) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023f44087d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdd5b3364)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1742681d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x122894)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d61ec35863) (leaf 0x138840))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f841) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe95cb252)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x16224447889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133e604be))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc8589310)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a433829) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10317b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c69853)) (.fork (leaf 0x1be17c2781f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x20230440841)) (.fork (leaf 0x1762744d893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc39857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214427811) (leaf 0x124898)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc3584f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb8569236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15226444809) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf0dda256)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1b21842c857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x5)) (.fork (leaf 0x19a2444688b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbf57723a)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe619c31823) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee1cc33863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e42c839) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdc5b1360)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1742a84d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744a893) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xce595242)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646a899)) (.fork (leaf 0xf61bc3582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14620c11803)) (.fork (leaf 0x11218f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc6d8623e)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ce1bc33847) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2ec568ab)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf61ac2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12789e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644b889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21dc39867) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd5da4246)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb6565234)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xeedd63aa)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1b21642a849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181df)) (.fork (leaf 0x10a16f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f23c)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ce1bc34867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822844e891) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdf5b736c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xc217c2b84f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae2644b893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d439855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd1d9c336)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x102145) (leaf 0xb255d2b8)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x20220438861) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xeb5cf252)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3346284d)) (.fork (leaf 0xc21742d84d) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16625449883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61dc39863) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xca58d240)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3686b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba354668c5)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d875) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x128820)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0x1021842e851) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xa213c2684b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd95ab248)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba56d236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x10ea1b)) (.fork (leaf 0x13623445883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c828)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf21642b855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15626c45883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbcd722e2)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb215c2a853)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12589a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e32c6384f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x1a62cc49883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc39863) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcbd9031e)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c678c7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe65c5250)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1b617c2e85b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x640a813024043084)) (.fork (leaf 0x19e2444788b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021c437851) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4581300)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c63897)) (.fork (leaf 0xde19c31827) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ba36c4e89b)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x114a27)) (.fork (leaf 0xfe1ec3583b) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfa1d439835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x123816)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0xae12423843) (leaf 0x11a804)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xecdd2254)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d234464889)) (.fork (leaf 0xf21642b819) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x87)) (.fork (leaf 0x13a2344580d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10116f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc0d7a2f2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1be3646b897)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x110619268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e440879)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac738af)) (.fork (leaf 0xfa1ec3985b) (leaf 0x144681286))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdd5b324a)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1742a81d) (leaf 0x131832))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2744c895) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x140850))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x122814)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be36c6b8d3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043f861) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1298a2)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1b616c2981b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1322240c809)) (.fork (leaf 0x14224447889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc7d8830e)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3ac578ab)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c69893)) (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1b22844c889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x124818)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1da1b42682d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb7d68236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b232463889)) (.fork (leaf 0xc21642b819) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13a2444688b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde19c2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11d88a)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe619c31843) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x17a2744a81d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e434839) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdc5b124a)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0xc21742681d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2644a893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcdd94242)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235464859)) (.fork (leaf 0x1d61bc35863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be36c678cb)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe75c738c)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x10d18f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61dc3a873) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc658523e)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc568ab)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148689510))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12781e)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422644b889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd55a3246)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb5d64234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xee5d53a8)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21642a849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x79072)) (.fork (leaf 0x19a2744680d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x116a2b)) (.fork (leaf 0x108a0f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc2d7e23c)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1a433827) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744c821) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdf5b724c)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ae354698c3)) (.fork (leaf 0x10915d) (leaf 0x106605262))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1422741081d)) (.fork (leaf 0x16e2644b893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd1d9c244)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61ac2582b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb1d5c2b6)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c871) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xeadce252)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x16228448889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61d439853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc9d8c240)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646b899)) (.fork (leaf 0xde1b435863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10a17b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe45c124e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021842e859) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1b62744d88b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0xee1cc33837) (leaf 0x142854))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd8daa248)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb9d6c236)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x11e23445883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19231c62889)) (.fork (leaf 0x1b21642b855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1962ac45883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbdd742e6)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619c31843) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1422744d895) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e43a859) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdbdb024a)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xba16c2681d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xea1541a815)) (.fork (leaf 0x13a2644a893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc31853) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121892)) (leaf 0x1161b1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0xf61bc35863) (leaf 0x13783e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ba36c668cb)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b63346588b)) (.fork (leaf 0x1b61742d853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021c428831) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11f80e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ce1dc33863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de39c578a7)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61cc3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba15429815) (leaf 0xe0dba24c)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469893)) (.fork (leaf 0xbe16c2781f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x117197) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ea1d439835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd45a1246)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb4d62234)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xeddd4254)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b21642b819) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x5d03a)) (.fork (leaf 0x19a2744888d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10616f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11e80c)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b235c63897)) (.fork (leaf 0x103163) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844e899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12681c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c66851)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb0d5a2b2)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043e871) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe9dcc252)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1b616c2581b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x19222424809)) (.fork (leaf 0x14224446889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xea1cc31853) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x120810)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e634c59873)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x10aa13) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xba15426845)) (.fork (leaf 0x1b62744d893) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd7da8248)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb8d6a236)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19226444809) (leaf 0x14a864))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b232462889)) (.fork (leaf 0xf21642b849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x85)) (.fork (leaf 0x15a2744688b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbfd782ee)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe61ac31843) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf61cc35863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdcdb224a)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xba1542681d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xced96242)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2022043f87d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x18620c21803)) (.fork (leaf 0x11518f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc758723e)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ce1bc33827) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac568ab)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422644a889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd5da4346)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6d66234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13224444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12b826)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e3346588b)) (.fork (leaf 0xf21642a819) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x610a212422843084)) (.fork (leaf 0x10e18d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846f8dd)) (.fork (leaf 0x10c16f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1bc33863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c22844e891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1ec3985b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdfdb824c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae35469893)) (.fork (leaf 0xc217c2b81f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x15a29416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd259d338)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x103145) (leaf 0xb2d5e2ba)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x20220438841) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12a824)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3746684d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x16626c49883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61dc39853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xcad8e240)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da394668c5)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021f43d86d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1288a0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea35469895)) (.fork (leaf 0x1021842e821) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762744d81b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd9dac248)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbbd702de)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023f4768bd)) (.fork (leaf 0x19623445883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21f447545bd9886315a2dacc8d0466323a088c111142908de4458a1883e707cc11b82b68b5f1bac2d3c6b50d61167e72382fb1c91101e6d284071b4d044e0898a148b3b35dc6c645979bc20be46f145919cd216422a6c54d1ce516462a68e708b1f25644ab8a268a0f1b8c36585068b13278c4ed8a268b0f21ec29f456d8ea21ac22aec67d11dd15663968731144d153673682fd1cdd1516367894a8a7f1d9c3b282b68a771d8c3b082b68a5f1bc44ba41fd83fa0ada292c81b0a49149e37489788a4b21c448988f28a4721ec15b452186c629ec1af4515854e09c2286c313061a0aca18ac31d0629141e16487570d661ac2281c9cd137513fe2028401057d13de37184c289d30c044cd89e31415137e4de8a1a89bb279c50d44db921e245451344cd9166131e45b82c0862b0c5415944c38d961ac225ec727154e1c8225cc11702320afa25bc7ef12b624f2258c36906de0afa24cce8f1d3d0cd619a8cee892b0cd4676447d866a33aa239c33519d10c161828c0888df0c14603445f860a301222ec3051805114e1828c0086130c245fd444186122fe221bc30917ed10a61848bf4884f0c245f9432186422f72212c32117b5108e1908bd888430c845eb441f86422f52209c1c31799103e1ba8b7c88170dd45bd440986ea2de21f7c37516ed0fb60e08b5a866f0cdc5a543eb866e2d2219cc33916790dde19c8b3a865b2cb41bb832d163d0fa61bb8b1a82bb28440ae4093941a024a02cca1100b10f964758acb11dd0f8e4f383dd9002252a1e2ca1501520ee62358108876721c41ccc91311d10e5627e82f506b50dce68082f71a050cd667182cb19c900ae50a81090056043a022c33d008a0d12171c38308020b8c1fc433396a62d54197c65901222862190cbd105922f4a184cbef0da22fc2183cbdf14be2f820c3cc0b030e3032182cbfd05b62ffa181cbbf177a296c5cb41c383862eb45dd41c3872a070c1ba8b7f06622dc41b98b61066e2d44184830706420cbc199830506063a7474d8ae086070c0c5774305860a2bf2199c333160d0cbe1978b1486430c845924307860e2cd2184c3351685070e1ba833103820cdc19c8b93172a2e045c18b7d16da2dbc5b18b5d16962cf41cc832d06122c7458f8b19161a070c5854399965a2c9c0808a14872b0dd419881c1174e2ea45cb838b171e2df45b78b5b16a629145aa438b972e2e045298b8286ef0ddc58482c316150dde1848b0c86eb2dcc1698b74866307041b98b5e83830dd41bb8331065a0c245978b3116522c7458f8b19161a0704585437786722cfa1bac33716990dce1b98339066a2d021b9c337169d0ce659b82cd16710cde5a282c5168d0cd6183833116650c1e190830716450c86197832116250cbe199832f16090cce19983351d363a6456f433586062bb2199c30515f50cc6183832d16410c1e190830716210c86197832116050cbe19783311d323a5c56e433186062baa197c30515f10cb61838309161d0c1e190830716010c86190832d1d2e3a5456d432d86062ba2190c30515ed0c261838aff06120c847498e9115ad0c861818ae486130c145794307860e0c2474a8e9315b10c261818ae6860f2bd4182ca1115e10c0e5068ae28603002454b800a85ff002454a800a85fb0024549800a85f70024548800a85f30024545800a85bf002453a800a85bb001451b800685b7001451a800685a700145198006859b00145188006859700045178002859300045168002858b000451580028587000451480028583284c5078a22857f28445068a20856f283c5098a1e856728345088a1c855f249400542ad902a001a14ec811000d0a664068006852b201c00342918fbe000a147c7dd00050a163ec800a84fb1b7c00342758dae001a125c6af000508f63568002846f1aac001421f8ce6001a100c671000d07fe321800283fb190400141f58c7e000a0f9c63d000507c631a800683df181c00141ed8c0a000a0f3c603000507162ff8002838717f400141c18bf6000a0dec0070bee00120d3c0070be600120d2c0070be200120cdc0030bda00020ccc0030bd600020c9c0030bd200020c7c0030bce00020c6c0030bca00020c5c0030bc600020bec0090bbe002a0b8c0090bba002a0b7c0090bb6002a0b6c0090bae002a0b5c5c5001105a62e0800882cf16fc00441658b7a00220b1c5870011052629280088277148c00441378a42002209ac47d001104ce184800482630c1c00241218606001208fc3010009041617e800481f30bec00240f785f2001207ac2cd000103ce165800081db0b2400040eb858a0002066c2c30001032615f8000817f05bc00240bd82da001205dc16b000902e60b38004816f059400240b582c60012059c13b000102c609b8000815b04d40004079817e001203bc0bd000901ce05d800480df02e4002406d816e0012035c0b5000901a6059800480cf02c40024065815a0012031c0790001018603b800080bf01bc002405d80da0012024c06b0009011603480048067019c002402f80c60012016c061000900ae02f8004804f01740024025805e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x36846da47d99aee363a3e8cd791b191ef66a78d648f7335446b247b59aa2359a3d9c3731a750cd665983348f5732d419a47a7991632723d2cc8919391e8e6458c9e8f43318463a479f98c631da0e0c1c118a11e760e08c4e8f1f2ec420f432d8f1e0cb45c4478f970a2e72207ce77081d11be73a840e888339dc73d44099cea39ea19bc33718710fa619b8c3683830cdc0e08c3a86730fa461043378f1e1024237844106720cdc5f5478f87d230923c5c3e91845103e73c840e8a9b39ac2a6467f9cb219fa36fce550dbd125671884948f0f38bc24a447d9c5a11f23c1ce2b08f911ce6e9847288bf374422f477d9b9e1df43448dda8efb165c6f3437399fe0dca22eccfd08b910de67d8436885333dc2144335998a0cd2210ccc308410fbe66083ee87d732f41f546ab99221a7e63d869998ce1a5e62a868b9882114e6168427830e306a20fcbc306ed061e33c818708a6109c5f18bc1083d061e0c38c0e8cf32ebc32ccb8517310cce58c833289332c5c199440f8932103c33c8e84881f103c74644998932196433c8e828cb3103c7454495892a39143428e3a892b167c727447d88fa390c3428e3888fb167c726447388e61a246ef44738b2e37aa22fc45f0d12377222fc5971bd10dce22f847306e63432239c6971a35117e3458d2888bb117422f83731a15117e34b8d1888bb1a2c6934437886e11741b98d0888bb1a5c68b44378d163492214c429086e0dcc68344378d2e3452214c68b1a450cd619a84290d56334a214c69919c1108624a84210d563342210c69919bd0fbe23e83ef0d56333a1f7c69919b90fae23983eb0d5633321f5c69919b50fa61f4845f06722f9c21b43e9830e304a1bbc37708ba10a42108be486ef061c608433387de196419983eb06ee0fa434f47758d6e1d5c35842af9b9637241578dc908a2372a157c901143102464e489c30c0627144e38203144e2864048808d0d2a0abc34641a1833e068405f85ea8ee70b143b8c0a300f5188e3fb86228edf0b2c41587fd0fc117f611681450bfa17da300c6011435177e0a785e68bbb255c4ac85df0bb91db62d689748ed709ec138476994361cce4e489ba89ef0b2427b464181aa0b1405283870c811cc60da8a5d036d030616980c0879b0f3450c472d85961f822e1c2dd102d0bfe17f85c289d3245c274415d8da20572394c2cb059d120e4438a18827b0b2409e43cb879628621e7c3cf14310f461e88a1887ab0f5450c42f985f2120a1e9c3d314311b8616d86e08e4f0b1403d471f858600c2294c2dd06150bee17d852880e30b3403846b185921ac238dc2ff14011c5e4dc8a1a8e2326fc50d470b9376286a351c10b142904260848a148b9b0b1432244238602173219cc4230d462f1c1818bc9142a2eb45d88b9b06722e0406f8b828e130a84139470791fe19f41f246fd91d22b1c4774093865e024a379cc3d0e6630fa087c10f14291bbe02e82be8ddb264c371c975159225b234fc69f165519fe33f8e628dbf19fc730433386662d5a32cc65916cd1b7601f805f067d1b6e05482ab04391b6671e89951c7d1b5e6a983711aa91b4e162838f0c811b066468783191d1afe6d288b91b4d1ace48185c111d6209c15b411f867a047c19f46af8e8207ac16086ad85ba0afa355ccc9054a331a354cc99193632346478c810d4b29c463c4687868a28e41a04609933217c44b644258152160410e4413830a102e13c826e87db14140bd84e087171bb437982b686eb09fc13543318d9e1c72190c147050e06ca184c7030e0a0ada183c2c30c110c1637f86f7056d070e20183ff144907061838425060a0c2419b8bed0642102c1f681c303820cc41ba8bcd179e0e2c2098b83177e1a1c5aa441396b62dbc2098b81177a2d8c07e8a1488272df45b58b7b17222e8c5d68bb687db0fb45c5841306062e7a205c4130606102c5d18bb903862f3a212c187182d0c1e6148c27084a0c1c60c4425866e2fa4220846f0813061c60a4337884a1a942048bb9066e102c5d246a597961a8e2048bad1769102619b8ba1173e0e2c19cc32d170d0cde19683ed17190cb620486a30d4a0cdc19c869f06591a961998b588d4719645b4469f942a2c9c02b8b288d33335416f8cd68d2f343c16e8d108d17347441c8d1e8d1337542368dd68d0b38cc2798e348cff397c3018e5c8cf339fc17f8e80881f3a1c1808e8888170fb45c8840f0cb20cc45b643ed881619e419983ec8cf319645b54673811623fc50c4671943614ec29189b88cb32d8c0558b648c872ef45df86a10d360b02320c08500f518fe50c838305aa0f5231eca1b137a26fc43d853a8c6b286c4e4874f1379189650d88650c01188e4b089528c43260c4b9461b8da202ac3be821c8c3324fc56089408c2f13cc02246138bca184605082be8c1b286c4dc8ad11379182e4b78ab312ed181e1f8810507ed18160c284eb0369180e4e58a1a8c03271c4df45ff89c6139c51245fd948e08222fdc14503aa06e22fbc22d028a082a2f9c159043917c64168833056d17b606580cf056517ae258833e8bd3220c50c45e7845a08922f2c21d044602e42f1c22f057d177e34e869f144d17764ae895912ae256c16086970d32289a2edce1712be38622ecc8cb0baf2344160452390fa148a2e5c821056d170643d85c08b8b39942c18e668b83208447545bf8cee) (ReplayFast.packedGroup 6 0xbfc5964b53827628925a8c48709120aca5a7c7550e152d364e38a1a96971f343af89169693370453a4b47904a28942778b2e968b0a7c0aa822696870a6416043e393220f8a5a0c0d501b20aca59fca93151528ae01881870b7a28aa59ec4eb146e29da59dc8ff11dd044e50a810f147a044a032c06500ce081a59ccdad166f29c46de877c966b007c00b85e3013a247a599c06f00f2081a598c06b00e6081a54cc69115321a4a597c839165b28dc1a249b5803e007400b85e313692cae5df8bbd0247048c50a4b2993a61c6a593c82f11e52c963f4872c9503354c5408d5495af2b5c2e5c8270b952c8e0dd8a3b03712c8637b8b1f932625d2340c68117062c765d6830296372854150810e963305fc0c182b2962f264c58ac30512d92c4e09882be9623080c036820895ab320464b4aa38d022b52479c8f3154623a2587c9c912852c3641a872c936b12e44da45e3845a178a585c86f10e60ada584c2d5061a243201bc037067929e61b08a7906bd2c1e4f38600946b219451a4b0585aa0d1a373c6270dce183c1834b0390ca2c0647f88ea95ff16042f94afd84fe06d253bc34114ee0cfa57dc0c3018a0aca36ec11f0dba0afa57cc81311dd2bde173852895eb29a46ff4af385ae0afa578ca7707a1293e0848a4f0d452bbe1fb8a7907e92bb617b82f5154f254c553894c95d713ac5704aa5927a2a944a14ae98ebe287a573c8d1117e2b961668ae388220afa570c041036517ae18885ea95bf1ffc3964add80aa285256dc14315b30a1c1014ad78cfa2b5648188ea958f113c49448d79042235a40bc8e9102e2b1a568c1e503d2070a564c837158f20d429f4985904a26120fec9e7138107b60f6829103f92afe02084ef06792ae64e48603011a205255acc3d187e078c0f582be90ff11ac05483f08c7f0e0c16a887f0c7d02ee0d980bb036918f650d89e90c792ace40d8ab1920623b2556c2d706892aae1c182f3107d2a860c181b2953b286c4dcc9e913710f2e50c83cb15060f3254bc2db05812a5650c89cd0fe5265636c899495270abc3f2477d855e1df23c5c4990f150fae4cd83ea886f266c21b445d933611723d9c99b0f650fa624c83e88673126419c400f86661264007433789320cda213c4990666109a2d7c333093216ba229c4990666114a0c3c4990666061a018c499066600c2181c49906660c0a3d0c1c10f411e7e0e0879e90171b64405467f8db219fa23ec6d908f92a4636c87828fdb37b43f64a8b9bda1faa53ac2af08bd11ce1578dc708e529c66f68df094d337b46f9476b85421daa019c1b3006606e252fc26f14b209c2304c7010c11296e2da8c9894af09fc0c281b294a721ac43682b6807b0dbc01e834286ef28646be840706ed291615080c704d928e613f818504e128de1b5836d1449023e046808f0bd128d647d88ea9467021c117820a94631b5c6b04a2f8a9a1b7c516c59114511e764c08976838312643ce81c11457077461541c187d2070224ccbdf028e2f82199c49900860cca514ce7d081d288e27e84e094431bcc60c4a1f93d2270214cc29912a1034e06980d111d5287617a846307f51fce50c87f3142f195c2f44985930a149a486c2ef0e511146228890d1431284604d807c85330a644a54a0d938e28621bbcd85065b36646d64303865a0c0c1bb4a079aba28066998d4683bb30f40ee8c3e9397369420b8da688df1b144a8827d0e491026204846e937f0cc4367851e937b30f43a08c3e9377319463649b79b4a17646d34201846e08042f449b5813a03024d7cc3d0e7230fa28fc1f10e49025e04b851e935b1ac415b49a39b3a36c203ec07d0e4d266e67882d919e50e2e1c5896e932b202c3c1854d0dbe25c6204859108dd25a61508a1492c331b4640494584d2299c13649178f6e245a4a0c58102b61b6a49fca1501ba0a8408442d98fe60b6450c493191f224142c7492989d62496020833c923f08845308222922f1b943d446f9845a053c42a46f58df21bd415b4911828605d409e49078df626644b648e5845e028411048d78fce1cb2464c5830e2d22fe4ad895d058122ee0ec8891807e1cc243fca4707a521561128a4d044d214e301870a90931bc44c18978908f1fa43b7483f85aa1ca241dc1d503b20afa419c0dd08ca10ea416c83b107e24ea415c287103f050c0d948199436271c38547fb8ff61cb240bc83711d120560a18202902724042288a18902336c46d984071b3220366bd8d848f1f36046cd46af9b023652355cd591add1a7e6978d42885334bc6a443eb87d610a234ccc93194d1a5e6498cac8d1731a463e467998d2320a0c3c18718ad003e0078c348cb3307461a45af801e30ba2c2cc1d185d114e22986ab1951114e213869f1929109e20f869918fd107e20f869718d5107e0c3868b18b1061e0188453188900c600784271861003e20f8187183d0036007800d0586014428680308adb0b14065808300f5146e39c81e30d5d11de37a82c90d961adc2b642b185921d942d740978562025a22dc47708b5025623b80948a33146c28c41618b0a058202dc5b700b50cb6196878e86ef0cb45d883770cf22f1220fc32d083e19645d9467f892a19fa405c7870cfd202670a8e24900f385471147f59c26388a3f6cdf51c091fae6fa8e028fcb371423947e39b4636da3f0cda11b6d1f7e6d18db48fbb))) (q (q (ReplayFast.packedGroup 6 0x121c5b083090716010407980eb14360b2c41b853f181228642278825067a300e2798bfe871711a44b784f316d62492074c5ed059202c46058c031436094413180e9181a304443e887b06120e2c607896e98231c2c3cc896f09e6260c0d94c03974e2b84601896e95c313cc4c18ae0981f13cc0d94c0d938e023450c4c0b943620dc41a85230a7e20643858a19011a2e9a604ca1b180f219440c4c058d2e0fba5a7ca1b13922d3a601c7990e0a3006291870a891329f419d4469930225ba02ec07700ba2c4a211c4690845121e24484870bd92ffe37d8b1e95032a0469f479f98a631743cf4a5b98f2321452d4bfd807e0cfa5fdc03f06de29da5fcc03f0bd507fe0ff8a1a97d72bd47074037889e00da576c6fb0dd92a964ad894283ff07fc38846238bfa2fda2b6c69907d508f605383870ad907fe55281ff10f608f4438886514322db450a82a108d602a40c284eb06220b7457683f910fe10142bf8623057e12c43e8804b050209dc5f58366904f19ec481882711d92fae27a81c28c472bb423580a9030a13ac5f584eb062213d41b681e105f60d944cf862297d72fac5ad899305312fae05e80bf046a06e414081c295db06f40d388bf15d92a965f58aa48dcf19ec41886e6847b2c5c4c98b59047a0a625fbc5e3057e022c1054aa592b62a925fac3f9149a0fea5f9cc650b6a31b456a4bf1854203744a24b898b5a2e2251cc2a1018e28e25f7c2b716161cb22dfc5bf162d2e0e2f18226963b2c745c0cb8117062d825f6cc6f19022e925f5c295053a2a9a5d0c0a917412fa65388d4a848712c41218a3692e7264c4b94ac5929e2b144a84be7828e24ea5f2c12706fa0be25f1c03515412a5e20888cb152d2f8617a858110fd2f7e0548bcc97bb2a8c5edc0dd14292f661f78c9719551f4601f81b5009200b4351476f96c2204c21683e48e670e0c15940c9942a26645578c1906720cdc3b78b1510fa25b437f8701120e328c30584f30b8a2e2c6c88e27054202a45eb8b610d02037447483e516ee36e423688131206317c47f8d2b0f3e28646be840701921d6429d8c6518f2314c13c85b518e2321462d85fd0f4a296c6368bc1195e32043d98bc3192e29c465583ef1a66353451887b51aea1f446c487dd1b3a36c45a4847317a613fc31f8b4115fe381c72885db0fea202c2a68a290b221b7c1e5ca911c3e383c6fb8af4819326640548a1901ba23a423688c9179a1ccc13c88530e161c5c49580c905ee02a4150861b129e0bcc5a0877f15fd03262e6832f04060f2c0a180c916812f5e48382a113322f564b6870117712f4e01f8731005a01245aa4bcf816608725e6c3f115060fca5dcc27904e11dbe305890713322abc0cc819b0c1228545e4876e926b2ee438b476f854213cc43d82cb031e066c13c827116c22dd45a083b307ca11b40a188ff006606e40548a190ede05642c08229017e178c27f8bce8edf21ec4cc8bcd0ede1ff449a86d117a324b44a74935843a160c49a8710979f0bac1f94bcd8ffa2eea5e5c6cf12a92f2650a89070332066c3048279178f0a8452f4bc580ba2d521f7c99b07dd0fae4cd83ea9787266c21047ab93361eaa5e0c99b06692eee4f48b6e97732adc3884bb794320afc27f82d707a52ed62c080a107e92a5e54b82be9767113c50c4bb1816e02d40dc49959c0e1df47078809132a036e2ed8e1e809f036c027871e963702a458d4b1593322c52034c3fb00d20fc2518cd4d1461140e50d88650a052ebe50d88710e2d2ea635f8d909377326435486c113752e9e30189c904052dae4098447089e23ac5b54ba58b6a325a073c9c703f9016e02d80e681730a8411180b9043926d604389b4974722fc3fc895297430a8410e4b9f80e6088a5cec231045628925cdc09d022528f61b28a3d06c12e663ab8759056d1b8639586e0972b142c02a835a946b209451a4b938e9e287a5c8c993097e25d25c7ca1b16da1c5a5c6c855045a184a3d1c7a31435266e65c828b196d0cde4cd833714de30ca19bc337189529be61e8c3f14de30aa5c5cd6b1ad20e261c4886914312e2613c80dd030a1c225c3c603138e0f42125c1f504960ada5c2c60309bd2b660468ad8804f00b401381ba96ff20944c9898112f12df615f85e301162dee5988b3300ca0302557c977155e25b25bcca1508ca00aa5bbcc190cb2311c62481dd185616125bacb610a4623a25b9cdad1b5e1afc6c886ae96e3082458880bf0961015e02b8a1496df1b3c4c9894a860f010c1834b6d87122dae4328a1896d30824523820a8f4721943d1440994320f4c52383d486ef28642038d7d0852358c6ba8d891b3a36c45a48af51c1e387c33f854d0812164436f847d1c36382c6fd8b3706ee35cc36b8d5c96cf15ac17f4abb906a20dc29d4a939326149a3d3c26b14aa09ba3d1c9c715150e2e4c1838a8d4b1e9c3d18c8d191e32143524a8b94361c2c55d87108fdb2a4c3f6447388e61fb221bc47315150fbe1f7843687d30fa4625499b866e31323f6ca690fd91df65348e0088bb1df46d48dbe86e711744cd83731a792d9622e8d3894e3117469b477d8efa29c25b1cdc314e92d8606f8a1496bf063c0c58837162d2d762358a14908f218c42346598f16196250ec38114392d6e36886cf0542089a5acc837106a0ada5abc9e70e212d5650a811114aa1a8a2ffc3110bfe) (ReplayFast.packedGroup 6 0x2e8450a4c698a3630fa633cd5d184130560208afc83df0aac1e2413783de04dc4c98a1b18ce1c044b68c1498cf286c40c87670eca2d644bb896d18ce0c220f7c13703de315e1438a4514292afe50d89e90a7618320f7c1ef0edb264c64a41ef82d604dc14389930082315c231830f01a2166c2238c69157e31ec01e84f306960dac1b489770eda1c040f78271186a0a4c5128431106a2fd40348c9f02c631da62bc13718ae05dc62a4c57826e01040b5899318aa1c044b68975107213cc1a0833d027611546504c558ed628521bcc37917391dae063876a968f0da42944af7843e223254bc1550db526561028a5d040d203627986188d5716f4637467f8b7a1a2a313c3810c2313fc0cf45bb9b4a369c4e585ba8b7f34d46a345bb91a22a5a2dccd471b3216c66ae8c211b09146601982be8a2f26fc5a1445b84f205dc5914127917608ac118812709e228921e0c2e706d20d8a0f5cc3d187e2ad41698740833f0fec1fb82e70c2105f665583ee82df00fc1b7834082c302a405c41379916264c50d813702c22094607896d0e0209e40b74161826e286c6458161181e315a0b0cd2b143639446dc8c1906720cdc3cf8c1f163a2ddc60e8c730d4a381c6c88e27194609e40bb8bc10f6605bc4178837106a058469f8c9f18f2296c36b8bf3195e37dc3de8cab1786176c1f78a711a66281c5188c211836362c3ec8d9d0fc6204459f817196921fd457a8e0f1c3e2a4433f416f96062d8428a8a1482c3286c4f48abb0c1904de6458993026e058457686ed02db28540b4c70102cb09e43d3416194362c7460c8c2b0b0a2d7c0b08db9163a2ddc60e8279142a1e9c380816502cf13cc4ba41659436032436b8d3f1a56306419c83370f3e307c63986a519462f043d987bd04f22d7c7288d911c4e1c044b68839106a1e8c64f8c7914b631942da8bf3195e32ac5e183ef14e234cc5038a311842306c6c587d91b3a1f8c4088b4908e6265459b86270d561a7c1f586990d1616f461e8c3f135e06740cf81eb03c62b941a08dad06d236645fb880c826f286c5af813702c3303c62a4137932632540b58993026e059c2778ca0826f09e40b58b5f11fe264c09b8a1b04f22d7c4c9870112da25d441c883502c205940b48c7b067a185c1b481a30bc6324c10441619326286c380896d106a20e40b58b5f11fe16c42dc85bb0a32116c288816f02e205f45a98b470346115c1e083c304062e64604413792d209c45b088eb107220d43d18c9f026e05b40b281690a222ae41a280450b7e145c1b4814302c2178c0ae8854826f2d7c41a8c9f107205ac47f89930b6216e42dd851908b614440b7817102fa052409d813716a62d1c591803f08ae05141e083b515ee2df2650c5b10a2214642dc45bf94362d7c47f8c9f16222ae42588c7b107216fa64fca1b19272e642814c8b9916264c6498c95904a1e72649cc9304f210e464a8c9d82ee0a7c1384c95992609e40b5842b086a10e44c98c95192610c4215843513261c044ba84f3068a0d2c61a8c9b90fe285264ac271193628ec27783430a220dbc28e80951929326e649816b085610d44c98345008a04ec64a8097812e1442064c82f0191325609d8c93085f166c13c816b086210bc1a5836b06d22e741498a370ae60fec03483f102c6070c15f80a7028a024c1064c93991632465f88a149917286c4c986fb16be25b462ac83518a9016602b805899130bb43944c7f80d212c263dc34514760d0a63bcab9057d114e22983ea968711bc5a14c758fe2271c10042ad855a08da313cd871b322dcc3138dac972727345c94a4f8152293a635c69f0d5531a6223833c98cf0a1c50d8ae1138e1c4459287e9128e304a631c82512f1318637c861298bf2d645814c5d8f9a1ea262dc4d3099e316c616cb610cfa30b262dc4d3099e314450d8c4b18b32c0c60a4c57906a20dc62ac53f1031314613c8c4f8f4e2852626cc1b0fea1f643ee8b3e987730ac61d4c4b942a2e22503cd3f1a561b5c50347fb8be21fea61dc5af18751fee3f487fa988b11f433f4c4393960afc620cda50822369a073c85d01cd30ee2de8a2118512b966d28da713962b944db4c3982860aca61bc7ef15491ff63f487fd0e5930d62c186008e831ce43a082c098630a2c3db8ab8985f050c09e4c2d84f209aa313c4071af50c1e31383068dbf1b7c6114b53867a0d0409a8b52932b17144ca4c2998a62e0451543778b8a2e2c1bb46ab97161aaa3eccb8b0fb1309e5c5859c801f2e0400744279702314c21345af970216ba229cb8118a6114a181cb81060516f662985bc8f43314c3d041c198a607046308c76984b17142a64c238b8a1642610cb8b1ae5307e6298c5c983b314c62d4c1b971635d2389c0430e2606ca60bc6c512ba2b12607c8ff0cfa23aa006c0390019013e01c804e945f19f43d4467f8b8a19fc5174ab9828a2c8c05f820881d309440748c0f143620e441b88350a7e305c50c8aab0bda0b242918ab90e15305e6078a1b182b20d441b853f1811304e0a3893c981f03a41338263181e304618884eb1445303e0748b6104c6094406880cb0716286c606c5ed0a1a2aac5818a189817260c4b9c6f112dd121e27f8a188717050c37d8ae112e503a61288263090e286c0748a1b01ea03ac1c5887d0ece1c2c40c86031432023422783cc871703ac07982cb1436)) (q (ReplayFast.packedGroup 6 0x38d60ec845a9c6713cc4c188ba9be30da46f8492589e62492718c97f0f7624144e2871a9c5f20bc4834e2d94361d946a84e2b94361d9c6a84e2391da2b4c47545cb9206172a02fc05f14ed38661b4836f16f9385e4c98c168be317c46ee462788c6189a6dfc30f1b7d03ce2c18b84804b03cc01282b29c2b286427f8d689c0b1bec6bfc99312d92dc65b082510f221d5440a8b71065e35fc3464aa3904a2a8a701c033036613fc01182b300c60184577460f8c1e010c0d94e0189d60c445fd4df585ee0bd45dd4469904a11a26f8c2d7068505c650c8d7d080e05c22e5c5cb11d937ae00f8021062212c417484fd147926b60a389ac9bd320d44bb4c9f906a20dc64f4de78b0627a469e8d651b1d378e2758041023d378623582f51729377e279897895f310fc57c4d7999ee2fb44e48d7918f137764c8896c956f279c5ab8ab70e2d376e59b8dd7880e36b2060c0a101811e6e5b0879b04e1353e3098bb1171929ae6a78a6b0ed537563748b1e9ba723242918a1a946709ec5194487803a005c5b68865090e2bba6e8c75f198936d602b8969021135b60c68db694db36546da43e987d230f46738339183229b461f40e596c203926b5c18d1ad930c63d88c309ab300546b54d3d93ce3562694c3111a5134463a48d109a4f13ac0b347c588da34f2122c7c504892c3643d8b0c9997349c6654dcf811635a25abcb571435372e00d801715693726010801d1569188637486209b8f01044154dc594320b5c20084089a87148c6a1402f86ca00bc1ad4b79942a02a45bc4dc3943627a43384c7f98fe0bd41b24dbf896236f269dcd3b143536f61b18a3f06c936de3658d6d12662542622ce1b1ca231125d1c1bd034e264c5d14db584f22fec5be4daf8eaa272426f4dab8eaa17da6d1c4b104823686045899489ef1ad427b4d9b94320e0c16a83d29b2f26444178aae9b2b09e42fe4d9388da11944764d8f81720afa6c6c9810c15360e64986f3199536063f38ade9aff204c48183449af3286c3a78d18930b264c4c24d77933e252a5fccdaf166d0dfe054891e86f70b5c1a34379845a08bc1bc837b06fe0afa579c4eb002e00645fc46739026286427f8d6907aa19cc5794d7190ca1c1a0bdc14f02f535be43881fc9adb1b2c4d64d6b8a1a32226b4ca1915e20f3a4ddcc6d14b6321c4dd4ab1904a2ac26b3c6d10d9e08726b2c01d002e027c27f83f69abf286c432870a980325247034af78caa2bdc3484a7f86ba29fc1b1421394363002107c213041e04226adc14f0db526e650d875f137135662c180a90c0d355e3aa89949aa3286c5d7c9e7175d353e13d8a449a932c743c58c33192616142de8cf718ca109c6a2c5b51809350e29f88c89a4b1be469c8d249a8332dc35740f986be03e41ad4d3d85ee212c1ad4d3b8a7e1c2a69cc3691a71261e4328ae89217309c3ee4245930e242a120c36906de09020bdc17b1076074a120c245048134e617383649a6f1b444a54d3196b22122697c57f08452dee2f18b7b057d2c1e4c1893a82e334cc5188d4d19d21ed46ce8ced0fc605c2124ca1b10ba2c1a122c249048a0afa696ca1500aa0aac5274b7b810e2dea1b0c2f710020d8256acc6d15aa05f2694c4eb07d9349e32c86f319252e6e50a81171735293e50a846b149d34963098d23809a34861b78a789a3f325c6244cfb94e233ea68ec8bf1279346e50d875f1a3327a426f4cd19ac233b262dcc5b19a1345e4328a1a997f0c4c65f4d15808205fc4154d139a7e32ce36b8cb29a231f3437d8d0e8b7334cc2dc4cef99de103a687c7b1145d2d8e6d68b629a1b0a7c66b4d0b96ca352a684cdaf16c526b637a89ac91af235c15b4ae9938e2ba2680cd011429341e3e683309a0b02ec15f4d0184f23402681c1f9036534065a0870899ff16d460c833919ce31946388c79190a32646198c4917e609e45ee858506061a043848baa99fb0c0c2c24cfb9a9633e66b08ce8998f331c6c2413382660b9c1f94cf798ca31b433c8ba486fb367c6d84379973a0df41bc42418486090451b47fb8e061fec1844c6998d230f21b9c7ab06e533d65e0837299e71eac3d94cf197821eca677cc25088133b660d87d899d7306c6c54ce9983636221f4c3e9183d339e19b8c1e989332c45e14bdd9892307240dc81b17b931d663a8a1899cb13cc3894ce3922611b456e835e99c310142c0838108c6028417a83fc972318fc50c424b89e62e420f3c1e704952ca60c1800c86332cdc3c78dac809f0c640274773810a1dca485c90b1651337e0bc81750565013e0bc804e8183022c0604171967e36c40b84cdd992e30121bcc3790bc5170e26688bf0b860b0266dc98119b31fc449d4cd784f2297a66ac6770cf60ada593c913164d1dd6365877499a716f433c4cd1826e333e50d8b06999b27cc3ff8b6e8b871fe43f785c2865b0cb45b14ccb96ee3072664cd5f1841331e6998cb2998b1bec62e4ca199420fea63fc2f518fd330e2588c7a82532efc0948bbc801b03640064cc183b201c20f7c1ef142932e665c83ea949f293c50a4cbf80720d0265ec82f12d932ee3be8e0e997319fc34c4cb79a5634fc635c6d718d532d606883749967351c6334cad85422ee2654cda51b4e329e2068415144932966578bc2994301a4589c05f1625324e6238c1c99170da45564137826e12ac25787a318ef) (ReplayFast.packedGroup 6 0x2154116846d1682009407a82e317ea2e0c025805d16a92f162c186251432390c52680f308da31fc07984ff178a378641c83111c0931fe1fc8a470f3212c41b3835d109e366a5e2c46d178a0d9a02ec05d06cd1f16236835b0f8a35da2e0ce4301e6131650a84c508da261c50c8bde898b2e8443f80b301ea2d021dec40109fe2e342f180e9816a08241de820a81cb039450d80e901ca286c165899309fa1bec186896d106e14fc2528aab084b286460440e981d2285406e8425020f35c450c8383161103a626285811c86039450d80e905ea03cc2368bdb061a2d84017835b00b2041c50c88650b822c0a02cc01100260162262c58101ca390c131825101e6097450d846d098a1bec2ef8e391372264c46e8978898b0c346928c7f16da26e2072c26301e6099c07284c50ce321144838d06898b03941318267098a19c4683c31113261bec71e4671898a03cc1cac46d1072264c1ca86fb00ae285412e80a9168237846838afe898b286c12e8e05142a02a45a08aff059227a45af88350ce103962128a1480b720e427984c50c15016602c805b01c9318e37b8c629ba31bec5bf4bef8ffe2fba3dcc7b50f722a046a54dbf80aa14141ad4d8d963a16120becba502f92d9e07b812107f52d466198c92963720d46b58b58863b2d647024037863a00da541c9c91c9d291e2c18b8e941b007c0108dbe91ab1d7c137482794360bb41c1846b10fe2fd42c184ff1b5e365240bca1508ca2c6a302c9991979172e5b08aa315a62ac2253c8251c45127e4128d8c89132604244442581b203545a88e4301ba094412e826304ce03cc50d84a71436032417a86fb08da264c251849f04961424297896d1b36109446e87a31a222a2c50c8603020e2d9c55c8da306c5129e2538b6d17c1129e50d80c905ea11b45b085810b822c0c50c8107179a027c25345c1943620e441a883706b634ec0838a0c8953019c03c83f6894f286c37d8e2f05ea11b42538a7d09620d6c4c984a312da109446e8dd11516180c61844a786c6264c6cd40f381e6286a147c99312a103ce5ed8a15094e170414784a9106e14fc41c8b611562390c7338a1905ee098c12e825108d62ffc054898309e62f342c180f317f62e3c1fc84ff1a863a022e0ce05095312a450a405f89d600fc02f860489532d8473384a705ee390c40b8b610b821d9c3b285cb0eaa390c7338a19094e0bdc1288a83080a21fc18888d5106e12a44764817815228642358bcd07f2160c5b688168b83390c2e080a916c2399c50c84a705ee099c131825d04a2209c2c1846b1799209e05482f7171e209c2358e67143202a417b8bcd1b5e232443e857f1cce28642fe84eb09fe2d9c5688e7909ee172c700482788d60fe22e0cb611cce286425382f71c86098c3af846b015227a45e680f31d06291c3af8b6113d2209c48186fd0a46170443e84df132635b2741ce01171e0fe427f8e81986237426dfc4631b7d39fe41b82129cfb0c242f84e7b98ca16d42294e7989d618146a1803f09fd203671d8dbe8b77272c62085bb107600fc59181b5028e203273ac44f1432204c43288ee8a3314646a1ce491762215231ac9e90c69121e050848696cf11345b341078202041c5e644a7894e286a5e5c99317952c365fd86108a5f260c2974817902e1c5a2c3c603170a161c38848d59a8620d45ba44a784a22d8412e8bdb094e1b4436786cb142a39344c986fb174210942c18aa71b5e189450c88d50df62dfc4c9892d161a350c41b8b5f11da366c25448d592f220d441b8d428953204c57944a793262354721825d142a036406a80a91cea39dc37d84a709522d445d08b1f1256346a73bcbbb1296160c5e78b4101ea03b443f4e75929e255425384a91cdf27a45d04dd3925625e246ace6f1436264c12e8b6111aa21245ed8835106e14fc50a891709ee374c739c0a90f921f3c2918d6711de24c44a748d591aa28524d6c92d16192356737899304c6035446a8583129618943688a19185e2d041c182d51ab1235646a8a1b015203747388e6f1776264c12e8b610172359c4a5894f13c626b4701c9b1102d26b637d89931a4e390c148c26316c209447018e310bba1bec4c98d270f1a1f2449888ef11da1a3c148887d106e010c4d681b29c071c945178285126223bc476886507120a4443e8839106e28645ac89ad059220fc7014e71818e2852737ca471429366e41c831112d9291e72182f516c203742358a47181716045ef4a47943223fc4778d1691ab2f6c5b08a1b1cd228647378bdb1026286c7348a1904ce098c6948e710712235443e887b18160c2471d896f1c6619cc27f8a471b3605546804e7194362f6c7348b61102e28647218a1501b2035423580a9119239ae0aa8e6b056539be47788ed071221f441c883f16b20b24736cb41142939ae1768bcc9cd32d84733c865167520fe176883e9c9f160c26f4e4d845e2152244c04109e61222724c0bd017e06e255bcab71435390e5ed8e431aa12bce2fe84eb15e6322c15f4e4592da377c18889109c872d847218ad31c8e1bec5bf899314361d943b3875516b2388c4b68ddf10260c446458e4514d9391e50c82489c8b180c5ab4e4396c238fc40b8a1a9c7f21c450d4e3d92f213cc51149258de228ba244c489124924466458a6c82ab05544884e3b804200740a2883b08b538e627989830bf5)))) (q (q (ReplayFast.packedGroup 6 0x5c240acca519e905c60b88cf48f8b0c0c3c547498e920ce467388150e920ce467381c10f8a319463886a519e626ec3d7481598f2208c2da8cf31932321463987ae8f8b34443a4833919ce328c67888150f5f332c58e474998322c743c58ce703821f14696827518e61a946798a5b137631943a48c190f5e1f34492482398f207042da87a4902b070463986a48f8b2c743c58ce70382328c67886a518e231942da87a518f218d2356c383107d18d631a8a1a8d3f12e407d460f8eca317a2ffcb5912f10e3e1c7877285631b2c15845c1965604a435686428b771e3c5b941ef942a01540f7451981d20afa28bca15018e0a845cd451585ae13ac68244e79afa28643c78dd6818308bc20280c089932db450d44bb8d9e35da254cc6719922a0434f442584f205fc0a18026874f27ac29d871686ef34fc36b87bc834306840d842c382ee145213ec38910ca0fe42028a1884eb30ac3798b5082e326ec65240f390463602072c27d04ea1c8a048c839061e2c0a02ecb611c860974079825104c611b40728a1b0df6264c6e88d9b00ba024450c81711a4e0e9416180e51436024450c89931ba22d8402e8171074a1bec69380f308da390c131825104ba1d7c6a184ff06ee0e244d885fe86ef2d845ed8a1b132601740b88dd10df6349c131825d04a21d7c6a187670eca2d643aa809114320e946cd88eb08a2322c72286130c06160c38842c39a1e0b0c36789e91a3626e414788dd1ba50b0e6a181a500c62db452383830e16214c6a78e1905ae322c65f83a70566050c5d341a589fe18442c185fe82e32124564891681232f6c50d8b6118b1017e4328d3a80bb1e5421281711c86039450d8a150152031c3c687950f9e38c44c980f308da09745b0805d11ba234c464870b1ace2f3417b894f1266177445f8b1b0c8e1a4202ece431436285405487cd0f1a1e543e487cf13261bec6e88d9b00ba03cc236826304a209745b08e0512f221246ef897b00be350c41382c3168230bc0568ce517ee02441738e4f179905c650a80c7172e390c0728a1b01521f3463c8bad0f2a264c37d8bdb1ba2366c69586810f16339c0e08db900ba176c7038df701e63644131825104ba099c5b081a5034e0b344de86431a4e003c6c18c7314b61a946798377059a11b446e88c91742301c3858a1902e20b9c5e643779c0a2c0c42483ed143230646a18c2b080e0b0c73d8d491ca233fc69a8b65146235341bb87b9189910ce27f8dcf057d0b0e72182c301e611b450d87550e162a0c1c486108587272450d405d80ba286a07fcda51b4e272c6218ae7059a16ea074c0a10952088a02ec0e904a20974161805d01fe28642198a83077910ce1168855016a2da202ec2c300ba286460343bd82c2285207fc2c3180d017628b8993074a390c161851701d2017407280f304a20974236899301fe20e42648e0481ff03fc25d8c02874b380437d8c031b362fea07fc4ff01fe160c52385fe81ff13fc07a8b0d0c26018c5b68c8b06d20b5c38583a7197e03fc5d342c38a2e139c074899301e611b4721826304a209743aa87990a7e366c16185731a4e350c28c858308662fec1de8b0d0c2603d40318c8b05660e9c1d2881488672d84721825d04a2098c079805d01d2145c3c889930f32366c2b98d271a86170428c89b11356160c3b28767143223fc21982cd02de00cc16c814715ee3472219c6130c1e10cc62f460f8b0611b45b38c5a8a332d8472180f304c6039428b89930f32366c2b98d2701d209741288d430b82139c29f82c308da189450c8bfb09fe03d42ff806316da0acc38880b30162180c72681b90c1e2dc416b85188bff067c5fa8a4d05ee0b9c69b8b8281eb0bb407a8bf48b8311b460a80411b8e17b417680f501d60d0419e8ca1089e2dac2c18a1911ba18022b9c9930eca1d9c698451780ba264c2658c9489cf06640cd805d09960c72074c0e513d20944131826704ba235402e899301e611b45b085c11372180c43e88dd10f603a427385050f9a1b3c37a894b0f520cc428b82f700ae0b4c53f8c310961139e184896c80bb0174260c0d51429017602e80ed098239b20b8c6031392271c50c85e302e22df2260c26304a2097413384e70b8215cc27380b101660b2402e82e704c6094412e8e4d0982264c28c88491a621d9c73f45c191aa34622b9c0b10166017417382f701ca0eb6131825104ba300c5dd899310aa393429783ac89cf02c46e8805d05ce094430189c9138e082450c85c104ce03cc236825d062229b427184e71a5e178c1158b9d038611242b945c19c0a300c41c8a6c8ae72f9450a43ad8066392415f42e38df6264c4bc42158b0639ba07fc0b1056501762e0858300ba0944131826704ba235438b887d10f603cc07288dd132603fa0b8c0b5041103fe37a86cf09be25446e940e981ca03cc425884f0a8901765ed8a151b7217042c18daf0b6a31e4340878b19ce31946388c8519321e843d280e50c4a28647218a4d0afe15cc72885db1c0e37dc079846d1b22094412e8267018e2e5c02e8a4d0b0611b436880b3042a2d0401280f505c62fd420287c5009603a415f405d9c9a2154116822b00ba0b240588bc50096015407f84ff18562ef45d683f9186630ec5b68a471b0635e434587110ece31246028603174e2b5c1b98b65075a0e9c69581710962389c17c85fe80bb) (q (ReplayFast.packedGroup 6 0x24fe6dc8b49026607fc7038b3917be36645d58daf18cd011e6ca8a1d008d0de66fb8d91185630646c680e50b6a196463289b914b631e413a89611a3e36841b98ca317b21ee436b8993143235ec64a882f1a5634fc5268a811402296466885b1086e366449f827906f21c045e38a1486f328645ae86250b06264c64a88391a4e28541508bf10152088c218842b0b4a166c3038378927f36e45a481ff124b2ce45fc887b95963502435c36f007e3302405c9a31015205e4f98b5f162e182c5f787ff125a2f2a405cb3f169204ca36fcb45056503960728ab68d6730ac6c68275180e26bc350cc2b172e363413a8c7902fa301c6508dde81cb039450a80a917be286c2358b5f132627243ba82130a461d645cc8823042a2d644bb85830da22f3417b89ad129d183643d887d11c62c5a0ffcdf70bb6201c68c86de83db2b5c5d48ac8838b37dc2ed813397d6201c36f40e59436286447f8a19139a285432b8133142a28644e689930cae03742338dcf109e02a440b81ef127e015c405886b16da21b46bc8b17060a18344d88757173207fc0f681c50d261a8434d82c10d8a0392099cab7109e219464f8a9509061c445818c5901520a842c18b61005604ca306ca150c1a393c69e86b29017285450c884f054202a4492846701ba273432b8a9509061c442c181338da6058415f82e7082204cc5a346df9016391436f4bfd89f20db41b243798bc60de45fe4e4d880e339a663cd2b198d03e6236891301f12a7654e8a1a9c9319645a882749c8b387c697480b9c4e202a668ccd10fc12b2656487e09c8733443ee4e3d99a21f7a56bcac90fbd12a62548ad69c6b12a46c34c6798ce361a359c6b31429373e6e78a1a8b77338c57c404f809e16ec1594ce189e60d0266bc33b00b631ea253c903094d330e1208da3028a0822650cdc90b81321650d89c313ba1c42212c30f087e335c16a849f18f5011e1878a19087e0e042318ce11b8a12c415f899318f6148401f8bfb174e0b54023842509e61bdc1598ca10c15183e33e87670c1d003e0078274943b0c3c2c0843f19c228746ca83bb1985207e3208279103d20a62348981104a240c414870319091496481852499f733ec58dcd91080e268a26fc4df0e2e2c6c2914de7943621c44f587168d671194150892502c214621d3c6b3074d15664e185589bbf33d46404cd78542335c1c78b188eeb1bdc3ba40e581ca2542196cd91080e0cb26eecb6103dd20a6382882912dd376e3c78dda9baf101c1be4c6197ce080a530c017003e23945308c608c4709e471a86229bab0a7c37c4dd395761c5a377c279058503e667180f90ddd373e42e8b569b5f19fc65b4da1937224d26c0c7010df632b2359c18d031619ec3594a9d8ec22a726bccb6d10ba2f826bbc2a1082532ce7158e051c5a2d625bccbad0cfd2dc65e682e70bc92b2e63289cb188216d45b84a5998ca268c67f8da51b4e272c6cc88d118d236146268cb2924b285415080dd16f116b65b08a591cce2b2c5814317870216b418b467f8b6a31e46328b97189a15b44d789250cfe06f4321481f903e0aca631c999105e260c2934b3d93061ba44ba4545933e1512587c871164d09d632c82748ed3286c43d876891af010459e47e79326286c4e4898116fe318c37f852304261d645cc88d70fce286c58789c9128e1c42622ce1f1bf6382c4038c4481132864044840507a535b602d833a960f0b6435e89c9160d2ade50d8871156d1b7e36f8cee9a6b260c6ea4d2f9c4e2a42696c82f1bb92d460ee8b509a3b366468dc6d70b61003e0ee800e9a3337ec68c445d9b5a1172403caf5100d346657a8e109a1b367c6d947e19b3a1f8267fcd9d1b6524d649a86a49017394440546df9ca21b7a58dc19316352fbe5f782b68b0f160c2c3493399ea24ca356c30d0d5933d63d788d499e32844159400f801e324a673cc270fbd0dee1b4837a99bb01740f74ccb977e1a845de45bb81ae16ea664c27f15c132e6050840515dd28361738a0c996734d46594ca1858a2d62642c52311d5301e63c8c0682f705ec15f4c7f98ce2b5a62dcd0b18292a066998a80980f1aac6034a838d56334a537cc6d14dd2a065418a8098b311b423288f2862f0c5c21f8832989b31e42da8cb8982b1b5c67c4ad58b6a2b52603cc8102f9139e2738b368da7285404e86d2973f1afc6c88d98949b34cc52646d3973e044a2ddc0a50da510a669a84288a8b27a42a244e78b76139a399c3870e6519fe492867f165631a213ac7af04ea30625efc2f50b0211ac5ef4b67845e368257bcc2b16cd2a0667c8af71502351a5faca15015200aa5eec185178b09e41394ba79a4e29da5cdc67f19b92dc62b68ab50cfd1b860bb8d0c8d731ae43704a6f9902347a181c30319262f745378cfc96cf1f146198bdd04ea306467e41718f4205c240ac93513561a9452d881496cb279c6f34b1b833635b2007c7c5001d2bde6b18ce895af358c6754ac99ac633b23dccb650f712a0e5b28d4c94ff29c43dc4a4d94e23532523c3e918e526e66738c709357339c639493599ce0702499cc290cf12496614868a91ab30a46374659963a1e2a181c3030cb110ce2198a18874f0e9c50d427d90e209f2427c8651725121e4388486907f36bc50d4827888e39d21bfc58306fd0e3e06b838e904724d450d4821904221bc6c041718d4a) (ReplayFast.packedGroup 6 0x286c28389c913062a4c2ff87591cfd0716054846b16e106960d2827d19b906960238a150976286418b8a1b04fa11ac188899f01522f7c15081a504fa285450d80a900ba11ac25d8a19008e36d4150867d062e2d2c37282b10dce2fd42918b7111920f942c18795120a23e438884e90ab212f20d2c1c509d636542a2830716e206942c18b6d09bd1516023818509d62f4a26fc67d07ca1c4448188130a8912ee13e8a15143616e46b8427d84f2011c0c284df0b5a18d450d89e9142a0c5c235831117be32b425d8b6105ee210c42588ed11d22acc409827d15e516b64cf8c6309be28545ef82a10152011c2358a1b062213ac0c28279195a350c5e98b71034a160c5b688230e221dbc40d85458c06244226fca15143216b450d43079436151417b89e909fe267c33e80a90ebe2e3c5c283f909be19cc4188d92838b18d4054804709d6286c4e487550cfa11dc5a787691c9e148c43e86f5038a20c418345ad808e06146bb85ad195916e65c4804684fb027c13e4425943627243ba8a1b1732084a1f1ccbb1bee176c62243e1871e34e42f2438f809634820e2c2a1030a09e4681822281cb011c6bb82a100ba2f72048ce49148d013e6638d98808f011c50d804f1aa22aec3b18761102d013e50a80470f4628645ef8a1b13d21b3c5af804f051e24ac31e404f96be264c6f48b211b85011e69a8a1b009e32cc0728047142a2504703838f0122101c36b865918ca26e452d8da10b6a31e460c87af12c2347c1b983771a7e013c65186ef0dc22f642e58db91a1634ac5008c7f1c7a09246be85b11bae2d2423981c4871f013c4388047142a2c3c3708425008e1b84048838f055610fc1c08941015237141f186d1043a0f845c88cdf170603d67198bfe809f286c02780f506ff264c29740f581ca02440278d970dae34fc2da865918ca26e452d8c790b72258468f85f119462f6468580f50ff6285207acd7d182a2c6c19685b114022614695404f81ca16d432c8c651372296c63c85b912c2347c2f88091008e032469f86d71bba21ac1bf80e5008e02440648a15141a11ac3118143009e1ab417680f5080a20321bfcdb906fe20a45a48d2b1afa33ea435c5b519461b845ec8db91a162d2458d8cf918fe35f45008a351a5517c669a85f08ff721946048c350ff517c650d886b1b7219640728c651372296c6d085b518f230643d789611a3e0dcc0238a151282381c0488407019234fc1bb86d71bba17c4414837f1a5635f45f48cf919ce238a2f8ca15019219640728c651372296c6d085b518f230643d789611a3e0dcc1bb8d3f10d636e402389411c0e02446518bd91a1617c4471c7ed038921ae50d886b0eda34aa435c8e30dae19640728c651372296c6d085b518f230643d789611a3e0dcc1bb8047142a34fc4358465061e02442038d9105562fa47218473163633e46be8865186a1b6c0e78d2491c7011c71786e090d7011c50a89411c0e07122f8cd91080e1b5c721437f9436183c60440919432011c50d86251812160c50a837f0db61fec33e87650ece02442f888471cf91fee0238d5b152e298443288ff0ff6211c69681e70dc20f923fdcddd16ba024402a84b106c60bb45a086ee8be3011c0e4cb3505561be4258846b00aa29e41e0899309f6143c0e486130a5e049c43545b98f5e34d460c442581ce1d9c3b287fb0be1011e0238dd1008e1bec32c80e518ca26e452d8da10b6a31e413a89611a3e0dcc36b8993185634ac53f8425143614bc7028bff1b3630642798d8d17f632cc7178837106a364469f853f080e2fa46048e431afa305458d8df7086e28545ef8e0709be07142c18b49065a36e42d88627140237245cd4425808e017e50c8a1b138e381441b883500bd0de669f8d911a5616d463c8bd90b722492023c37913261e740238a1b13ce109407285b518ca31e413a896119462f6432c89b914b6347c6958c2b13260de43108c191b1a36841b987b91bee21c4388860b0492180c2798d7d1502238c6dc8b0f1a7e2b2c5d68dd70cfe39345a48c6b167e24fa471c30f087e2442023c99306f21e7407285b518ca31e413a896119462f6432c89b914b6347c6958a4d1b2230ac4c983790c4230646c68da106e61ee436b8df71436109420380c91c8634fc5008c7f163610dc0238a1c884b286c4c9837904f228644b68c090e0228541508bc70f362c0a023ca1b01ca03242038df71b22176c6cc832d026607fc7038b39008e36e21bccd3501ca16d46328c7904ea25846518bd90cb226e452d8d1f104a34ac52686d7105e34fc5008c7f06f230ac60c8d8d1b420dcc3dc8df7135a26c407289ad1b2a0de44718a1517e216942cd8b57084a180c6d149b19b722b2c6eb8b49049235f47268b3f03fe376c4d84acb9a560394564c5b518ca31e413a896117b234fc5008c2b1b1a1b5c50ecc6713632de465b49ad86f2391a49fcddb03fd24966c8892486f337dc6c88c2b1832363407285b50cb231944dc8a5b18f209d44b08d1f1b420dcc6518bd90f721b5c4c985db06f2101c64a882f1a5634fc5268a011c8631fc58d8437127e03942da865918ca26e452d8c7904ea258468f8da106e6328c5ec87b91b220de420386d7132632546958a4d1c8637dc4178d3f140231fc58d84371b2a30ac60c8d8d11c6011c70381c5065a16c46338d7d196e30d46268dcb0c4d))) (q (q (ReplayFast.packedGroup 6 0x38fc1b8837916b2388c4098b5705c6180c4c08316864337441c7804f041e13ac02084b7050e1bec4c98321143202340fb898307a613dc1c185fe896f013c2f5844f064228621c7c04f09d601041c7804f09d601040a28a56871f17ac25b838f089e20dc41a88dd143215ce5a68d3a8ab3083c5364307841e0c1a18cc20f063113b61078910862f083c18b44e989d213b22a2c44f008d149618880468a2b083c6ca450782e20dda281c05d18ca19644dc43218642286a0fac1f5143507de0fb8a1a89db374c50d44e993d2286a26fc525143512f65878a1a890f121c50d44bb8b0e286a25bc82714350f4e6d58a1a8757355c50d40c98192286a1c7cb6b14350e1e5298a1a870721f450d437b8ec6286a1bcc76714350dc63b28a1a868f286c3b3886d0e150c86604857283eb271c41780c90ffa2c5c1d981f51add0c6636b8d3f1a5616d45ec8a010b6231946268379196e1afc18c431599b624f430c82d919c107de04681f6855b2bec34f420f841e017213ec53f143507de14381451b56214c56c4137896e286a01bc037026e07160278248826f00dc12481f7038a20bc50d849f041e00dc43289c70c02160c41c86f304f230fc61e873d0e86372413e8315026e09e401b820f038a286c24f88650c02160c18a8c3f187a1d0c39e89c704fa007c51981eb028e0ab209bcab50a3612c4173820105b204dc51e8a14862b01046e48dcb089e13545be8ab5075e32e213eca1b11ee23f42c441f7838a286c305897f006e30fc61e873d0e86219430081f711ee16220fbc037038a286c43280d3142a36046bf41c5806e071430080371a2d0716379818504f2010410780371b92372c190827d0de613ac0c28315062207dc01b8c3f187a007c28d8b4d06d224042758311038a286a190c1eb071e180c5bd42ad8fde0ab449e41c590ca31d40e2427d8de613ac0c28315062207dc0208321006e30fc61e827d003e378c28d8a1b138e21944168c7484fb1bcc0c28041006e07ac50d89c7071d07de020820f006e09e44d789bd1b92113c1bd8ab505a607dc1b8827d075e386213ec583197107de227808d041e0d1c58283c704f900de50d8a19006e07dc02789e7008e061402e831109d609e461f8c3d0e7a1d0c6e48dcb142a0a845c488710f361c446428603138a2df470c84db05ae2be437e834483ef013c5d7403794361bcc50c8037011a09e44de8dc91b9613fc0fb844f07a62e1c16c84bb003e0b4c0f588bf154a304c2798cc917222f8c0bf842483ef28641c186031b96372427f820f006e023413c89bd070e1bcc13c8185070607dc575438796d2051c22783d305b224f445f82d3176d0e0e50c8dcb1b9200dc0468e14806f286422786f3041e0e0c1c38b19011a09e46e583ab041e0e0c1c38b19006e374462a43ab8eda01041d5876d09790eae2f6873301f601041078c3d09aa0c4c26f4037830a0c5402084eb011a09e41c38733034a0eac01b44df956a0eac039833d03562da21d5c3ab019a2b6c13ecb3104f913566f882d706d235b225ec0411b8e050c02d8b691be2178a25dca19089e127c55a8a191b9230f402082d708122c4c66b44b790e22d5a212c5ed0e6633c21d3ca1b009e208443883a686e30dc42e1438f986e12dc2768320862f0c442758910856316d463c8c650f8a26e452d82b0862b13ac6e341a189e626044c1804103410ac61818a6e84fb17b407d41a5850e01042758dc70176069439841a1867e12c40a280bb0342082a072cb1b01c90856485880a81cb364407242138b7e346a107ca1b04261d541078a190a05083e109820f1c0a2d7c41a8424841f286c13f81850a2e1f9c1074213943627244c9877504fa084c5ac827f0082085451c8a14842b2d7c58b897712da148c2798701104606cc10a82d90fd209065d98488842b304c4a3872c841f0c440208e01158e2c1c28a41c58d0e0b6410041a5862a1b72072cd7b150228046bd8d1d19fd02461be8b9f1a19017655b804f9436011c0d28311142a013c02e846b1bea36fa02ec0e5034a2854027846b008e0c446df82ed0a0a348c69c85e301522ca432086de809f013c0238a150542039402e8b29038a3654320827901222f720e2ca1b009e2854150846b01ca01740548b4f107e2db45fa8b64809f07140278279142a06945948a1b01ca190402383111bea08542d18599099e135451e86ad0482083c1594215808e0f8450a420f82862da20e2c635009f013c0728a150c82011c5948d951aee09e4048c0e5034a285423580470622133c26a838f1a721ab461c8bf6809f09f4615804701ca101c6c881a51a7e1b5c65182750cb220543de81c51afa242c50a8bdf1c0e024452d8ca5062e36e40278c19142a328c5d686b2809f316c58d8b4908e6285402380e5062e36e40d284070dae34fc6c88c5b16362d241f18b390fce013a0e2c20f008e285423580e51436219415080a909d606145948c35179a0714176803f103d083e50d8047034a285423580e50622219447f8bdf054202a41228625186a278c10a8bcd1ace088c0e282b105ee0d641668993129e177445f865515322d8410740e594321e8c07243e184f206143d343079af634fc6958a010b6236645b1887b1a11039650a82a11432286c4328047034a0c440728c35099e0ac6054846b07c1084e50d818b0eb2084a13ec9930dd2) (ReplayFast.packedGroup 6 0x153a1d3c54f07330e741cd82b2871f089c5318222800f28644418007110d0e1e1c9839105650e0e42c839886f7119c23a837990b223ba1b8ca1310050d865098628868f283c30e433f858a194443386448633043450a400b9412002a18bca0500150c56501800a860f27fc00543039352002a163c9a700150aee4d2800a8573249c00542b59246002a158c9210015001e407800680071f6c00142498fae002a11ec6d5000d08563538002842719bc003420f8cda001a0ffc66b000d07de334800683eb18ec00341e78c72001a0e2c637000d0646319800682f718c40034005800e17e40024139800e17d40024137800e17bc002400980121784005413380121754005411f8012174c00540f98012174400540f38012173c00540e58b920022064c5c7001103062c68008816b162c00440af89020022048c47f0011023e23d800880eb11e40044001858e000202fc2bb0011017615c800880b70ad4004404f82720002023c0af000900f603a8000805300a40004037807a00dc0e28a6b142900de50a85b900be328c02e8c650a062e5c02382751376329461580370122381c0278db9175a023c26e84bd1c2e2e8c1248d3f0a0e05f43218d7d18b616bc1b8805b1326013c71f84dd0e2203040488a9d0d9e0dec666828f060a24ac2ff405b989a084c02d8b4908e602d465b84e707c5011e02f8047142a01740278e3f07c216642d1827903220a9c26e87170f3604dc30182491432149427585051986338c57c86fd09d9017e027867d00bd02460278249097a02d450a80471bd6286471f84dd0e22180c04840b5809e030471f84a701e6079c5bf4091808e0c442758558811f2eb402784dd0192023c50a80b50556011c6258ccb177e2ef434d88bf02522cac02784dd0622141402a817b06d20d840488aa709be37aa05ac08f177e28545de869b165631a466588bf00ba31940278c2b15ee25845418c7919fa1b3c60c85151bce02d42e040c98c4a286205ac7770d7102460238311189613ac0948b2b177a013c71f82ab0a0a01540bd8021191603e44098af90aba2d84377408f809e38fc50a805d18ca011c5cb8933001e30644b084eb18961bcc63c8a830b5e30ac0c28279054e379c09b87a30a4a0e9c3cd8603143214545b384b10a0a16ec276405b8122375c50c403d807a0a1c023403d807a38140fb8d17062d00f60fb8b4d0bb600f41078c6519460de44c980470dc635fc4ba8b3d049234ac41c84f3008230646c88749067226e452d8ca514fe37dc36b805b1882047c1b484471202151441786871b7235ec69f82d91a2e2d7c3128c09106a2fa42f48cf903e60854600831480b70de44c9803d0dc62cf46bf883912ea13cc02380411bee34ac3a48ca3041e319460c83391372296c6528a7f03ee09246c88b4d0bb61b5c0478379132600f405a8b3d12ea13cc023804106de016c4b4408f974e1a1c19f8d7b05b2111c480882f1b7234fc68b8b5f0c4a302441a8be9011e17a467c85f703e60c544ae8c0115ca085202dc5e310aa016c30940b583ee160c312405b816a02dc0d8403d932632541078df703ee011c38082491b22176c6328ca30dd2306419c89b906f21dac5d5830302e20ac41a387b918f2258437b86ff070e00dc6958a4d00b6083c651837918ca1ba460c80470e021dac5d58303068e0ac46958a4d1bee07dc1248d910dee1bfc1c386010b062d3419c89b902e21ee401b8c79196a297c37084470b3616941498c2b19fa313421484a903da00f40fb8249019100f669f8cb708c60c3c0728e35086e36640998515007a189a099c6d71bee07dc1248d910bb635ec18386af026607fc703845d05ea0e0a02dcdb903ea1b5c69f8a0118fe07b40728b3f169204cc0ff8e0706320bd43748047008207dc5a6820f0a8a145426a823d00b600f45bd82bf09fe0ebc5da43199af616c418c8d9919fa2ce46158dd501fd0e0e5fe8ca886f307dc1c183790dfe2d341c38a8a86f30de42748d7e870707dc0c6819b157d0de668b81f680b7011c286805b1a290dc66be8a191c990d1e63c8ad483ef071402381f718a9071633e81c483ef0d1c0238a19089e0ab40fb808982fe060c16a873301110d1e58c804714320ab40fb832182fe060c0098424855b1c0413ec8391afd07de10780470343113c3808287011a068458f403d841e023400b803d03420b641e38c6080bf017c0fb41c580be09f402f81c503ef38ac71681f684fb286468b881906e20de40fbcc4b0639071602f820f009e110c1c086fb061e264c6e88c4b074a349c7028b5f038a183450d41c5991620d413e81f71032214c21940c19aa2013a02fc0c1038a017c1568b5f06421452156c0c1008e0714020805f089e135410786fb03ee2c7c6bf8b5f106a09f442982ac8643011c020844f09aa1bec4c98b1f074a0ab415f84bb090d0ab61078ad90286023422782870082122416a82ac80bf030402f431796be20d42b941c581821bec23440c19ba20c5c00f801d002e0c440e28d171c7e132450c804f086615a42b58487018215fc09788d6838b083c18b8321041e07141438317010e08bc10386031abe0d1c1b88b59181d0c8650c808b0642013c5ab8603045e2652190c20f06222b1c190885316cd0ab61568a14864308bc04583ab076e26d450a4317864238fc18b8a19199d0c5e1908d510642)) (q (ReplayFast.packedGroup 6 0x196032824f049a011a032cb3100ca1a8c12d811090af050c1c3485393222122425c01f002e0a842f246b38e5e1aca404c6f10f6e1a9c3d446239b4a39946c883f31b3a0bd46d88e070c451a9e3ae875b056d036e6fb8dfb1c222024306854d145216442ff80db152118963538a748b2f18942cb48438a6620fe41f806d040609e241fc20904f120c64348828905b15fc414c3851431209e41a830890471544543855690431c0c4b6481f96160adc41a88e890371d34330866287bb26441ee48198cee19343a6880a901f0e1450c88690e0d1c463888a188d871cac3618724901b20d443788ea901721cc33085cc87230e44584426984de29441344805917e25420f4c0d5100907960f281e91449201605287269007112c51245e185ea17823fec0a915dd081619782048ff7195416047eb8ebe1f9e4f589c08fcb0bdc2f047db8c9e1fa415b44c9837200cc26443d594320f5452183ce8deb11b437a8a148faf02a41fb47d5815228522b9c4b1068107de50c81f70ae51e8e3d886570d191e6e3aa89cd13811e1e0478a248f07234416682c08eef28643f489c7046d1dc61128a4904411dbe15287cd015208723b4c7cd0439011e18c804702111d8e08e802b0db3181c15f411d942a045c04f810e817b080c05e82068237046c08e8a24828305040a6813c8dab00e4550466d8aca0f32311cdc10fea29d43068a690a9a37fc5148e0f0b22387c54885fe88bf286436a85d4855f1b641578ded1ac635d46ae845e8c3b1b64336459f8db218722cbcded055e165a24cc6d90b3d0cce24c83330c45107e24c8333083e320a306c6d90c19120636c84808c031b64300474982b204f23a1c15b04491cf60ca819705651ce64bd897f144d1cce16088bf0fee253a396ca1508d6043c18c80a500a20aca38bc5d5157a120a388c8ff142d1c362be85548e1723fc33d88ea8dfb244c47a46f5845e08b428386eb89620ba41b243038a9a17fc51642bb85760c0c4a846e9818e060c36e46e7830a288a372c6c30e721c92371c9b3129500d60c1803480eb023c03a83f68cd3031c33442eb85d61b7e20085e08dbb014401ac0350e3d1b5654f82368d7720044aa46b980721c7a22fcd731b16367422f46b38e560b022dbcdfb1c150af650a80a90211083e2db891c83ef083c0fb8482825f04bc15e46858d9e264c198851e88bf1f8c40887e51b821fac22f86848d5b285415381088d4f36c46e0469f858a0aca178c2f10e511a264c983308d0b1fd46f9866d1bfe19be7078e1e883b107415f466d8c1a1e0c2a685ff12e119ae4cb83008cd309fc16146678ca21732331c64d0b99192e2b285508c8b28643f889d70bd113d627a84e08c7b1b6c4a08d368c7715f423f46398162080a0c0c181056517662ee88bf0c2a176231bc29f04e5055e0a181570279169e37585a68c5f28643f8862e8c6b1aec16042f385e61ca2319c48d09160aca318c0a700f518be50c88fb0bd118a66fc8e0c8c4f37e470445979bde37342cb46259b5236ea311c41f18f90a6e2b1855f0535187e23689188b6f1f5433345b3923618ba24ac9f91009057e2db815e88b316cc22c4481892a120230ec7870901180624a86008c1b1e1c30046039c263892240ce5b0901180672c84808b93395c2e445ff9caa17222cfce290b3e39043428e368b3f167c72545978b2e1a246ec45978b2e37921d3c579074d17e62be83a68b7336946d385150b7115ce162864b0c89020650c88c30ae501ee162808100f50b3e16582ce8beb0b1406187708ad70b142b545a78592169a2f8c2c5014e01ea26ac67509a911a616284688bdf12ac257821c873f0e7c1d544c38592130a2f3c6830ea60cfa2f0c3fb14960fd22ecc68f153e1a52086c10d02210bf617e89fa8bab221450c45d38156284c331417385b605ca15ec2df05790c061808a0a897b369425e8da68ba31ec432b86908b9f23144668a268903120473145c9890239822e3c98b12e911c628484f91449042e15284710215000e47580030bd116ee6a988571aa916e64638a268a570e6429583f08b5f0e8c2ad45ad81ba16ac13945a5861e119c28345a387c623ba2cdc8b51162289a2ccc85d10c210922c6c22b0449162e4fe861e8b130614135445d9326117220ec41d117228622c3c86710c60ada2bfc8ed159e23a2240ce5f0ace397218fc8a509010b3e176831f059d15ce3f7888a8ad721b432786448ab3117415b423d9102286211cc71d047a1c8211ac225043a028415f8239046a28922a2c5810c2614960a985e68a2b36946d38407119e2862283c4b1057e012c290429b944a0a6c11582228a0b124424782b2861711b41b240b585ba030405a830a8a0728644438ac1111113b6135827314e61ea2274c4cd07e61762273c4b106c5137e1028a41041106de38681b714ce06c226ec57d0ab51356327868c899302dc15f44c78d960ada25ec8c1117a0b02230c461144912ee4a68ac312a112de1c2855289530e142aa410d942a29240864487950a155a240c87111dd11fe2b2855488f721e443b82b688f3087c160447593ba279451343d387a62862234c87d0ec619dc322426d84f609b222ec6cb0e3910a62d4819504d110962bd854e87c723f447b8a2687470e841d182b287a7001c44384c6878f15ec051821c876f27644e68556875f0e642ad43ab8afa) (ReplayFast.packedGroup 6 0x2d4c0478091004636945de82b30fbe30ec1648b3f0d161f6c3fa88951b220ec24ecc4d3099e314223ec04316a50ec62da8e530d2e0fbc5038c211b1636746d88b4915ea383c70f80db08fa386c7058dfb166e36b46cc8d851af615945fd855107520ec41a283690bc60de24e2c1c50d2126d630385e488bf24b422f49b38cf621da35bc6f70d921ada4d8c66111f5269615385ac9343133432a85028c8b195c3224979967e1fd24b7c32f041508fe11f82be8fef260440e89788607216418147c3834e06f425d4721982e1b1e3f783d28d271fa42f444bb917e254c25d87f70d8e0b020fac6d1185d079e1cb854e82f70644349817b03ce1c820c8c19103ea1c82361c6e50d8606e237ec9a10dfa1a423dfc7c30f7e289a4b2c4b1069601a213bc277052609ba476c8ed056d258e33b881a92930d341a784b105a6011c15288608e231fa4388494390b2244c478471f80721c7c1a7834081df03bc49449098bfe308a387c70f0d191ca6394894d05651716629896e8a9b17142a643359716171419a42af97161714157461d8b8a1872199cb8118a60cca0c3cb8118a6061a018cb810061107e6298b81083d016e51b836900b6077c309464592121912181c82f060523b6366894a898f131c56248c58b3a2cb237ec45106790e2e4f98b6e860723fc33e86fc81b717143008302819f17146fb878f1b662d2457a88c501b500b613388ed12c6098c476802d0e92098c128802d15c2099c06788ed071626b44328835106e14fc4e389c1107217b41cc871705b225244a149638b0228641c285650ab500b65b0826304a2099c06880cf11da0e2c4d68865106a20dc29f89c71382160441c82f5028e050c2f6839915561c5c16c82d1127613cc4c1896712ca258c02080bb15fa26c444d88ff11de11b403482bf005a26924d8c2d908bd26b61d389a982b230ba1c5c8ed04ce098c60880cf04ce23b45b0826304a20344065838b074e30324d3c02706c523b606780cb0c65053641788ec827f053409f813c934b25b441784e68d53321c35449a18d222a6c34a499f8af227dc5b743e39432216447f848283130f8c11b4181831206024cdc2a1168225124ccc2b30bda0e642f849858d5e165a4b8c5e304150f5e27f838507ad25be5c08ab5165628aa139c2a1030a09fc06385a904e51b6e2be86da81fb2e0407e8bad177a00c2254c57d095108f650c89090cae08f24b4c57d070a15942a98a8f08fd241e05383f091831d443a982b68fb7286422f87db0a0521f638186b08c7f09e42c446098d261a4454c8043051606ca2cec43d118115262d587a6833328544cc8aaf03322c5443e896d0e02241c30584f3054202a45eb8b6101ba23a41f2846d102623fc50c859d0eb209e413785fd17a613fc31f8b41028615222cec0a914320374474846d0afa0a84279859d0afa0374474846d01520a8433189c913820e143bf822307ee02e406083ff09fe00fc30481648b3b09e42b2826f04f217f41c285950b42181c1fb859d16f9182612785950b4207940da41998c16241c4cc8aaf0332066c3048a1517920a8427982cb031e066c13c827104de2d845ba8b41076611b40a18033015215262be854b0a920fc4303874905ee2eec2f241418176050447bc0390565167601f8ad10e61108647f865711190cd64cd86a5190e0cd464c87b3195e1ef4210859d14e21f746a58b3f1ac21fd46ba88f70c39158616c89430ace156a17fc56105fd1f9e43887e680c3018410e44b382b612ca4a6c06100c60fc2356c43f070210ea31bc2790c6d164650a80550d5901ee1ce80a500f515366c28d9f0fc62cfc3fa860d0a9a28a42c885ff1522387c7078af5169236c44088ba8928f1b1439a8724927f158c17f43d387a62862459c32f0d191fee29f81fc87a71fec1e947ef943222cc3f7493d813a212a493c22d02a61dc2136c2a50f9a09b2401c455100524964b48944870720bc1c14923815211941f849218d7a336248ec95d143222fc32a83d282630b9c1fd813106c50b96172872892370e1c325491983120312456c0ab05ee22b423583f09207076c0eb8a2491fb14fc4e048fb8c9e1732379cc470de62dda47bcd891c3e36747078db116922bd247aca191202120a471c5871601235e1c28831160228623a7c9e90e9e27244e048d193ee23362bc894a89eb0e140e183f889cb139427a48c9828a078c0dc48c5966e2dca461c27b0bda09aa3f7c7ef08bd23062228a24917b294c592488b89fe1022123cc8d048e323a444c9d105f9221e2d485050a9d221641b896e84271a3c109868c90db163c51389d1127921ae4128b2e8deb244c37a473f81c221aa39dc407143226dc39f873b0b71203e25d8951129a268417b835a8e2f004c43646dd872e203a062c0c50db9055e0ba81568723122c1c8465b8e2e286201ac0cf006919263a686490cb61732441c64f08d31984234488185920aca405c74d101521ee2c785dd0f7e1a4243cc4f105fd037e06e80de90ef0adc18286c90e961ada06fc0df049921b6319890c90d7038c15946b78d6e1ac23fcc95b0ff2253242dc85b0ffe2c92433c2a1071d21863fc86850581210e2d588f290171944405482988ce10ea1bcc279040d093647f837880cb2a24418824d105223bc2368533142a014403248299086050c1cc46238bb6188a126c8ff1051))))) (q (q (q (ReplayFast.packedGroup 6 0xabe386847f0ace35ec6fb85db12fe25ec19a8435057e0b9c64d42178afa394c0c1817f07321b5c69f8ca31a56381c6c88c7914b632bc5e18a711a96358460d87d9042e15f40c1817f0732095c268421788fe35ec6fb8d890bb60abc6ce8d470fc634cc59f83ef0fea32ac30e8bed1c3e16f47078c3d187e26bc57a81e3042d10d6050806915de0bdc20b845f129d0cd660c8339066e307c6398e071b221e7c71382db003a008455a85bd18de0cd44db86850f961f4c2dc43bd814e17c4303807f057d095617683f0842f2b94312406f830605fc1cc8b5d107209e42be843100de2eec4f48b9315760bdc4e083f10ace085c104406f96ba060c0bf83990afa10c40b7857d030605fc1cc8b5d04f223fc037857d077901be21a80a7136a181c5778255057e01bc2f8443596323224176853907f601a427f82bf0822140c1978657040510c60d1814512ca0d02217cd9d0fc6204459f8b490fea2bd47078e1f1522036a215c22f0bc612c40b1c2e706c501164c9804502c60d0e41286fb12d904b60968a2482c7058c218842b086a31ec2be834b12462852049c5fd0125025e64482b2808b264c64a816304f210e464e816304f205ac21584350872264c0228163086210ac21a89930e0225d42798345069615f464d404584e2011451d84ef068614441b7851d012a10ba022c16302d610ac21a8993068a011409d842f012d06664178198885f04ec0b1842e8b5b13441558a1489a326d43ea442d861e231218dcaa913de18ba163c289127d058e0b182c709a228520b1c9930c7e1bec4b6882511c220bc18d82c704f225d427981630afa16b413c842d04ba185c1a283691a9d16b63848a1482c71bec4c989750cfa0e5c47f8a150d9e1f342808ae90b5a0a5c392871d137e039402b81628c7f0b1c2618a148c5f25fc39c858f13c22542183c8fb16b10b1e50a81cd0e02264c4ba84f317e225b4412831b072e118c31788e1106a20dc18d867d0e0223fc35387cd18ba1404183846301ba1ab41cb86cf0e3a015c39282c7137e118c14288bf101e253c4fb82f7124518be2be80a90c0e248c1a58341007e179412c45cf8fea2bd4337861c8a930a844a2416392fe058a280c9ef0cd5058e16386cf01ba118c18786ad10660a1422288bf101e253c4fb82f70fca15541b18163146d13b6496823689cb02a44da44d184f22692142c6550a06087c2e782850d21130e13c85488877029415940d1872e111c068843a897f0a3422a893e88fb031c13d87088827279c3cd429d8ae2157c2ab4295853a0a544a743ed93e621845b743b18f9e0c021d7c09d057d0d6604f857d10950b3e36486b0853715c451b4277944e06e63e48a2e821b0e5c1d5410b88a2084a048c75d136101d64ef8a2680b70e5c46b403d85922d62011cb59114623ea004c4cf189600244e38023007a2d8433e863e8047134c2678023185900f64328b031576287a011c4d3099e31440048c4b1606271c26984cf0996134447f886507ca14042728835106e23bc47e853f0ff6278c2c1805b004602440774023989600244328b03106e20d429f84d3099e132c26884bf11fe0f944e387fb12d609e447e858313c6140427288ef08da02445ac82c90986051c35a81b30066008c1cc82cf0e520acc173803d12e1016e625800910ca2c0c41b88350a7e134c26784cb09a212fc4e387fb12d609e447e85830a02139451a871f09da1edc02d8c4b00122c0c41b88350a7e134c43284cf09a223fc1f289c711fa160c26589e30ff61404272809111dd016e5ac82c909860e641d78147059e158c2af803316460acc02d80a7068a01d414d8a1481df11dc5ac4091938e064c2b580ab142a03bc1c287db03ee0ac404885d281df13743fe8565053610343ed4091841e187a004c1b9001203bc62588ff099612fc26884d3099e264c31f867d181e25ac4b38837104a20d41f686a70e3e09e43e689bf0215002626584cf073e312c07784cf0c7e19f447f84cb097e13442698c0f11de20dc412846d09ca140438f8a150afa208c4b485f90152159c2b1855f05920a6c3ed8009081a225443583f301220d64086426f95521f0a077c0ef037321a426584cf075503be26884cb097e133c07781b909a6140410cc8230abe158c2b2856704f209bc13b8211043230bc2fc802316a626043f886450c5e2f9c4b741b9899e132c26884bf01de0fb45b08c4b11fe264c60787cd0df6259c41b8835137e1a9c1288a1501b2042e4118567186e133c26588230ace12fc269899312d217e4164814316b21b0c0fb82c081df132c26780ef10d20eaa077ca15099e104c26584cf01de159c41140ef9326312c50a84d1099612fc26783ed0df62d8447f88ef076209e42368c0f104a03bc41a883712ce134c28084e5186e02a42be882312d2158c2af829b001211f44358b53011e024401185f90592050c61782b70fb61b440fb84d5112a1edc1f981b906b21d0408587248827295420943b1989627643838d3f09a6133c26584d1097e288c2ed8e0707da30ac28084e5142a31e45b08c4b11fe36e46fb8c0f106e209441a88ef1a5603bc46086d7172e319458e85b50f421e2c3d283371866307c3798c71183a296c5f987ab19621ecc5e187bd14e2352c6b08c1b0fb22eb4054857d10460eac4b485670ac6157c14d8063073635ec0048d8910d6) (q (ReplayFast.packedGroup 6 0x28544c9896d0e0209e44758b6101270a84138406f8a6a2ae2013cd2b18320ce419b879f183e2c745bb8c1d18e61a946518bc10f6609e46158585008a36e447f8e071326389c41c882f1a7e1b5c3de806f09e613c427789751bee1c042ed814918f2296c2be8caf178629c46a58d6118361f6401381ab028a30f413085bd17da32ac1f78a071842026c1de40279a56306419c83370f3e307c58e8b77183a31cc3528ca317821ecc4178d3f0dae1ef40a48a5b195e2f0c5388d4b1ac2306c3ec857d106a264c03784f312ea0c1433b85db0e0237dc27784f116ba20e45af8279185616140228db911fe381c6c88e271646009c63c82c504f2328c70389931c4e007405b80bf042e21541108cab01ca02ac1f7851111f6281c28e8c21012a026c7298b99012617da013c261070a35ec6c48d9d0fc62cfc06d802706de0d8c1f383d90c460ef206dc5db1c0e1fd44c989750e0237dc7138c431b622d2457a8e0f1c3e2a4406d83bd9ca61202130cd2b18320ce419b879f183e2c745bb8c1d18e61a946518bc10f6634fc36b87bd14b632bc5e18a711a96358460d87d918561614130827906de31ec50a82a10ffa02a43d38223011e05ac5ce426196ba3644621819f0fba25e41e5414980de13cc2ed8df71a56306419c83370f3e307c5cb8b1d16ee307463986a519462f043d9882f1a7e1b5c3de8c2b0b0a01146dc8e071c4e0cd47298149028e06ac30c8c3d12b625742de864318de1aa46578bc314e2352c6b08c1b0fb2026c6108a0707de32ac2da8c970a55052603783351ca620d44c984f312ea0c1432785db0e0237dc27784f11a56306419c83370f3e307c58e8b77183a31cc3528ca317821ecc4178d3f0dae1ef45ae883916be09e46158585008a36e447f8e071b22389c5918261070a2a1c6bd83bd0a06309c3548caf178629c46a58d61183636246ce87e3167e1fd43068c250882103c61185ff1522387c7078af5169236c46d283db07b210542068149016e077c05f8a2501ca08a2130c99300de13cc4ba870104f22c8c19a8835060a19dc6fb84ef105e20e40228db911fe09840ef84d084c32d7413c8261004e0dbc1b182f716de1dfc3bd88fa84c315f43278261033e140c20b8ae28293272c62184b1134d026e6c88d8b085d01be13c806f1a56306419c83370f3e307c58e8b77183a31cc3528ca317821ecc4178d3f0dae1ef404d8a5b195e2f0c5388d4b1ac2306c3ec857d185616140228149176231da0a4c5db107220bc0b782791b7223fc7038d911c4e310c3ee8149070a35ec6c48d9d1b622d2423987f5086a12062a58c4e886b176c7038434829305bc62185db0afa2d746518e071b22067c27f8d7b1b1236746d88b4908e61fd421a89c7029232ac1f78a07184236146cc8dad166e1df47078e1f152212046128441081e308c2e484991c3610e67058df71bf50f2e6218d9109fe35ec6c48d9d1b622d2457a8e0f1c3e2a4424080db184a394c22089c7081e05246118cab0b920fbc24c8a071c3630847058d851bf6366459c414998f22fb45f985bd0cae26bc4de8503000e175a04dc839105e05bc6958c1906720cdc3cf8c1f163a2ddc60e8c730d4a328c5e087b31a7e1b5c3de8b5d106a2d7c6158585008a36e47038d911c4e05240a2809b1bee310c6bd85db066a309c72987dd167e1fd43068c250882103c61185ff1522387c7078af5169236c46ce8d89183635846a58a71178632bc3548c6f077a14c20a4c27900de06cc01c8b23029220e4417816f1a56306419c83370f3e307c58e8b77183a31cc3528ca317821ecc69f86d70f7a30ac2c280451b720cd41e58bb103be37dc2688399027a151c62743cb866a394c2ed882f1a7e20d45af8ca31c0e36447138c4308720e146bd83bd184e1aa43ee8caf178629c46a58d61183636246ce8db1169211cc3fa83ca8873310c2ed857d16ba2d7c7038d91033e13fc6bd83bd184e1aa43ee8caf178629c46a58d61183636246ce8db1169211cc3fa84388a6330f42de44d19a56306419c83370f3e307c58e8b77183a31cc3528ca317821ecc69f86d70f7a30ac2c2801d00422ad42de8c6f0d5232bc5e18a711a96358460d87d905b616d4298857d0c7605ac2ca81c309a114c66bd8d891b2236743f18b971856394c2ed8e071c4e2cfc2a687f5184210e45038b4907de36c46558da51b4e325c46586430a572eb420f44d18ffa285221cc5db1c0e389c21ace53079718346128441081e308c2ff83ca877b23fc6368c6f18ca16f432b887713ae1d3461f867703ee001c3a0433593d22aec157c9c71381026e0a1814502de264c1c284ff055e0fec1fb82ed05ce0d2c15f8341013623da157c6cf133e27dc17b895107f2257c123809f142909862b284ff07f60fdc17380ab057e23ec3a68b10848f0afc2588528842f00740108247156a325c2de8c6f190101fe03f872680df01bc729818302fe0e644c9870112ea20e4417816f1a56306419c83370f3e307c58e8b77183a31cc3528ca317821ecc69f86d70f7a2d7441a8b5f185616140228db911fe389c2da857d0862085c36782af0afa060c0bf839904c20cd4367857d030605fc1cc8279045a0ef4130818302fe0e642b385310aca322458c80a70be214ac19782f70bd22f421dec20910ee0b1433b874d0cc62c640558254866b0ef458c82ed1935) (ReplayFast.packedGroup 6 0x342105c2a10789079e5cb8c19041616f416e85c483970e64644419f938a1a320a0c56f0aa503962f68374818b15e40f340a185b60afa013c993004e325201cc1bf1122310a013c0270a1600e204bc593088a0b1a01cc993004e028437d896d00722d7417a88390af2060c0bf81cb018900e64c980270442028437d896d007220e404b8835106e1a9c3e6882f05ea20e437d8579132609e433e88ff16ba03941c2823507320b245ac8141142903961f88069015623ec15b86c90e3a1c9402b88c909cd025e4d4816f05ea15e413c8b5d0396086c0cf8097003e09742a240399326009c11080a10df625b425188390af200e44178837106a20e437d89930f9a1a9c12186c910fa1c74392814700ae05bc24684a10af209e436a88c907322d7403480e48487122c2468b59058a0acc11ac175012d00e6472848b091a12842bc827916ba072c1598039068202ec258422189e602845ff40b7816e0cf20dbc1e3036d086e31989a9035508661828974814302844c9820d042316ac648420d905e23fc4758a1516c20a845ea420b972e30642de8c29135e190a0d5c50d018905e61ce81aa828305bc2bc82f5058a193c2818179073605040ce819f0a0e30bc208849b048d067604f841707e505e617a83fb00d2243420881410a0d04be2b284b6814f038c04b40a1804e12ac5ae82f513260284380818302fe25b41cc883907e2029c06240a1804e12bc2528279185e02841cb85ab061e243410540a1804e12bc2528c2f09562d7417a80a111fe04bc19a8c76825f264c4bb84f30339028601384ab095e31dc097802705ea2d7425584af094a30bc47f819d107205bc13c80a1004e0bd45ae84ab095e129461788ff033a20e42848179012e096c10c40a184e225340628011007200a40a0834108560284258420b8e7e09aa0e5c39d120d067e0628011007205042b940a1814208a20cecb5f132625b447586f7142a2d8433b8097056e0e64165843b07e105e641c8b5d05ea0e6406283f1014a2852097c027095e129461784ab132613cc2788977164220e45ac82c5018a31dc32788ff09562d7413c812f04e205d606c8a14825f142427c82f50526084410d84f507e6140c0cf840d08e103161cc8717056502de1a4833a804f009c105808793260d0a01ac06700f22bba013c993018a1c0411080c50e0200d4013804104160a1c4c9897509e612fc1a0834d010e143c0e58a6502ea05e40d88399028a10c4258856f048604bc51b4087808213cc1a0834d050e060c12b804109e60d041a6836906960cf4227881302de1c044c9819d0afa178c05b82870f9a1b3c34286e50e4a078c25882d3010e0284160820d09d20a5411a40b7816e096212bc1b102860e642be8430846b159c11b40b7971a02dc30940c5804e082c4c986fb04421bec0208287132625d427980bb068212c41a58235018a285211ac82b069a0e642be8068844320e44b6403584160994013820b0069025e189871e806b010414389930df62c7c4b684f3107220ac05d834106960d3c258834d04ce00d41cc8069142214f404b420b8416009c62b420b9326082c64a421788da0d34477881318f5082e105839d07362c6410b421f8cee238a105cb5f004e01042ca816b050e264c2be82170e02095c4b68975107220d4279816f067a0d04409844b089e04ec1a6834b06d20fec0348431057e06c405f80b703be08d45a9855f082a137c1058502842f009c62a420b8ca221da100c74d067d06fe6d28da71886105420681e4835702941f8419f8abe1054281832f0cae26520b1c14308b5052648f81318c0e178a06dc957050a22fa04ac4990b92308a022c3050ab1009e02280950e0e303c47f867d11de009c06d41278afa2854093814f0db5049e50a82ab0152184c11186a3024d036e41c846d0afa09e40bb829f02622c8c0a1816302ee28fc23688391326099c06d86b9073216b445d836f09e60d8c4ba82ed0291058e31b8a150afa2d04054839b191203b41f841498d3e209a04ac8ff008a009c13c8177053e02042be8095107209c45b088ef08da04c4591814302920e6c736414991fe09e40bb829f010215f404a883904e22d84477846d02622c8c0a18a1510fe0bb45a04131947e07640df81d5085608a405080e58962058c15f40db906e20d43538a3f08da264c133825f02ee20e435c8279106a19f450a8591008e02ac05288fb06122d644ba82c909e60acc2fd84b106c60e640768c8881030204475409591fe0f94040ca1516c20b0a013c993192a01140138707181e20e44c986fb12ea13cc0b7883511fe19f44778b5f012a1bec4ba883510722d7c47f86cf0f9a1a9c51787250e3a26fc3d680db070a039402b88350d4e25ec4bf867d11fe27bc18d8285056222fc1b08503129e18b432782f7092a2d641b8887d126e0202072c951168624b4495820081b72d7c35386fb0f9a28bc3d886cf0e3a015c3d6827908da25d447f857d0262178c06d8145057e067c050807716a9036e104820b0ace159419784830bd20ac4496831b12a1025604d857d08da025450a409b87360e742be816f1632026c0a2814307321c7c01c825d06820da4309409b87360e7458c8279070a15f436a8b230e260e6416482b70c9e135428186090f221e3410f88fb142a0a841ac861b0a361c9204ac2a109c9009e02288ff004e))) (q (q (ReplayFast.packedGroup 6 0x1aa09acac5042a186206bc6610ccd033e06b807f813201fa064cac512a627d430d409b9146033a011c09b0082008c0e381cd01021bec4c9873102cd02de0a18b228137020437d899312da020433e80b70192026a05dc21d00ce089204dc993004e305c011850f038e073404086fb11b620d441b897511c2092c4bd897f0e62010c09d81350176026a09dc9ed0761032604086fb004e264c47388db01921e8c21f8043067502de4c98027182e008c27d850f1072073c0e381d1039a020437d8835106e25d447f867d049625ec4bf88ef02de245405b85d10f6223042ee87a90e322b1205bc731008604d404d80b718f60da409d867d106e20d44f986a706ad04ee09385e305120a0c14d8224816f113405b4135899a166c3d6869d0d1d02de2b283c308922e744ca4023810219f401180810df6092c02080b7088e24044758023008220e41a0834f142a031c105410984862fb2067c8a712a503263d185d1038a032205dc24b012e0c3c0b7843f0aca0cec63d804302760dac1b48b9d024e0a2c52e82050d19026e281834d0c9e131a022c53f01cd008e040867d004e020401180bb019e28540c1817f0746098c2d586fb13260c3c41488ff087e25d45af896d049605bc37d897f12f6026c02287cf0f92166c281834d0c9e2b143658b58808b20d40bd864f16b20114365851e8137305c04d40cf81760204131825901021bec47f824b0f46010c13540c993ae1c8205dc0230b5609e40358a148137133428186c7065e19542b3837905820b742f1406b81ba1c22011c027049a22a404087070dae34fc6958c1906720cdc3cf8c1f163a2ddc60e8c730d4a30ac2c28027175a079c63786a90f561ecc3de8993181e20d441b824d019e31e45f68cb1178629c46a58d6118361f6450a82a10df6092c41c89751b721afc713825300d6098c011853f118231942da868b0d2e0fbc5038c211b161f7c72988ff0d7e026a011c8390df6092c47f8a1506f620dc41a899300460d5c0218341069e042405588fb06e901ae12980810e0e1b5c69f8d2b18320ce419b879f183e2c745bb8c1d18e61a946158585004e2eb40f38c6f0d521eac3d987bd1326303c41a8837049a033c63c8bed19622f0c5388d4b1ac2306c3ec86fb049620e44ba88ff1b721afc713806b0a7e23047298c650b6a1a2c34b83ef140e30846c587df0137026c6d88b4908e60832035c2791326009c0408c0f106a20dc12680cf10721bec125816f142a0a8447f837b12ea0d5c021834101760da41a784b1013a1a8c091807300d617441bc8223024e158c06481348137367c6c2857d013611fc6bd4253804e285415080810df6092c47f837b049a303c41b88351072264c4ba816b04ca094c13385950576010c1ab87950f22084c26a868f056e06443658b4286af23fc41b88350df6008c1ab84d506eb0adc365892f0d610d5e48a890f06971eec3d6858e80472b144a986cb00450aee09a8a7701760d3c02384b0819f1bec4f987cd0d9e2dbc353872508de218445187a90f020aec3dd87ad0f0a136a040c081019e1b8219dc99312da092c41c833c824f17f42b28b7c8103009c0678177053e102c0d184fb147e28545dc827911fe020441c80df08da05ac09380cf004e05dc14f8a151772037c4f988a516dd049e1e08126863f12c415f82e106c50bc644782f1070e140a163c65f115d098623783ec841b381c6fb85db0b9d057e477815f1085068e489882f1085057e33b8b5882bb0ccc2da8698819f264c64a8211019e009c4c989e711fe28540af8a1511fe11ac4f3854b0a8205745d082a101521b4405c8ac512960bdc4528899063e0ff447980df0cee2d640158b2109fe0d320afc3570afa0a845d089450da22d8418f894a82bb220c6668335162d033e10880cf0082285406382a10ed61c04125826a819f009c4c988ff142a0b1c6958ca318320ce419b879f183e0cec6328c710d4a2f043d98b1d16ee30746158585004e2eb40f38c6f0d5232bc5e18a710cf22e9465583ef1a6635343da8a3118361f6450a8db91ca61afc4c98e27019e009c50a88ff0676264c4f986cf199a2dbc56288a5113223bc42180df0cee20e45ac83051642092c1a689f316de22644c986cf158a09e42b2834b1256305c496888d065e1954101886103460982067cc790afa02a42da820d0d162e8442580b90d32281c25883eb16ba308465b8d8b1b0e1f7c6cf8db1169211cc06783850c8204bc059815d0a1a057c63d8497076a0ff40768492819f35ec06742c786ae15f41508ba1128a1b445b082c686af28544f98b6f114a23bc5b08548869b24ac2764135932602dc1a0813b026a144422b84590a250d2e2b289f316de09e44c980b706820f0c60b80bd12910d2641a885a8687277c39c433b942a0cec19fc5ab17e10cee4c98027142a23fc4eb833b13e6258c5b7825b114a1ffc4d988f0867715f45d086d1158a0a5421087e9125a25d41828677058f23bc15ac8a9114a252a14ac8991136252a110c5ab04410a1658c87088487090c64b426b878a0d3c1ab834084c30a94138417988d605e212dc837106a21da10fc193043d095e5de812d825604b2121c6c118f108fe4c0897484772c641354235847608fa0ffc6350c31072e0ff85d280170ad4005861e834f05fc0c181cb1631001600281a7037a1cca110c463061e) (ReplayFast.packedGroup 6 0x160c4f58556839722cc101400b91f6193c4558a990016083c0e543fd870a13fc1fe43e1854a0f12180c5a907c104ce2c18556823f04cc08f84710601107625e82cd08390fd620083f485d715e41c282ea88631bac15f442f93d60aba08dc11b0aa90abe42e82ae885b0bd423583fc86db160c466434f855601540e9434780861a5219ec8f505b20cf20c4c043068d061e0c48a188213061c08440d18b56034203cc18500f10a36285834e837b0c441b6406b851a01aa06bc85f01ad04ee4ce813a812306f4048441390ba104a215c48d0e91109e243854e81070e4c041407d818601f2191c323123101ce42f8072883b10746d2422993221fda098c13104510f4e32383d28387070c20443cd879a28621a1c9cf13a6289a116c34312a507564c98db682e708b40ea8172883b369c4e5841c884704041c743cd85aa0f32210cb9d04110f6e285805507b62e52041c0830be9107e50a846b0d4510564398b268823367c3f18b3f0fea183467789091522387c7078af51692101c6d8430b802a00441cc857d07e10986236830b147e0d8a082ca1501ba11941cb82a112460984054802b020a363a172c2d105c90b8651e835f0096014415f82e10565103e0cf8478881b0afc25882e9147901b6045806d13290266291874e80fb026403e4111942a045c088440b939235ba1f7c7c90f9e166a0c4c59b03110fae4c984fd0d96252a1ebc2d707ad0f9e2be887e87b729f41ae43d98af218cc2a940798e022c7a036ca1900f22bc403641d184fe07421e7c65711fe1a42036c07900da0f3a084cb1d0f1630cc6498c6f083e04246a443d58ea61732129c8c7194e233c12943d38cba17321e5ca190e4e0cbc47f8502878f12c453b43c389fe0f521dec5a90c950ed627586e687631cf423e43a983020e8627584e086f3193c54c437590ca0e7a1b6c4e306da1a1a1b8c6b512750dae16d8572858f27cc26682c70b850d8647f86c686af275c4c48920869f160417a84b2869b00d415f433b8d06202a0a8c15103a50ce62ec85dd0caa2a6219bc93b03e617a219ac82f10a50c062ba842285e315ec0ad821c85bf15ec3a141418abe050215dc9531552253a11ecacd04790a6e5a487ec853316ec695408f93ee234414c808e851726dc4a385b8851303544a2428384b625b2137c2a517b62512135c91513e21f4c1804111813e0442130c39704c1095e12b8bbe84c311941184259870a192a006c009001901962b1806484a70b7c51342478d9e26fc39281390581090e2b2838509b908c62be87d68457159c4e38822844b15f454b421f87520ed41fb421b8ace271c2a842198d9e0a62002c26f0009085e15580a908ca26d20dcc38508fd059e32785e882731cd439b8a2682372a342a840a3861e20a2035c56308aa21e2033c565011a081a032c55f023500363b681391326003401186fb02ce13e428480270372271c3f5857b012e019c03284a30ee22852032c023004e04e400681b9138e1fac4c986fb02ce011c50a806480cf08c4115842c80cb0c3c032857b00ce081403580dd074616bc051872703f6219a0dcc9c71326303c47f867d106e20d42ae88fd0a7e245448789dd114e23ec37d82190e721eb40dc41398272129401141398272008c02380c4842b05dc2054139804e008c023800d094a23fc33e88ef112a303c41b8579142a04bc2ab85670fb60b241d38b28808f133c0234087824a00fc0258070808f011c10a8086826f319421385b50ad9011e10a8267008e16aa048c139026e0f4a039c6750121011e10a8707004e008c60788390cfa085c023883504ca097c50a8b290b2a01cc10d40478a161bec60788390cfa264c3e6809116b209e4132825f0d921c743928057008e1484258814503c62c8a10ac00d0ed908160bf89a883a32c641384153987a1d0461f4073942a13e453d850913260f1c05181d10936054c1c78113007e01cc02f84b1057e091c63d80b50f0d074650a82c5078e028c10c8153071e044c27980730ae5073e55d87e680cb0e84486400d801a019450a824b05420104063826a80cb01943808c54834f063c0cd88bc8347062c10f41838fa6140204bc4f1012d05b63a586b682bf191450c407b818601ea06dc75b0d9a169a053c05706c1023e17b837080cf060c053400d80ca008c252800d132625b450a883904f21e9c2a480d5034d01960b6800d804612ac25784a513262854150806512da20e441a8837165200345b08677056e0b2403383350a960f1c0d1406785420e6405481ab0be2154c0fd8228801b0194125899312da20e40b78027142a0a84011850b0b2a142427c84ab095a12bc24e84a5163e019c4bf85ab11fe23bc50a8b2912da20dc41a883913e61b3c19a808f0d9e27cc2d588ff11de245450a8b2903260b144d8864f001a1de40bf8b190d0a1c940af82f101b62552047c2b70592057c44a88a50399019e3b885ef124e16340338231173a091c047886a839b0d344aa41c7876a31ea032c027142a008c25584ad095e127425280651741068e48682b282bf15941c3855280cb16ac47f87010dee1bfc0af800d0cee237c42d82b6801b23fc2d5815f08da285400681a311d620e45ac82c51036193c617827905660e4438b85030a66019445c8ab9096214a4283415d82ba0faa040c7cd13e60982011c08115da008a035c2791632)) (q (ReplayFast.packedGroup 6 0x20606f812c80e72b4c23680d901aa0acc177850d0df6000412e852500e624f427e8b1f0a0e260c168800c80e711b41ad86f508450006021803d04ce098c5b0825102aa064450c8bdb10b2285406c80d500e6072c236891301ea303c0c6819b05921c0c41c82b30102159c10d89d7041e000406687cd198a075448b82cf186200340a3802f162210c2040ca19085e0b2438188ff10b2024404087cd074e0fb20f8c2ef1729072e0c88a1917b623fc42c8b6111dd0646133803d048505560aa8a1917b61d6c5b080f482ab00f4133875f04b103d647f807316b2388a021c0f504ce00f40218b6101162f6a07acc171322010a045c82f164e0ecc43a84248087385c0218bdb011600f41028e6d00221eec3d687910f26099c5b083911432093448783a7055e042c23a408b9c2e03d40ac8e6d061a2d8412e8267007a385c5ed80f514c6056c0ac8e6d01160b6c258836f06d20b2c0968599181e285441b809d01921792045c6fb0da2022c6628a15025a0bbc51e89930b3223fc1bd852100ae04040258723071e1cac00682d10bc504b650c83908117385c0088043007a099c0458399084903d65ed8e1705b600f4133826304ba2d844d480f504c600f40218e17135204b44e38a19072239b2096c87103fa022a07ac4250af6018c41884270a1a286447f8c0f1cda2854406837b106e0bbc37d80f509620274064821c81eb2e54290899300ae04043b4823881931a9c662408b8f321d943b38b591afd02062fc8154808700f4133826300860c441d04043932613f460b403d942a020401e8bdb008613ec287819103e2084c04585cb09621e4c2658993044e03242b284c102f639c4133826316c209440e5845110f231ec41c802506aa0d444bb80b102c608241018ce5107602d41978695120604b407a41cb810200f45ed80430e0a1c0c5858b2709f6143c0c881f10426022c2e584b1044e03242b28b6104a2388c477883904c231ec076844d08922d04058842081eb106417c4043807a132c4c9822703e2084c260808b02f606445ed85cb0102098c5b0824b12da22ec41c82bf096228fc5568cbf142a08cc50a8bdb0b9600f4265899312da20e40f8824b0322084c0458cbd096229dc0218263019205ec04088bb057e2ab44098a3f01ea15947388b6104a211b4487891504c20c7c17b8b41045a02c40e5423395f221cc235844a81eb00f42858080807b28545ed80f510de21cc184822703e2084c260808b0322172c5b080d90a0a34b4258824918f628f440980ed1c4600f45a0422783e2084c045817b010203ac16b883b02c639b207ac1f104261304045819117b6172c040826316c212c407a8249142903d611982d7044e0afc07a423399c608ca124c83901b21414702423395f231ea109c0c903e215940bd819117b602045b08251049a23fc42c8e231072084c064825101d60f2431c8e6c8427003470c8ce283e32f6c0bd808116c2286447f8859142a388c06c80d50c661414109802301d607c2109cbdb16c2286447f8e23142a0e0c41c808100aa0934236835b01da07c673682c901662d6403986da82f7260c0bd408b81921594128808b16222ccc0588d69142a03641c34191810209441318e3902f7285406c80d50a0a2ffa0bac3091a59054e50c808d0aca0f32085c98d12f625d2040c455019237dc5b0825117b61a0408582c51ce2020428281748217264c37d810b0f2a285406c80d5049214140cd86cb1ad60c744ba410b8df62dfc4c9826316c2094450a80c701b20354124818d03360b24365845d168200943928ac501d6123c0f888bf12ea34b405382d309e6260c497862b119235ac2c584b10f2206240858c7a810331943d08c2b07d231c435286fb16fe34ac3c58c331b0626ec67984150dae34fc3de88731b72264c4ba8983183216145d681e719ee31245388d4b1ac233b422286fb132625d44c18c1909e625b441c8e27172e16d44398b7f1a56305c70385db185631945fd8565024e365470c82dd05ae0d0455686430086114457c808107a61e4410940818582054c0408d4918f234cc2298d13196e104448a890f0df6264c4ba8b7f02f61d9c6b787c9087505ee37d899312ea13cc4b68839032205ec21a832f0f5a0d2c11682070e722284447823305f910466758d870821111650c824d11fe193c44a85028823394c208443b93861ce217ec9c305f90c764978ac484931bec4c98b5912da1412116c7ad069608b2064c0c90ea21d4c113831c845b08b44ba42278922123c73640ef8d7a1c52064c7b116c211540648ad3142a031c06c80d50a0a3814469845701dd032637d84551a1e11145ed825d16c2285406c80d50a0a116c68782490da21f343e78b5f132611dc5ff881f161625fc33188ef0bba02ac30d88f90192089c2c18739112e274421d445b8f9e264c5ff8ac512fe177222bc64d0cc60f4c0cf88a7114622fc5534455891a122c73644458df62f6c5b08455142a035406c8505018e11143d8826304a2343c3e487cf16be381423b8bff16b22c2c279897f12f6193447783470d2a23e416c845719c911665858b2688af051c43643338666351222aca15018e035406c85050f622d8470288d30d221934077444b905e2d6418f8880888b135c220c8391c0910ee3c482fc886b0d142288434868f0d1c37e44358682010c343868e841f) (ReplayFast.packedGroup 6 0x1f3419888511a221b5c0168a150d9e264c37d87cd0e4a09441318dd11a4e232461586811832161469f8d2b07d207043c58c331b0631cc3528c65137633cc3de8331175a26fc7298df70002364413380d9018e037406a81e71b72141467b8e2712da042c5ff8b5f189220d44bf80a714e218b46a584951ac2023c67681b9143235ec6748d9d0fc62cfc1068b491b622b9414589ef08dd02c650a815503ea02cc5a0407782f638ec0bd8001142a036406a850500aa02c4026846d04c609444c986fb1c5e34446018d9b007a0f0415f809f16aa2cc403b852d0a6e0fda058c08b1429016e2be805a81170004039c1f500e5016e1c2861080b31eb43dd8a26805b00b40768e6d092202c4059802d05ce0bdc01283ac805b150c000804d098900961338025005200b41338001004a00a416582f5009a11b44c984fd09f2142471886fb0a5e0c344b6810b11a6237441b85810a7e12945558a19138e009c1cd855b13820b641fd8563062a022a016c02d142a03740c18106805b016c2c08001004a00b417a804d08da2f6c18680150022004c017835b00b204040fc408b84a608da02dc58104ce0004012801305ea0134236826304a20e6c2458069051a257c4c986fb1b36356469184311c721582014c0150022122c1d3402584c6013413384550ce211541318267004a341c012804d0729009622a802505ea0134236826304a209744c986fb0a5e25d42798a1501522d0406a802916522c6409f82b280532bfc3e88987143216041fe4025809a11b40008029090a129401288451c0900a61318b6104ce15e42a7805b10721b74026846d005213f40458e6c80530bd41ad80291359022e2bc854f1062022c4118567143223fc02d82c916b2193c2f482d9106e264c29781f283fb0a042ca84f105fd055e246815683f30acc1cc825483eb11ac05482ed0615045e08b809f022907ce2c3800c81432cac09480a10c8503de07b83f483b323fc33b8378825b008400d812c83ab279c42e89c083a7286442c8236839723fc4a141c790720eec0e341b59c4623bc4398b58804b0bd42bc894d004906464378304831b0e141ec418381b203543194025891a18cc012802906b5013650a8b610002037406c8183009a0bdc1f34183870a0e6450c82c9032104ce41d81628207159471d8e330ce50136026800104ce098c5b082510206285406e80d901aa14143198ab102661b44059802516820e6407580ed132614bc1b681b9143215fc0c881930e06349c2358bb102de0fc40348101089504ce0aa899316be381441a899f0d9e060c09982bb01921a9c43e87ad037224c40c68a18832315fc47f8837031b161c47741558afa2e8209ec8bf057504d64c8882f12ed04ce4c98bff125e0aea096c4ff05ae2d1a081c04d02061b443678a151742150a081c993009a000412e8a1501b2035405486331ced03361e08d27099101360668103132609745b0804d10922f6c41a88370a7e285448b84f70afa39ca026ca150afa013408180a901ba39c40668bbb132609745b080b91ace252c4a789e31c061bec4c98d2700020a42081c26716c20eac1cb838514320e2459d40cd819a2852073c8f911dd033600082f504ce2d8406e80d908d6039c41b8c0b143223fc4778865019a161a073c8e907122f82066c2c9074d02764ae86c5129d022e2bc842680e708945a0404d809a2f6c7348a190002285406c80d508d602a42be8e6a809b099c12c8a1917b62d8459d825906ea2862021c04d03b2074a01ec03f03b206d2000ca15000201cc021815b007a099c131825d16c20374045850b00aa0d3c2c0821d0ee2027408180bf09620d74174883a808700f41338243143223fc42c804317b62864327803d04ce303c50a8835106e2d6406c804501030b242fc404380862864039803d04ce2d8428188b511622f6c4778a15122a223c69480c7033e1e4c3d687bb045a262c26d40439432010c01e8267099a216447f86c70a06159c4e3865502662e8c160407397b628546dc8c2b07d20704340878b1866360c63986a50002296c37d807316fe34ac679899318f200f46fb826704c62d8406380d9019a16d40968c6517e6312453880811c4620e441788371a7e1b5c3de8d4b1ac233b40c88a191af61afc42c80df01ce33a43ef8bad1ca62cfc693813d122a21643db8983048a0ce404d8135060d04f660c858503ce1a2c6028d331a2636146cf8db11692083471384e111522254452822b07d61f6a040c8ff010104b64c986fb0f62102c23b8d0f0f921f3c0aa8993106e2d64585864d07a6198c055812d11fe24c450c8ac512361b445ad81f90279055671188ff1262286456281f5123504b6477819f117e026a066c12d12260332096c791018e36e461583e903821a043c58c331b0631cc352800114b61bec0398b7f1a5633cc63c803d1bee099c1318b611a7e1b5c3de85b5019a24545698bad048628646bd86bf11fe303c613880d106e230429f8c6517e6394c6248a711a96358467487df167e28640968983048a0ce430c81f30e1d04b641c8d7b143230ac60c858503ce1a2c6028d331a2636146cf8db116920834713896709d6138400682d904560cda066c03d04ce037c040ca19048501ce50a803d04ce098c5b080dd011626a406a80d90566020406c80d50566143401e80cd0b0201ca066caab1431)))) (q (q (ReplayFast.packedGroup 6 0x814159407f84f201fc61c8b10832309e455c80bd010a2c6208dc99704d50456482897f0e3504062bd846b05ea02a40b083fc8087056c285804281bb190408a400b8d92002a067c5a90b56105459381910c09028e1c98100812f28644eb8692805b0374187809709862514594817f052e0aa41d180a3023610f42af8a370b3a11c451e84ef05de0ba401680cf0b4a12d40f082fa82af286442c88ff138e220c3f381cf0ec223cc38582b7034e1f6a07ac27910b223fc0ab82510dde0dec4758b41107207c2062c48d0c660e6405240298af203142a78029074e0e7458c82c901ea0592052ca1910b203540524339906a28641068cd5112a093218dc53b085d083641b8a1911fe2d64327820c85770aec50c4305890a0c6a052c0a5060a22e41e543379432275c431871086672ca40d543318a962f8210dcbe102f211ac258821b0731072e06e8b61105e072a13bc2a10af602a421680d915fe0e6202cc6fb00b209da0bdc17b086503be3e080ee843b005c10e431f85d20f6a18ec33d0ba9083e17a819d0962083c15f431b86220ed2077c72f0c2a03ba18bc95d13221aea06cc0d914290b0e1c284051aca027c1fc82f7133d03b607685b90f961c92128cb610cfa0b0a04cc16d013105ce6c88250829f053c0b943158ca61a6c348430b956a0572184c46b02c21842183cb6112490c162bc80a5085906e640e81b885ff375c5a442fd893e16a20b9c14502e50be613c80010e110bce452889d11dd007600e802102a10b8e17a8b5d06c9038e0ad829f0af602ea029c177061e014c07186b885a70dbc6de41f3942a0a9c06a81f28437143416940d981b2086a169c0510a410b3e09b8cb68467037411942cb854a07ea10ec2a1003a007c49e8a6304390b065d5867e857b04a42f142bb93420b02142c27905090abe587819884c737f4131424982fa092451089328533176c40340e5891e1244072429188d602a4040428d942a086433441fd896207f405c41d5939a2e640ea428b8832106c51241519076054415f4281845a33ba133c6271c39098e3be8e1084c3394c306425d9ca61802116ce531211040e4c18102823f08b450c40f98736047a079c0f901e5063e0c9818e84b30b54244410791fe041a10cc00903dd07ce05281f283ff275c61b88bf03fd04e64c9821881db1454076813884ab123409f413982721cea129ccf905322a02128ca191afa101c4c2424999a605f2122ca1505560af2121c755081501d618b8074847b02a42be891e84772644410423985ea11ac1ed4233871a10fc051422d811a19b2115c2a50f9a088a113c46d12261f5430341fb80ae07ea082c3f3150e0fe2074ca15020a0a8423280e880ff035403f421d875e2e0a0d3c88f034d086e50a80510789084e5a0802a841f012c1b3420d9432161c28142098b0615ec4a941fd8ae215dc51b41fb80aa1c720bcc57905ea05e20fbc9ab14b507ce02a83b882bf057c50c41c191aa1aac510415f8fe2275c11e815e82070e14081410982120cca08fc013038103ce079811e831f066c6b54023803a008a0bac18f02e9079e22681fc825b0b9c09640d78e9a035a0efc27f0b11060e235818281eb19f407a41bf837e077c0f08ca8838318cc17941b993221e720c6c08d0aca2b6a01dcad9050e051415f84b90075062e4be85c68037008400d418985ce04841f94183942a02a415081610ec505ee50c83811b8905d60cd847b15bd05be50c83850785059e2d483b082a7023405e408b8116286208ac5650319039e48780e6820f19f43d1410181aa1dca076cda5118e369a066c9cb1882141a058c1fb0aa9006e00d82e707f9023e2bd85f28117113c0a940818232012c08a407786022c7a01dc03b01f5018e2008121004e2862026c01b07ad00b613c823a804b063c0c5817480171d6c43e4009801228640314009942a002c5ed86fb00122d845818835106e14fc48b8001130e15f46b889931b360134236826304a2097406c80d501522e84045835903f2359c38e814300ae0332005cbdb1ba20024016804d08da00041338b610f9a1e543c68a1501b2031c06a80a9004a002c031c02d04ce090a005ca19045623fc6b88b0310ca15f441b81f90592317c2b584d503ee002c2e981890b161992012ca15018e000400480a901aa03643e6878d13261bec5ed804d08da098c128825d16c20b346938025059a11b4469857d033e05840fc805b059228643278c5e804b2c0c4248a191a86016a011c017003e2df2004c6fb005a099c04783ab0736018c0408a1900ee0b644c98d9b004600241d4402397b6020450c802d04ce0e7c3838025132615f403b87f105b20134236826304a209742978c03004634e40b78d4e811f020450c88ff00ee1fa416c8267005a208c2b3802504c601345b086cf1326366c04780090741023e4ba896d16be24b449c88dd01921a9c14787ad059e0c6c15887da8103099c016825880ef099c016808f005a099c12c804d04ce00b441185670df6264c47f8263016201345ed8267005a0944275807712ce0dd460740779046159c03b88ff05c62f9c46e8835106e1b542f4864f056e0202058c96d11ba17a43278b59059217e40088d00811f096450c4077932623fc4c1852706e234c446e8166805b0004058899316c21f3401680db122e1d74698402d809a01dc01289930df6) (q (ReplayFast.packedGroup 6 0x26ac49a84071b22328c0028249194a0dcc3dc80a105fa04246958d7d149a242c12980968143264c417816912d900165df8bbd0d36332c4c88005027a12ec05082f70b061b7a05ac3850c7501ce59f8c7f00e502660298018812f2cfc039cb1b02e901c62bc81e7070a03cc0384061825a0afa029cb5f0131010e4038d1904b900663b68d35003100c623580d51682143417682d307f9006603980bb0b56025c50a80191a7e26444008043164d0066001809700e602ec50a80191c0e00c401a8d7c8063328c5cb865918321ebc0fb8ca51a562fa436b8a15102a29fc04b81dd00a6176c6fb8073017616ac6dc800306962804603806101fa03845d68e17006101860bb829f1771010e2be889f0c79006602a81770b2a168414f850b02b6038c16f8043003205441a784b1019e0b5c17481d703b60f6c05a8460806300c471d85c080a701cc05d85ab0006102c3ab8759161e21c45ac88f308da025c50a8055048a2d644388b6100a601820cecb3f134605d65a481588177025c14f821480c32d644f38b5f0c162c5c5f787ff125a2a9a029c177053e142c2bd815b01c6010c0308175053e014c05d417591d22b7450a846d063e054205dc5ab0af60e4431980ba82bb11ac43f8353161901ce04b8a1503de01ca0accdf705f5052e6fb85db05d502561318df70bb60a6404a4129887e04a204bcd35012d04061c2857d0611025e04b8a15067e040409fc825094e19dc33d86ed0dee182c41e8bee8253204c0da41018bb637dc6518b970cb209d440a81f7194a34ac53f8097142a0cfc6dc82a1175a30646158c790006049469f86d717d204a409f8a150542000c1c880a908d62bfc1098100827f381c70b86a1140231fc1a58d7d03da2cfc3fa826119de08b47228beb1692375c6338cb70afa02a423581610036088c2e0822f061504a604b8a1516be264c4f3840b0eea1d645cc8b5912ee1ffc0ba892d12aa08243688ba0805f055423582f5020212bc017412596be34b437b8458812f328c0018a15067e037c015403f88e6025a015ca1502aa15f41c280a9054211ac0fa8309007e012c015841f01aa2d040248b19016602b4213824f0375042641780f9908e027206fcdb9142a02a4150857d1ace0e145d684071b2230ac5cb8c191b1a196413a81f7194a20544c98c79033234fc1bb86d717be11ac1f3830915de381c17b8dcb02520dbc01586e3180e05745b08aa31a1632dc2df81c71c86319c63f8dd71b320cb42398df704cd025e59c831c812b391415b8094808f16ac471403583e611ac5948225128205540f7857d01521b440fc8993056a037a001cd350005003e47f8677081e0762001c337000605b466a86cf1432275c47f89930cae00d44f9811b07c622c445a889912aa025c0074035942a11ac19b800302da33543678a1913ae23fc5948993003a16ac5af809d10ee161c3ed8839105e0b1432482010fe6011c69c8035015611ac2be81f50efe07e458c8b6f100a0bdc45682cd033a151c15f814b185d025e4ab87be806b11ac2bc80f906660954107401d942a09e43d3817f03ea266a007ca1913ae195c1f188b110b2264c08a819f10f6042436340039432275c50a89930cae0554368800307c622e400e82948007000c50a82a10afa02a4111816108d6286419b833f012e0274417883916be264c64a8db911fe2eb465181f5001e21a42c380350c0e0b2410982be801f35ec36b8d2b172e30643d7865903ee329469f8be919f2205453f8d9104ee15f42358a1913ae195c28187f3000e011c69c81eb024a16c450082bd001d04966c88d99024a36442358d39041e381c6fb8304824b33fc14d409d83462c5a04bca1505420a245948a1908d615f4054809710b20dd45e781f8812f285450c865704660a84144833f11fe140c47788950249000e50c8a15132623fc09f833f16be000c2a5809706620f9c17b809c827f286443289cd142a195c54a8483000e0cfc1578b5f000615042a58047012e1ff43c1813e812f28644328657012e075209fc54b0a82285442782a110ca2d740548161027e213c41c88351a72075428c413f9606210c5b088950da61b62001ca190542195c43289cd04660a2400181d5024b07d409241098d8a2552007c03118f2003c60381091946086461540e1853e0bc205dc30f128a038439f8b1902b21d2409f8a5f017606bc0d683c6867b2d246ed8beb05d716dc70d82ea84cf101c59c85b71b2235f40b98c5b0d5e099c58d8d0917d60bae30182eb06790d2e63f85b11c9a375c1404297880e2b5a08ac9d50229071e0e38b02812b0a5c70d809519dd0cf604a829719dd095658c825485032cfc5a48280863b32ec301826119de08b421c82ea860f31940e043059b3234345a482fb8bb60a065f5880704bb0974722828085df2bdc3e28b5085d73884697425d9c3e097215bcdfb0c510256713809484c3389c13042979c4e167a13bcc270fc1092667a86a883830704124426f8cb60c7200ec2771429006600c801c81e71684079426b8b520c12119c67d060d08163e6826e83e316ac11941698df605a207cc01101f1070600781c08207040c50c41e5807213bc65441cf8b5615fa079c2a901e5049658c816480e32ca41c882eb02f2178423582f516320acc20283ff0806095425882bf03ca012c01f807106ba049423841a79652) (ReplayFast.packedGroup 6 0x26ec6518ca502e22854108802506ee34fc2358d911326004c50c86d711fe35ec64a8b5f1a562fa467c8277003a16542d08039142a009e59481790c66009a01cc0311c0e1b5c6bd8659000631944dc8c190f5e26ec6528993192a34ac5f48cf91b2236e450c801300721c0401a89a31396310c0df81e50962021a01cce071b221b3c4c9804512a225745728038808b2c7c4bf810b1c0e3644367899313de03b401cc9a3006b2d24239815880631b3c4c98a1913d221944e3854b0a8237d44a889c107f601a457387770a75009e0fa81a6804b042450c401b93e62104428884d062e0b1a009c013004e1102009c57d0036009c50a8013047a011436d401b804e19f401a8565008e004c50a82ab132220bc4898d2d026a20041c28039004a08ec3808e3300361164094817a804f00d40098a150062285400982ab042a1b84377804716c205dc4178135004e040c711403185561be4054857d044a00c2023c013142a02a401a82ab0afa089411e86db0df2011c01a83850026285415586f90afa04d40dc84f302b9011e0188045088100c601886ee808b004c0e440398cfa004c4c8882f0dba0c0c65e8135004a08ec3808e3311c615f410b8a14806b286450a80350025009e47f8013105e0e0c1f28135039e20c4719846d0afa02a40a4401b8bbe053c4af82088027009c6e880270df6004c4c98d9b18062fec50a80391c0a20d4717801a807315f4054846b16e20a82015c9150275004e01580270cfa38145ff80390b56009c0158e0517fe19f401c8a15004e38bc50c802b1a6a381441b8835008a1bec4c98d9b10b20be40bf80128073286412688ff10b2264c1798339112a22a436581cc8027119c2be810d008e058449e801301d612c400682e08057364400186d70b6a196463289b914b631e413a89611a3e34ac0138e2f1a7e2fa46d0837314fe35ec69a8c1519a2300c6fb8059005601642d5402b9b7200ac59f8a15015215f46c8825f04ca16842ca893d02c200e44d18b4902b2381c047821a80b3009c02c857d072e03a202cc02b142a07d4023c0a90afa0024150828504460e7405881e880572ffc4bf8a1911fe1bec0858e05106a20dc33e860f10ca271c47e8e6713b6278c02c82b1041a08dc49c818e804f009c4c9879d0006264c013862100ea36542da8c6518f209d44b08ca317b219644dc8a5b1a3e34ac526802b185630646c68da106e61ee436b85db1bee08446dc8091019e25b45af8d3f142a026c37b8a01005e360463f8e071c2e2d846eb841d008e2d2471e8d7d175a1fb46d7833c8123264c013896d02d2285203ac02b1432009c42d809d042100ae4c980270f3a264c0138621014200ac03a85ab0142264c01386211946037a03ac0a10aca264c0138621194612a40cc80910aca12a4013823300ea2c0a048c09100ea36e2050c993004e286400e896d16be1bdc0238a15012b2d846c040279a6a20944178835004e20e404a8a150035026e6958003159100be0518b29072218cc0d3401b8006365413c85651c32079c150899302aa02a4235802f0afa1b4400d8223056a049c536804b09e6349c277835f06c62c840b4816b07be33540948be5173902566fb80030b6a319463c827512c2328c5ec86591372296c68f88251a56293436b882f1a7e280463f8027185630646c688391b420dcc3dc8a191af61afc0f685b106fa10dc1088db9169228545d6867f196e1e3c59c8d190296381c2bd821d124e055425884af05c5009e41c8027105e02540138074812b328c4c98003192a36e40488d9504f215f42b283851c32264c64a8a15015211ac3fe821f077631ea048c0030b6a319463c827512c22f6432c89b914b6347c6958a4d0dae34fc5008c7f16362d246d083730f7236442038e431bee10dc6158c191b1a35f42d88d991672346404a814b02e6381c65b8bdf058101d61c0857d01d1009e4178839042230ac60c8d8d000616d46328c7904ea25846518bd91af619644dc8a5b1a3e264c64a8d2b1502364450c8d3f14b236e45a4857d0dae28042d88d991b420dcc3dc8a4d19a237dc21b8a1508d605845d6867f196e1abc5fc8d19012a052c2cb80cd1c0d000e04880030f620454013867d13261bec70284770dda34440858c0316be20e441a8b59161628544608bfb0002079c59482a1058a19341ea81f1145e02ac07387cf0f92044c02c80750b1e274405080ab1126026c4448789071d02860948c8b01660b6416a8c1305662c642158aa7051e225c0508b5a81670d1c1a28123025607f2048c0030cfa009c3d88a19066e195c08388ff10b20f3c4eb81c5090602444bd80030f62045401386fb16be0fbc4608a2e814308d44444091943207fc4eb8090804f000c37d89930142000c70288ff00060864688857d0cfa1ec437d8993107220bc41b8835118200245178a15054a0f8423580a902c22fd40878d670da6015c15f83150e460b740c48d390c0e1acc4188026814328644b6803f9a221bec3d88837106a23040048a2f142a0a942358bf5020100665a4803e8007000c00c881902da096c40b409985420362001cd350006285404c80b50b4215f413c8641165211ac0f38385054202a40fa87fd014207e458c8ad1016d02861c2812f03f202cc09840739bee101c6c88e4300e5025e6fb8b2901ba381c0f88db9070a2e5c32c8c190f5e))) (q (q (ReplayFast.packedGroup 6 0x22c445a859b0f96091a017c295051e117a016c39d0c6100a650a807b004f031c15081f503a100966dc8ce706fa0a0200ec6070699006600c848f092216a426c88c2803300641c285a90755006618885a9143200742d48019032e06542fc401d808213ac0c28a5709c2051c2be837503be0edc00682d91276259c47f80d28033286418880190b52260c4eb86bd12760b640de826905460a4c2d4801912520a744014019803a28640c28385003100763f889d706ae01042758a57028e260449d401b942a031c0c18a14801f003c50a40198b5203941de4013942a026406382a1148a07d4214872d01e22662007c11105960472005c7010125002600185a9142a000c6bb82a100122f72002c2ef148d000e69a800510723814001800b000a0c3400d831300d228540f881e704f2006441c801302ee0944377800f1c462d04409816303ae076c41d828b05ae0e1420440139946285400c80450006002c0028565061a064400c80131326285413c8839192a366c37b8817175a0b14286814304060cbc23480588037001441c8019061e011a00cc019142a000c0058641070a1594002827903ce0c342868b190286003c69a8b6915722c8c00d805d064a0ca427781c2801f0aa42d0800e803706cc01983270656222a00cc00b070a2854235800304f2159432080050a1a050c10183bf0461003e0b280091789002e0028839142a0c3c4c98a19013a2d7c6cd819b11c60252002c00300163654002400b800a0b6c00580191c7619f450c88ff0026260c37887b701b625cc297818b110a161c5ac820d106a263c0ec864f001e202415c80070f8e0d0a00cc67d05b6004c4c98d350d9e38bc7028bff0df61f345af883512f626fc34487250192078c3d687450e8e16cc053400b800a002c69a8e3a8017000c6518a15143223fc6bd80051b920b6c0098b970cb231944dc8c2b04ea34d436789bb02e21b5c60c8ca504f2363400e87b90032002c4f988590d7e2eb400d8db9004a000c6328b9704ea00146e48ca3185634d460c8d8d003a35ec32c89b91376329450a800b008a34fc62d8a190d7e1b5c24f8d2b140216c41be8d0b02e21ee471e82db11fe09e400c8859003636e45a48473008e2eb459480130bb611ac19c802905ea03cc0628bfd059216546fb83990086050459c8257059e1e3a012ce0707ba2e8c69f86431a16316c09b8e3d0b7e16c41be80348037004c4f986cf132628642d5820502d226fc34482bb003600b409c400b800a286450a8279003235ec1088db9004a002a00cc0031a6a264c00989e910ca271c4e08abb12da1c040378168801736446518659000631944dc827502e226ec6528dc9185634d460c8d8d003a1ee469f8c5b04ee1b5c24f8d2b140216c46cc8d0d169211cc0138e0702b1001669a8005002619f40018b5f1c0a20d406487ad0df6264c3678a150f9a07ec6e8801918062fec5ff8e2f0aca07c4018811b005e2444562862f102624bc487800b036900c623583c105860afa002c003142a00c40028039003100c6002803100b60182034c56500da215c41f40618032000c2b2801313e60e1403684b100c20bdc17a838a80c3285423580130d9e006451e8363009610cc096895f093a0a3a02dcca3000a127c5af8a15003207c40188013008e2eb441a831b00b32e5c32c800318ca26e460c87af1376329469f8d2b17d207c46dc8c2b1b1a004c367899313e62ca436b817106ee037470387f9158a385c6fb895f0b8204b418381eb140204dc63f8297196e2cfc63382ff02b100c6002800300322854018803988d601541e082a70c822ca42b281e7042a0e142d08da31b7a0bb4159807f026500c64c98c951a5619640018c65137230643d789bb194632940028d3f17d2004c3678a1508d61b5c0b8837700320b0c0f88071096236e47038031140201cc4f48df5051e0d8c4af804b00c100c660c8c2b1b1a1ebc632801d1b96016a002ca15008a00c400c8a15007200640098199070a000c50a8b2901ba001460c8b97185636346518c65175a070404b40459a5a049438084c2807309e41288177026a20bc01c8d93020500e60bb81351c6613fc1c282308063006450a81f10211006669a8018803b2a0c0be4019942a006400986fb0d9e264c3e681fb0012082a00cca15143209e410880190dde094400e81cb01ea00c200eca19042228540018279002600640bb82a7042a36e432c8c65137230643d789bb194632940b886d711fe007450a81090471007623580251a7e0ddc07f801c8063286447f8e23106e203400989f305e60ce40c9899311d900766fb8e071b2235ec5af849f006234ac5f48cf904ee067200cc2111b722e5c32c800318ca26e460c87af1376328c6528171142a1b5c50c88ff002635ec6158d8d003a27cc35f8859175a00e40678157027e34fc1bb8d2b17d233e467380191432084400e8039008e033c50a8b29008900667038e171746170415d81c1137a280409b85b1196e0df43c78018808f216c04e40458026055c50c88ff142a11ac062857906720b241cc80a50aa60acc0d5856705ca0b6428381d3013e105c21640398026007408d8a1910b21b3c4c988ff142a05a458f810b12fe00e4009801d142a08445948157005100e656289591256247449689bf0f96061a014ca19018a00a200ec659000631944dc8c190f5e) (ReplayFast.packedGroup 5 0x2fec4c188390c15005601080031432113c15680150111008658c800314320ab419080158002000c0d0400d828a06da002c00d004200ac00a8005001900ae50c8565005600b42be87d502de0e1407b402b943202342b2838d0886002a002c6fb045220bc00280070afd00162be801f044e20c41ce839b000a0cd401540159c5e003601783691bc2005450c82e700622d741b2836300661bec42c800d05a2285403d80510566092c68a4033942a0b9c2be80a910fe0414418806280630dfc017cde1005e34e45ae402f899e134c50a847c802b113c0468565002900b64178913070605344168a1910261594046800a8053285437d89930bc615f40148019054100ae0c081a4803b01f406180850aca002c01d401580420132008c011002a0072014c7d50455009e2ca806a8017002c1e84025819600b2000c0010011007650c83870115004e50c8569040e03041e8400b8242047a003ca15000e2e24001400788ca0c3c06840059202111c1f240018442000400280071432104c005801c800f0014000801d1c0a090c01f4005800a00040038053004d001e2d48013000b00043ba840b0eb22d6400e8b5f0c162c5c5f7834905b20902000ca150002113c00286fb1326020c28b80251a6a37446cd8c03074a010413f800719163412012ca150002020c50a83850afa02644434001800a11dc50a82a1000a286437d8029005634b428b8001132600942bd896d1b362d642f3833b0156044c05c85ef02321032015c029000a002e0058a14805309ac012c01d142a001450c80250056216415089930df615f405480191ace1f243cb89d717fe042c15a802f13be168a012c005001715f4150827f13261bec00c87cd0ede002c02780ad15c22ffa00ec273142900662be80a9149e359c0fd4005800a285413f80c70542020c1388007889e2c6412c8078800b006400380051432275c651828d185628545d680c705422bdc13f801d04e221643808517004a286442c804113ae260c0d488ff02be1fbc30580ef0fe60aec41c836a804b30646c68033180d001613f8a1900521afc0038d7b0032328c1468c2b142a2eb406382a10f8a2bdc002827114b620543808ca50c0a1ee469f8c5b1bee181428b86d71a7e285415089930bb61db46cd8d2b140216c40128e070af60554527846b02c212bc02584308037031c00d4029800e009e50a801d818e15f415080a902c211ac013822301020e7400e401b85420a42005ca150afa02641cc801a800f28540638a190052216400c828d0236275c020827f1326002c58f8d27021625fc141896d0ca2035c41c88d904de001c45b8030806726bc4de83608063)) (q (ReplayFast.packedGroup 4 0x2c00388590002000c180867d00820a1c275824d181e004c22780050bd5004e4c9800b056a1b2c00b4011800228640088012802f22541064013889e004a00ac003002a0c02007c26b0005003600685a9000500366e88279142a1e9c380898100ed002e0018009142a01ec0fa8166800b15940a94003942a002c150800d0df6264c001857d0152006c2f280050f2e0062006c00d001602a42be82a10006006c2f282e702c224f4235802504f6031c13887011326325458f896d09e6010441c801703a100360018e2f04f60a8406382710e021812005ca150016000c0638d8108d6000c0638d3504f6264c0068d271b360a9c71d805502ee00f41e08117057d002e005882f000e03e2006c27d0c0a264c11f8003163e01042798d350d9e000468a827b142a01ec23580c70dd20acc00782ed002e051400681b10e4a1c8c0f080bf054a09b402b84df0b42019418c401789620d8c1a0804b05a20afa00ac017003e00a2005c49f0015004e50c818d070e0074159400b800228642b28003050e023405e8003000228642b28287004628641c2800314321594046844f00160afc0008a19002a000c0088565011a113c1e882870026008450c8993074900860008003050e019c0c6808d089e010446180270bda168407d80af0092017c51284ef0e62) (ReplayFast.packedGroup 0 0x32854004800306460044007800d002a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 27, ReplayFast.get4 done.1 0] = [0x40008a4080000000000800060000000000400100080a00008a4200000000000, 0x40008a4080000000000800060000000000800100080a00008a4200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008a4080000000000800060000000000400100080a00008a4200000000000, 0x40008a4080000000000800060000000000800100080a00008a4200000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 27
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080000000000800060000000000400100080a00008a4200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a4080000000000800060000000000400100080a00008a4200000000000 (by simp)
  refine peel_all [45, 50, 53, 55, 59, 77, 79, 87, 100, 114, 157, 158, 175, 219, 226, 229, 231, 235, 250] 0x40008a4080000000000800060000000000400100080a00008a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080000000000800060000000000800100080a00008a4200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a4080000000000800060000000000800100080a00008a4200000000000 (by simp)
  refine peel_all [45, 50, 53, 55, 59, 77, 79, 87, 100, 115, 157, 158, 175, 219, 226, 229, 231, 235, 250] 0x40008a4080000000000800060000000000800100080a00008a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 (by simp only [e0, iff_true, iff_false])
