import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da3345686d)) (.fork (leaf 0x15629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d454839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43b869) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11a804)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3346588d)) (.fork (leaf 0xf21a432829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1ea3946a8c5)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c436831) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1131ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x72064)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e27c4781f) (leaf 0x126645274))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbcd722e2)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xea1541a815)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635469893)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x17e2ec578ab)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de37c6788f)) (.fork (leaf 0xde1ac2782f) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x116a2b)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x20238460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xb7d68236)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746689d)) (.fork (leaf 0x11518f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x1822c4578ad) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ea3cc728e3)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1111e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1181ed)) (.fork (leaf 0x15a2a4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2b44688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc53837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de39c578a7)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c69897)) (.fork (leaf 0x102a03) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10a163) (leaf 0xb5d64234)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xde1b435863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746a89d)) (.fork (leaf 0x10d18f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61d439833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239464869)) (.fork (leaf 0x1822844f89d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11d88a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4888f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee15c1b817)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10c16f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c871) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be27c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb9d6c236)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1622a453889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16224447889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45b839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea35462855)) (.fork (leaf 0xee19c2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc54831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744d88d) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45282d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1722d44a835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394668ad)) (.fork (leaf 0x14227448821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc2d7e23c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10e1ed)) (.fork (leaf 0x1c62ac51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5689d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1e634c59873)) (.fork (leaf 0x1722c454889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1722d44c839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e434839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c456891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1141d3)) (.fork (leaf 0xf21dc39837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622b45582d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023e440879)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0x18628c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x79072)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4e899) (leaf 0x13b846))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbdd742e6)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea39452865)) (.fork (leaf 0x13e2744d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762b45588b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023846f8a1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb8d6a236)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12223c46889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1dc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb0d5a2b2)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a859)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1722d452835) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e891) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11e80c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc53837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5382f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1622bc568ab)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43685d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e478881)) (.fork (leaf 0x1e22c456831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4b88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb6d66234)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da374668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11218f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a859)) (.fork (leaf 0x15226444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14227c4e821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xbfd782ee)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21c434865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4778e9)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x128820))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1ab) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5702e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a473869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125643484))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1da1b435865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22a453889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6789f)) (.fork (leaf 0x14224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45a899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c63867)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb2d5e2ba)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3a472865)) (.fork (leaf 0x111197) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15626c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2d452895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e821) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f2fc)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc33827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x15629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2444688b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x1d22a452889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45a899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a869) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622b454831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4561234)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0x121812))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x10f1d3)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1d439863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1161ab) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec5589b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7506a)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xbd5732e4)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2744680d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4781f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11718f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc54839) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544a855)) (.fork (leaf 0xee1cc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc56891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee3cc738e3)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622b45282d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11620c05803)) (.fork (leaf 0x1722d452895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744c821) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xc157b2f4)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744888d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ee39c5b8a7)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x16625449883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be35c69857)) (.fork (leaf 0x104a07) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f478881)) (.fork (leaf 0x1622b448831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb6565234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xde1b43584b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746689d)) (.fork (leaf 0x11018f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c23646a899)) (.fork (leaf 0x19224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844f89d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xbf57723a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0x1ca2b452825) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xea1942a835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e29c4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5602c)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xba56d236)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722a453889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a224447889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c457891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de39c53867)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb255d2b8)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12222408809)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e821) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0xde19c23827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10f1ed)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19a2744688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239462865)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2dc578a7)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc78881)) (.fork (leaf 0x1822c456831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139842))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb5563234)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc548a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc33857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c718c7)) (.fork (leaf 0x1762744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c668cb)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x13224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc59833) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4e891) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11d80a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32849) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d432835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x109145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846e8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb956b236)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc4c839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc56831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb155b2b4)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e891) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11e88c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce19c23827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x112a23)) (.fork (leaf 0x17e2c45782f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17a2ec568ab)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021f42e83d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be2844f897) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11b806)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x11318f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235462855)) (.fork (leaf 0xee1cc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x16e27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da3345688d)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1101e9)) (.fork (leaf 0x1822844e899) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xc05792f0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1171a5) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d432835) (leaf 0x1288a0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1da394668c5)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1121ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1cc32863)) (.fork (leaf 0x1762cc4d83b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5d03a)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b875) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb355f2bc)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x114197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3746d85b)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14e29451883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xc3d802fe)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217222ecadd028211340c2445b95061c4a22cca671491115e56e862f0d4110f621e87bc88ab0d441a682ac88a7285450b8187830e2b72222c0091546284453c8ac4887b1cf421cc73b0841109e42c8ba510b910965728a4f175a292a211c96b12da0aaa210c86710c20aba20fcadf03a208ba20ec3a908f5105646b88d9055d104e317896d0c0d1046259847088171f744e9899c880f220c44382aa85e711c4174c2f505e60aa216fc2e305be0aa2173c2e905ce0aa21fccf751f090cc61988dd287ef0cc46e843f58662373a1f9c3311b990fc61988dca85ef0bdc67543ef85ee33a21f6c2f719cd0fae17b8ce487cf0bdc6714301860233721f2c30119b50f8e1808cd887c30c0466b43df86023352184c309197d0f761848cbc87af0c2465d43d1861232e21e7c309196d0ede0058cae876b0ce462d43ad867231621d5c33918ad0e9619c8c5487470c4c61c431d863a30a21d0c31d184d0c7e18f8c1a86b70c7c60c430b98160d6c1858bfc873f0d6c5fc439995b2149a14fcad7053d0a565698294871329fc3f889c0870b2b743558b730d510e0e17782a887031f6c4e9899e86fb1f6c4e9880886d30acc2b0888d0aa90d7e6f287f31bcd0cc66e380011b910c6639087230e4a1c9c157887b10fa2bc20c2c18515b90096077802501e90c56032805e861f30c40388c32861332cc15a8cb48603334431a8cd285ef337c15d8ce0816f169c05b8ade8287327c64e8b2318e903860708c888017002c64c8c8905ca002c19983391932050c6258c5b18da002c19c83131932050c64d8c81190631d46348c5906be3122172cc5f164231820a1cc8918822c5c621400b86d2050c19c8c5d0666313c1988c3f063a30bc18082f706120c3c18a82e500163e0c7c08bbe8017002c5e642e585ca2f6a18ac31517c90c3e1878bf286130c2460142f785ee304a180c3191841050e19c833306260c7418f8c7118e6317c6308c5b189631346208c3b1852306c1be830b06022fec5fe8bf717d6050c5f4437d9816038c602436986720ccc1898c85190e31d41ae8c6d18b631341afcc3918622c3c619435d98ea317c58e8c6086b70d6c5f382b117d10d6e1808bea8673314415b8c5286670c4c1988c3c86270ccc19c831306160c046068c0f180e2fec5fe8bf717d604c45f44339863e3072199c31d18550cc6198831f0632307a198c31d18590c7e60a8003182d0c7661182b318490c6617b831318210bde18482f718010c26187830917e10c3e18a830f17c50c5618a83191f023dfc5de431980162f2a18ac2e517b10c4e17b830b17fd0bde18482f717dd0c26187830917c10c3e18783131efe3df45dd431380162f22187c2e517ad0c2e17b830117d90bde18482f717bd0c26184830b1efa3dec5dc430b80162f1a184c2e517a90c0617b8bdd06020c247bc8f7717690c260058bc286030b945e842f785ee0c047bd8f79176d0c060058bc485ef2f4c172cad7179d002e5698bc0801300245b4800a85ab00245b3800a859f00245b2800a859b00245b1800a859700245ad800a800f00245a2800a800b001458080068577001457f8006856f001457e80068007001457d80068003000457c8002856b000457b80028567000457a8002856300045798002855f2b6456a8aec855b2b5c5698aea85572b5456c8ae885532b4c56b8ae6854f002c5648008854b2b0c005429b9582002a149cabd00150a2655c800a850f2acc0054285952a002a141ca2500150a06511800a84ff287c005427d92a6002a13dc807000d09e6402800684e3200c003425f9002001a122c7fb000d090e3fc8006846b1fd4003422d8f8e000a114c7c50005087e3e1800284371efc00142178f6e002a106c649000d082e3238006840b191400342018c86001a0fcc641000d07de31e800683cf18ec00341e58c72001a0f1c637000d076e302800283b3180c00141b18c02000a0d7c5ff000506a62c98006834f164400341a58b1e001a0d1c589000d067e2c38006833b1614003417d8b06001a0b9c5530005059e2a7800282cb153400141638a96000a0afc549000505662a1800682af150400341558a7e001a0a9c53d000d054629d8006829f14e4003414d8a6e001a0a5c535000d052627e8002828f13ec001414589ee000a0a1c4f5000504c627980028257001c2788004823f001c2778004822f001c2768004822b001c27580048227001c27480048223001c27380048213000c272800081fb000c271800081f7000c270800081ab000c26f8000819b000c26e80008193000c26d8000818f002426c800a8187130400440c18746002205ec3a1001102661588004812f0aac0024095854e0012049c2a5000902461448000811f0a1c000408d85060022045c159000902260aa8004810f054c002406982a2001202ec14b0009016e0a4800480b3051c0024057822a000202ac1130001014e04b800480a30254002404f81220012026c08f0009012e0468004809302240024047810e001201ec05b000100be02c8000805b014c002402b809e0012014c04d0009009e0258004804b01240024023808e0012010c02b0001007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x11c4572447988f22b92358c0070f791aa63548adc8d5f00043e442cd859a289a356c2cf15351346002880885ab0b5426846ab8ee22b7a353c76d15bd11164a284448af7021456c857a8a8f000c2a346a585962572351c2b50231192e15d864a8d430acc02f418983122b720adc2bb02b505c60b88ada8d1f05ac56d468d82da2b6a0b7c16f15b510c62188ae28c0f0ad4303468985aa2ada343ca4b15c91a165278ae48d07291c57246818ee62b7a332ca4d15c9135e5248ae488e711cc5724237846e2b7a119c23315bd0f5e159855487571dd456f431f8ed62b7a172c00909ad00de01b8ada81470f5c0518ca70286327464f8ca90bda32246468c79063e317c05b8c60814719941d58c8905ca1994051831f18f6318c1d28615061e0e841ad8641073e2fd45828bf685cb31d463c82e5063d028e62f80a318c119fe0d9867d84ca08e22b3ce830ace3a1233dcadf0eda2e443b8416982d22b6a1c1cae515021b941c14679816602bc15446778f0215a42e2467595ba04ec0c2467395ba04dc0c8818c8ce309bc02080ee865b0b5c22a832c8cdf0ecc154466d8012135a335c8eb11e62bc2334c43115c519063208c0887570eac64846258c4a3d22333c6251e8d19961d58c92861f0c3c61a46158c2a311232fc6a315b9195605c81bd0ca70acc17186088ca335bc3948d708c9f2b8c21d8a17074e10c2326ce8311b63a12324c5131071191e01282ac8c8b1afc0d682af0c87001415646039b5a09b46d545b79afa35bc5a08d708a0338d44348e3689ff0214040871288b716c43b543b78842180c15743ad816a08e20c5c18b15b90e8e16b837086bb2d3c1b842778af2116a136c26d04ee1ea456e426d84da2b7a19ccadf048e08c2199c1d303a20aa2189c4ff15c90c2656e86330b0d0c061588500825f04bc56d42f78c561c8c38b40f9911a222415540e181e62c5407c40dd869e0d2c577400b8c86191417b8301063a333c18483ad0746002c1898333067232bc64e8cb118be0d7406e8c61193e16dc61940dd987231340708c5f193a037462040e198b6312462c8c6f1902038464a43a3874631a41db814318f90eb61db8143075a320464b800b196119166768cf68c87342467d43dd99da33d218ec3dd0c860eac64b831d075a320a321ccad075632446448cab193e2c9464e43ab863a31fc63e835d063f0c2c632431d86160e8c635430b8756190c322831d063e19041854645861e30da321c615188d19066028045180d18fe6dc80071b7518f66f980051be918ee4088e008c733ae41cd8eb68c6f3c6c4fd8f188c4b3d142478f428c473d9416a8f66876b3db40048f6e875b0e8c63783b50c2a0ccc62543a3875a188c18783a28c471854624461f8c661e7c38d461d95ba113430d8455027206440c5461b95ba065401f81868c332b942658493148d185662080851885184e64e8c9f0bf217cc157460f9c5e390c7228e351c6e38a45aa8e208073144c56980388c1b18cc3cf84968c13019c02f460595ca298c36a8a4e8c071f6441d46018e4a1c8c21045fb90d617ea2ffc5630e0117ee43882ae8beb22442af85548bb3173c39e84c28b9f1cfc3a1842087072b945238ba9149d0bae175838288eb11d45724095867a02541a1448f94ca123c57245cd8bce0aba2dfc1b5036e0aa22deca6112be29422ddc25315b516be58881fa8b5b2b6c093819102dd1496108812703f910660db805e808b14940228adc882f105c20c82ac8b4f0f141e182a88b2f10d421f8aee8b2b21e443f82ae8b27121c1d7847a8427084c15645918bea17dc578458f93aa27444e789d3055e17bc2f88af08b1b3bf44eb8efe8b1723c447b82ae8b1323c447688f7055e1aec57845878d422b722c2cae316a610c22c1c935128a2bc2272c4b309c916062fd85fd15e1016e02d82ac8927227c249457d8a06272a2b6cadf0f421b943b8456791ce238c1574557965e06222a9c73515e115464ec89df15e1153e2638a468a9b349c69e42159ade08546b8454b8bd217ac2814549928e24622a2c56f0e31150e318853c899b29d4266449d8aae1272118c23115bd1506540862b0e261c6c2b9820d0a7914fe56e818d1662061a29eca81084614ee4e28ba5139114e679682cd1e5d14de59e82308a6b0ebc23c45339d060d4c742452d85b211d2294ca7514fa130a293ca4b1736294228ece591cd5145676182cb1d8914267a785088a230eec238450f875e11ca285cadf0b4a2aa43b844df89be3d62284c4df1ead14164e889cf15e1140e53c8a7115e113fe23c8b3b08e113f656f8233167208ba27dcadd08020fec0c444f98e461c7227bc84d108e20d227acaa514f21eac56244f38b2a1552278c48d09df06e423a44ed8dae181a275c48d08e9134e54584d289d30c9c5a4832889cf2b74228818688373bf420d8efe89cb06e423d44e390662e9c41844e191ca2bc226fcf53059e3d5226ec6331381136e3d684d489b31bbc37682aa89ab2a04269c6330e25131e44d84c6899f1dbc5cd8774899b29f457844cb8dd61ba415544c791320aaa0c6c18d15b9131638e8b990e29130e431886515e1130642b8ba710a912fe3ef8a61133512a61198ade893f108c1c4422f845e2b7a24ec89f0dd6167c2aa44978dca2a043894493913a0aaa245c6e508b5118649185a50b81117e15784210fca) (ReplayFast.packedGroup 6 0x20ea3ffcae3087616123fecae5037e1fee24684728ff318d44e047f7816a0994077415982b205542e147f58f321ec2054c0a701520aa23f2ca1708a221520e7c1cf039a1bca3ebc62b0e350a7614e88d306791f4e56d868f165205c23e5c28f069a0caa398cae509660c4a36fc4210e621b7a3e4cae5096613c23e3c1c503861bca3e2cadd142a0c22180c507060116ee2dd823f0d551f0e32c865705551f0613182388f7f0aa42df87b88f7b04843ddc13d0d45164617780a70b211ee609086a28f6f29bc3ef899c8f6b15942f285c489f318ac27c47b3855e10843f3885e8f63268c4d087db0c2e0aba12fc9a104be266a3d7c91b124214123d5c96112c60aaa3d4c7d10d5d1e9e2b787250f3b1c745c587188cdf2584337472b81561caa3cdc4b3097a1a0a3ccc9d313aa0aba3cac1bd03761bca2adc7d10ab500ce56d8195006605aa2abcadd0aae061a337c7d50ab50ec61d8866e825304a40b7479395ca12340e2847489e313c45724791839e0734154478f95ca12240e184728f1b06440ca845484b3091c12c86aa8f1304ec351478783220654156472b84c6091c11c45918102018c2c846ff84a608fc2b646fb95b6093c09081688b5316a41eb46f3858a0b1c15446e992ce25a415546df89861cac21046dd92ce1b5e3f586ae845b08b410f89c08d9b14cc74846cb9dbe3bba1f9ced31d5e0fca364ce891d351b1e72f8e788d8b397c73946c39c763942360ce111c4918ee7088e2a8c07180c31d46619aea362a322cd751b2118fe1f38d5e8c7b352c6af46379a9635921e7c3cf1a7901960328d1887e333fc68c43e180ca344a1d0ccff1a250d7e1af86f31d390d7e1af86e91d150d7e1af86df1ce90d7e1af86dd1cc10d7e1af86d71ca50d7e1af863f1c790d7e1af863d1c4d0d7e1af83a107c20fc46ee435f86be384a1d0c63707421b346d146378c4a1b2c6c646258c461b246bb462387ce1b1c6b043e787ce1b146a643e7879e1b0c69f43cf862a1b04694431580ca0f9c68a40a585660044173831480cb0f7c1e78d0080bf0acc05280650392017a2a1c6b903561912276c65712c60ad4317861109d914c607d80cd0a851276159856b093914be4a885308a57286c33044c9943614ba1cecab10a550a8e1ce82a2852f0e7414b403b899200ea185c30b0dfd0d6e1858c8d06b618dc65243df86160f7c3118c8e8a7314e431246418c821bea3c2cefb1e151dfe77c8f0a8ef73bec78447759df23c223b9ced91dd51dc676c8ee88edf3a9c1fb476d9d023a5a3b5ce7f1d2d1d5e7408e948e9b39fc74a47499cb239b239fce311c8d1cee7198e468e7338cc724473587da3872198cd9706611cbe6cc83308e5335b46c0470f9ad63602385cd6d1b051c266a28d568017002c69a4705801634ca37fcc8d07bd0c2e37f830b18cd1bfe6318c7a876b3d741da43ef9eb60ed21f2cf5d1ec10f767ad8f608147028c68e439f8146346a005c0a30016347a18ec39f1a05028e37f83dd07de0f94051831d19991bfe1cf8d068dfb0e7c68243b59ebe0ed226fcf5109bd18967a086248df73cfc31246679e7a199a37bcf3b0ccd14e678b85388c833c5429c46399e22190230acf0f0c290fde75a83f687eb3acc1fa45159d62145431c8ebc8a2b145476446f39d0e1ba673886df9cba1b7672786d79c7218fe711863d86be383a1f6cde307d90fae6f083ea87c7377c1f1463b9bb60f821afc3f10c7618f46ec835f1bd118f631e8df68c7718ec70143319b520cc21e8cda707a10e966d283a48c0736841d043f18d9a0fc431f8d9f0c0636ba31fc63f1b791b366c486cb9ae61b266ae86c79a921b1669d86c39a4a1b0668883e7879e33f21efcca306b50f3e31b86c107ce0f7c6628ca1079d1b066768cee8c6f322c311cc6318ed0c3e5fb830e87f32fd418743b587f20ed43118f6a876b0ed47b943f987f218dc3118f688c6f0ed47b845398a723cac31b8f208a7314e479a46418c823ca431b8f1e8c8314e479946158c2a3c9c31b8f1c8c2b14e479843f787ee18e476043f78a2a3b321fac3f50c723afa1fac5151d950fce1f986391d750fce28a8ec687db0fb41f9835f1be10fce31e8dfe87db18ec70543eb87d60fb41af8dee87db18f46fe43eb8c7638221f1c3e307d60d7c6f643eb8c7a37ea1f1c63b1c0d0f861f083e306be37aa1f1c63d1bf10f8631d8e0486630cc41f086031b6d0f8631f8dc487a30fdc1e886031b690f4631f8dc2874b0fd41d286031b650e9631f8dc087430fcc1d086031b610e8631f8dbe873f0e7c1f680a319920f8a1cfcced19e50d6e1ad83eb07c20f44663435b99da33c2187c3a50c2a0c3c1d0835b073e190235dcf23142e3c922c4c9690c221b74303423588420abc41c823510b510f647a8588800f001c3bc843c883308fc56d42f395ca12cc179407d856601f420c4119856a04ec08c455b8002205c3f687c88aab0acc2ad85548beb0acc031805e8b7b0ddc1d14395872a23fc1b845af856617d2292c211024e16bc292453595ca121c29a4591856610622c7c5bd15c913d64e789d10b22163a279c2b309e5002600484f486fb00141be4413856a104a35bc343169a0d12304c0ad056601fc16d81bd0c111ad62d986d906d11ace1a38b15068105b62e18b770b9105ae56d816b164e05b2267c4cf15bd11de23b8ae488e3))) (q (ReplayFast.packedGroup 6 0x110456d493b95be1e9449d412982522b6a160c80b058123b64768ae48dbb25c4572429d89760a7236cc8990db916a636c85610b51156e4b0855a93df0ae457140a5801a0292444c89d13dd1eee1df87ba8ab31b4c2ac856b07ad19be444866e9527123c517847487e31bf41f84a9184da09942d54a8f816a0dc2544ca670cc92a165418664877b0ef41df82a894fb1b6c26b4a7b8ad229ca53cc42114eb143441c4a738fbe29bc45f4a7195ca221453f88ec94cb3a8c1fa40bb81760aa252ec7990c2e267252cc6110c0d295e47d82ae816302b405882a881ef03d458480f68edf1dbc3b84a51862a0f3c2a688d31a190a563f08294949f3a34526c9a51d3e1452525c6e30dc20aaa083cc9f020e32724a8c9510c711f363d587cd0d5d292671a8b551c6d1b2636483f288ef2b942398b5908ed291e56f87970efa1aaa520cadb02e22c1c0b7468195be0c7c5bf8680947715c439b8719170e1c5a402c6d30aee2012471c59f0aba1b4c471404d83ea01340fd4a2d9ab619446b18d78945702e4379481f8c72265c40f42138422084a514c2e1112f123423d48939126225c15548e3912e15dc1eb4437886e238a2dbcd7f0b6e356c6b14a2785b212cc2c94a2592be1e644e44a2391b622bc1574a21815a287a3a0cd6f0e8235c250fc07f0d41027604d809d055128764cb8ee48f071e0c4fa868894372d1c1934a138b6a16cc1554a0f81de2c6c0784a098fe61aca503c34316960d0202dc16f0056016a502c7a10e25280e4e58b8913892806041834293ff1e042b485c093fb1b945408a5293f30214041860c93ef1fbc35749f394c6294a4f7c967102527b656e81891612062a4f5c121049e07d2409c8130f5127a650a8388805b09b438d4029805a00a434649e78cf61aac136818c84e3020c078404981e6012407741559076055413882ae93cb2a0434141ab9a42348c0d581ad05591736041833c820717942e641018202040c57749e3823a04d4351450f95ca121c28749e195ca278c1e289e10b4d278e572848d08ee11e40e182e693c30b9c3c949df8912239a190c32116ae0c8a4eec2d9091a0c8a4edc0b5016e0eaa4ecc6e90f512506495893115e1206e56f85a5155219ea35dc6bb1dee1e144a8881a927716641d548258d7624ec4a08e451cae38fc412431d87f2343c56e8adb19f6234c18e8d171a5526de35d881a8edf24ec3b743f3928224ec1f946158d76185228ac93b0a291bf61fc86fc8c0721fc30143e390fe0f8a312c3f9061e18946c843eb90fe0faa39ac87f0e6926a61fc831c80cb0c3c1fc806481470fe4051463f87f20c3c31f462387f20c3c31143e1861e0fe41f049a7861e0fe43128d8a879f0fe418783ce862b0fe4187831487bf0fe418783de82870fe4187814287cf0fe418783e71ac91c2600587088c831aec32045398d7614e231cc6bb0c711dce4a087728ee325043b843f592760fd21fbc93b1d520fda4d2c9411da9265e4a08ed68e8b16742d082aa896f24c43444273896e112c1c9827305c904fe09f86a2805705a4015816e8e831d143a082ae932b0abc3cc87e7138d0b063f682c092f3223c44882aa92eb113409e818492e32a04476ca6111d925be05080f492bb0b5c22a84e892b735bc1108d7092b32b943728a830d050e8e1bd83a289df2b9425984ee92af2a04319871a8bdb327c2f68c9c91af396c29988d692ab1e644af853a92a7257c3cc89a092a31634782494d927e2462382c141031516ae38a8b930e250c2e3d086e306150e7e405880f0555002e1fc8705073e34344a185ab00150e7e1cf800a9287234c67c49419d9e259476843f9998204bc661430f861e144c1fc493b9d5a24cc75545ab863a028a2b9c5ab0ae60f5a49bca43146e2702094c191025124b614c834d0d6523ee47d89c8925301c42b48328924f2dd42e145eb8bd217ac578492580e215a4274491b907220ec28989fb02d113ce2b984f2922f1fc44e6491595be13f613384fc91ff1fb415541e783ce197a47dc245138123e6251847d08f523d628d826715b923ce3f3837c907b108441e82ae904b39547348e7b104923c621082af0fb620ea476c95f0d0d23ae54087d68e3f15e438f48e7896211ea471c43315dd098e56f8263045d23767788f0091b735bc3998d7091af398c2a2ce771d190d6e21086010a890c2e2b9871282870c2c0a1835a91a734840cc8d2291a33a0c1ac8e848fa72b6c156878700621f4a467cadd0c52272410586a8917b020c07748bb87ba0fba43dcadd061218cc43d48b99a421afc69148b79a8e353a45acadd0c4e1aa4102871c91672b74313871b040a1aa2458c48908f522be6b787371ae1162e741858b1d091f3e38c81e70e250b063e786ae857b0b0415e82a88393071c0e482a8914706ec0de82a890b321645d1885a9103348435c8d2290ff37543f08dd690f7053c35448258eda1b343b78ea30ee20fd44124879810a0cf2435c72110d51f5e39187d690e3181c155486d84ce03ba435c72715e121a673d8e9090af0afc571483f95be099c117483d8fb620da415c5770e2520963ba8ed71036207e772881d9dea3c121b0c3610559206e320863909be1bdc1ee850907dd205639282ae84d309a45774809906a2e7441b48078e4a15c438c48058aba0f5a401c6270e461c6a400c20d03ee1c6a0aac83302aa) (q (ReplayFast.packedGroup 6 0x1e045834b658946120423a4a57817208e2467c8cf14ad2d8e057807f01dd20763ba8a1d103a26da5a9c23f037e2d4a27ecadf016a13f25afc7f306790816210820496bb143441a4b139dfa275c77f4a599cca39dc2998e8c849b093434745cf8c6229620e6c1cd162510e62e7843896b709b418f45a9855615d62ba85a88d871b0436144f3899613ca5acc0050205181e3168606907f2b7c05a883e88230bb42084b558dc62d525a7cb8b169d054e0a985c496af07043728231047e2b7a5aac57707ad2d4e13383ac8daf1f5436b48bb8a72199c45d4b5183862d125a7c115023e2d1a5a6c113022e2d1a59cc55f09e51afe3ee86608b1f1f543f686ae897b12f4259858e848b091459c46b98d721afc157413f824204fa5a5c63503192d266b782211ae12d1e3cc89cb0a761f9c31582ae968b04843514b4385da0c4a5a0c62b0a751fee57282e10ff50816404850d076d079e10281e6967f171c289816896572cac1574b3d94ee2bc22d1c5a30a0e170259dc0790f0d2b362108acc9673216c5b8885e96331b4c27948bb89be142445d4ac59dda3bc45624b118c6a14ea37bc6f70a112c1e2b48b2d02d12bee129823f0d4d2ade5888b068f0b2c643c24a5196222bec528430f956e2bec588830e86632adc58c83308d772c6435d4825956e2c6441249b7963226da361cab70d85189657d8b110c491d2655b87488a3b2adc28e406595f6019231fcafb162218fa311cafb1622188a1f0cafb07c1269e57d8b11134d0f3e57d8b11079d0c5657d831482872bec0a1454d962215321f3cb1115f60f9a384cb110e11002e588800b1a8a356226fcb1909bd142658c8508966f2adc72a4b359622350a599cb111a812cc655b8e56965f092c0c9816e965b24bc28985c096571f9c3d98b7110b511f6572847d094611e2594c745100917663f889ca8873176421c84c2902b1c8c40a4b2782461a8a592c0b7016a1aaa591c2151ab506b60d68170964335ec6a3863c957b129c25a8aa28c8b19141d24a7d95ca298c53e43d38cca2ec455e40998132022c156413587a60f54191411b826a046c3514b1d95ca222c5444b1b895e1b945724a499492388258ccf4b151a3d3258bcd690b6d08ae136822b0d552c562e28b6d0b910886110821d05592c4e0918788962334dc0e08d388dcf2b9424382e108e507060e086e715bd2c3e57282ed09662baa586cae505c2143a575cae515d611c2573c92f15cd2c2e2598aec9033287477a4817902e2064155466193a6268a16dc6610c05017e04082db00bd2c263f3885a868f0d1458c8346960f2bec56d81ab020e2942582cadf04ca02d41174b01891207ea57fc265048e027c11c427b848609ec5014afd92660dc2092c169025e267208cc12502310f7e1ef8afb98be02dc630452d896614b257cc5151c592bde24383af0a1e2cfc23c4af586f62bce050837089e312cc16c84f095db0ebc17688b095d72d7c23a4ae986060d1a2f6c3af0ee10f7e1ef81430bda3222573c50710712b86097812d13350d6656f823f15be06fc118403780f20d6201ac037006a20e22e6c4b90b992b661a880790d6d2b5e56f87810cf52b5656f86db0cf52a761d28d791b1d0d661ac86b6867f0cf45ab833e87eb235c52643d188aa24b41a1807905590e961fa83a4861f0fd4187433187ea1c2c6b483311afa1cd46c9873f07a2147428a874d1c5a1dbc72187751cae2a744db460387ea180a569c3f507a11cbe1fa872e95a30fd4198459b8b36248c48c4acf86860d041cd87f310bd1e1677683ed1dea1e144db858d1e09097e3168588841b2ab412f820d055d12ee25784bb0d091f0611f87c0959b109c47a87b288b32b944458458959704b411f88a300ce07d2564cae51552225434147778b321e043bb48b7838a0bd403f85f48a6f35f42db8651116d00b62548537005922d645a8b7b116521ce71a88731c6d2b1e76d8ee0938727045d789c2958b3c042c64ac3800a0aba560caa913f9165671a85951c6d2afe3188606957b0bc43414abb81060e4419e43f59b3a094c6cd40a387ea028c55c8d168147028c6974ab99a42348c6878b351a192ade72682f11c952ad62d0830095671ba443843698b3e0da2558c23f016a19fa232c48f08ca1a1209fc1b5077e04fa052c06f049e07d459b81f2813b02740524aad933a2e7c4d04aa3832e064c57743d78abe0f5a012c39100492a767338f051cf63bd47488a6514392a6e67d83f115b634ac69688d31a1a0e8229bcadf0a6e12a254ccadf047e228c1184a97951a12bc4e048df95021b543eb88150e351eb656e85230f591f060d987c08c9b3a34747864d1cde1b12270c8df09c1090656f8241015608c23d6cadd0f5a0c2254ac5650bca171a52ec1fb03fb2c440fe491595be02d448a499786522c44195487f89320b523b9cadf04622c7c11b477195ca122423b472994d21ab2385c7290e1635bc6b88d671682356a323c5a708e1068e2e181a30b810fe60df823887ef0bac1c880950c8d0fce1fb83f287c70fdc3b843a5874a0f8a1fac0a31a610fce4cb877287db265c773435f87ea3a24750430f87e621fc18783f906bd0fae1f5887f07da387a4d2c3eb1c3514561f58e1887eb14544d240bb9d4a0fd205cc0b90175094e1298ada8fc7044c52e47cd8fc61f324ecc0fd13b129ee4978a7a92e3) (ReplayFast.packedGroup 6 0x305c4af8a8113922c7c3cf89fd0c1a1b9454f8aa512ae13d40ce8a250a1a21ec3b18c0e982f305c5714c2f8f8e301a616cae30f8e12bc5144c2b858a2e3c37945b1928e1e843d38c288a9316c42a44c2988421ecc28c8426984f3a3405d4c25824205d40b74c23837e2ff604f8bfc984327c44e789a2983f296405d4c1d91b6184a60dc77d0b8930164d28e2c97ff146c42d46278c4e1c8c5ff42e9878a169c1748a1e96f7301456e48718f8621c238ecb7b0e3930663d5881305552f6e1f18bda9817302c5718c13085e305e3e387fa982b27ec220843b1346266c1008154982729845fa472f8e5e0aba608cbe5134d303e3a5816c8217356c6a38d0d19f631d41ef83a102162b72606cc9f0b02327246cc56511b222fa272c48d05b2139255bca8d181a2a5a085cab70c7a042a5efc51d166a2f7a606c7f30e2602141a24c0b963e2b6a500c4b31401302615587ab0c22266a58fcadf06b22c7c11b4c07891e298423b44eb837e13aa13dc27b055d30163e182ab0a421e7c18447d58faa27da601c6cf102a1c0217fc2ff060e0d0a058c23f016117661898a8d0c66270a1f7ca7f0bb10f761ee83ee977f18cc5f94b4f969e2efa5eec76f0d9a2f7240dcadf0db61e0440d4c0195be1b3c3cf83aa97b702ec5ed40b1816219f25e8c1bf047e02c45e844eb85b213aa5ffc71d16f6200a516ca2d16d52b2e497850713fd042e16d88db12b62b2c64f8c9d0c26042c0028b4892771e0449d4bfd848e2f425fdc14307412fe67168b379c862cd23a0c2ed0e8121ce56f823f017208c21d6c33307591dde36787768e8312bc23846c18ad62cdc43986c10e820b6a365c0bb07e5106e7718ef11e0e18e429c83e5076a2de430a8f011e06106c76d86ca97ef2f5473d4bf592be2b025f9ca8b0fe2270a5f8cd471a9e18dc5d74bef9cfa3a424b7ca1312dd2d5631d85010ad5180e6a3862305b62c8c3014b318b3a2d52565ccfb15b60b6c30188af0a87150c69044f39a421ae469140c981fa032427947cd80260034565409d8022004c04e472f81aa03f43e643eb8e5e0faa568cad107d51cd6397873489bf2b4439a43e589be0f921eec4df07b91d26598874897ab2cc47344b359662399a051c0a316692b4e6ca8ad2966734b4599432d86f60cb21aec5a505da0d72567c5a506b9281e5038ace8c8f191c57247dd8fba2b7a5d0cba115bd116e22d8ade96cb2d94572458f92c2163a36bc8830dad2cbe5978ada95ff072c57f43d387a62b9257bcaf715c913c62788ae48a5b14b45724b0b83722c2a58cc44113f61f7c27149d9857e2b8a3f1c1170fc525d606a89d8878f25941e3456197aa2b7a1dcc88d0ac107361dc81cc8b9f258c2e748b78aba2c62115c0b70455026e04d88b6813325d456e405380a602625c0ce631cfa3a443638b8096b70b8457a47f781de1fdc5ad496f923a2532080c10112dd2fb637185770f3e134a5f5c631140b15e45024be9891211ca4d3c4f50f32159458a407d80ce01f2301c9a70c052f9e7168e4297cb1e2c3be850497c70bb457947dd8f3e1b3c18f46259af2191220ac4150f321f7415743a58c4a0e9233fc0b50cfd1b4631886d10e2d2f860a382aa846f2b7c11f81bf046d2f7e3a68e7b0ede3a445eeca6517b73bb476d858d10392f662a68636960b2c1456f4b8394ca2e0a45dc6390c2a22ea5ebca1d1dc23bd47788f051e02120e31c8482960b072c58247dd8fd21f7426845458a8a02ea581c16f16061a3218ec31d16652a6e54d8b32966f390459b4bd58b321e845d04b7d85da2df25e9c79f0d01199e3288d788a13327c0858c9c890714e430a84df0cce0f9428483b4888718c42c442578886120c12b4bd184ce08e212bc37f04ae0b525e7c7d910c220e25b4cc9d021b04345b44bcd902a1c1c38188fa95d72a345408aea979714045b94aeb95ca0bb4575415782ae053432f4bc98a1a2d1a5e3c0850e3909163f3824513952f164e987e713952f0e57281cb15d52f06041826f141d2efe0958115023e2652579c39115e5116e3d0845a849b064c1264b9987da3bd21aec0b707220d721ccc0450731173e36885ce956f31d467d8b990a9a001455b415382a617025dec7f3067d2e5667d8adb15ba343c4698b9497772b7c0558338977338a42b5425d84ba2ede4518238976b02dc055831e975f2c8410a8d7897270e445c94bad85ae037435b48259c4214044124b4395ca12bc5a142799a1e0604686424584f209125d3cd9315a52e8e77e89d71dfd2e8636787810d552c060968b00973b34ac5994b9998ea33ec56d854d14a22204309457391462d1217ac2f51725150e2a18d228ac315842b9456b9c7e2cda2aac56b0aa92e561d0854c865b01bc19646d38386071415445738da615ca5c9c07f0679081649782049723069c45f4b8194ca3a345c0464b8c56275430b87230c952e3e33c8a1e971315346a8408f867e023c5c44b8d8f0e05aa5c4c095067a0a7e3f9829e970f1e1c0c64213812a084a5c1c3f3170329343c24b7f8a9a18f25bec391016a0d725bcc6670a112dde31e82da94832b6c11f8a4096eb2d240028a2296e739bc6b385371b262b4c28a8d631af21cec7168d8f1c860e945988e150e9220967148824964335445904b6f800a184a590cd5b145a358c5904b6b9b1e0e925b4c10f15dd2d9e03a8344960f)))) (q (q (ReplayFast.packedGroup 6 0x27da0d0ce6f14b21b3452680bb17ad066e0cd81a10559183e4b582c08b6319945d984d68b171e042d286a689ab2b944af838288e735e4569442b8e662b0c11043e98f861f721c5c9cb1716271a1bac7c31569005e00b8ae285f72a2c5f542198a2a2fe20adc21902b505ce716817284af044c30b8c02845f14342f385c282e739bc41240c38b422b2a054c7970e35005e215801680a714c44bc401780a6005c439817317ee10bc76d80a90f8e1fea054c42f110a39bc4458e99142e11342288a43169e28dc5a688910dca3c343ef85010b1a38847768adb11a6356c67d89a90146002c40882b91c1a02a43e38adb049e309404d86f2815331d44978a7901520f7c08885650e1e0fc42c58b9d1aaa359c29b87350e7e030c4478ba90f02300c3088c3f12f1030e6a38d4f16a6358c6c28d79174e2dac28a8e151c52183c2b5874917aa1d3473d876f0d9a1dd45328a1d1dea3c1431c853907ba2de430a8f011de23b845268a590d860b6c31e8b950f3e08ba054c7df11b622bc2108ae710721eac5e44053802e12241d78adb025a05cc22683e910e6113c2248a1717ee1f7c1d7881113ae2b6c0968b2f09120bec15c82c50f8e0b1c4588473151a030c521888b110a223c29889cb139225e43f9863516a20aa4054892f14f2141c3a281a313fe094c580839100fe00ac02983448153095c0548aef065b0dd41c58370861324bc6224129901a1b3c2d8401795c610ac5fb8173002e3b6c476812915ca23b444582f106122f7437d430987220b1405483a282532b6c63a83df089a2b9450b8451110a222c74c8e210fbe24bc094823f058a0b1c13380b5176d04a66c28adb11a633ec1f88b9d1ab626a40518d551ace14dc005870b174e0fac2808ae512be2d3c2c68f0d1dda1b9479b82b91022383453c8111115e2dcc6a88d4f172a351c3cf881512ad005e21787df02e61144280844d15ca257c5408a17169a2d3c5fb88ed15b610ec44582c51e1a221474c8e210dca3cdc4698d5b19f626a4051800b13de204470683091b0a005c63a892f0c260f7c53c83f1022222bc2b28b9d0e1e355426f8d670e7e14dc5d385151c5a390c3a4832d17521e04601898f0c2204a2196cd471a9e358c6bc8b6b1c2a101416d863d172a29443cf84d50ade3222094cc3d12f1005e56d824f002e04a424d832c97bb035c57940f382ee03ca476cae515022fdc37288ec900318ac4004309858e2b6c21d8309047e228c0bb8c25145608e25ddc50d0b852c765728aa916391f4e76d8e6f1cf61db45ee40178032005a00dc2c71775005e00b801b0fa52fde27e81729797390c3a44b8399120c5250cc2db0ca2180a4f1c6030c7e194416d48259c1a140470a8e430e9220923b5c50d163110167378e0d080a2d545fb876a90f32b6c21d8308880b38345aa86c317aa296473d86cd17050c2656d823f13c508be2c68eed043e1f7c4978f3909aa255c0ce8a78843f38846ad8e0d179505ce202830910f208bc3728ae505f61b84571817315ba28645bd821f085e1762184c22f03822b6c56f823f0ee508be56e8879080a2864117879f188e312457282fb0c660c240b38713151a312c571430995ba21e42028a19045e1e7c6238c4915ca0bec56e8a190f3e31241848ae30a421eac5b08a8d189710bc1894c4992be310a623c22f10f210145718add0cb2195c4bc8ae505f61e7c3198c4702ce1c4c546842f0625311e5718add0cb2195c4bc8ae505f628643e1821f085e17623ffc3af0ffd2446488890f063d2d8656e863310f61e563898b610e3508be56d879515c502b656f81d3015a08ba622c5a301f11b0e71085010d85310e5408add0c6613544ab887b16c30674400479595be08fc3ca49e3825a05ba3cacadf0f2a1dca204c8af12b6150a202c40910f2101417d84af06262d84571440990f2101456e84090f3e2914448888f147e1f0c4f1868098832d1437949e393c621e261fc7451595101643c8ae5110a102437282f115ba1e7c1c8840493c72b8c442842b13c530f6497850709c510265718adb058a0b1c2044a1f85d6287a61dc391074530e657182c5058e15cc3794c378dca1a1a1f2c8bf05ae0f9256bc39101420dc247dc74515ad21e6439887915ca1b9436e4801939223ec40082ae90f32b8c56d8adf058a02d41638a9888132b7c11f88a30ee5101620484d5080a21e24f1c60907222b6c11f82d716c20b1416386f3114604844f18b450056100c1e8410b9912042a5bbc54d14462dda61ac43b025a126c1f44c319446000c5a443e586a61ada1dac3e507692ff61998bfc98172aa42a44bbb858a2eea560c4231581301e56f87810b4a30025ffc42117fd189e3cf86cf0c4d21ce571842f09ca21ca37cc6cf0df21e72500c2ed140121ce5718c0b08560b143e3887315c61f1c603881118161134618892f05721f7c50b8a290ff62a344af89fd0dca29e42b288bf0352067c0d387190eb21d1c58a487395b62b7c439823f184930ce210841494f3257c5408b4d14f22d1a618cadb049e10ac3e38c2501361bca612cadb184a1ee25ddcadf06662eea605cae3085e302a607c3c50786303a617c1b914512da65b48c9e985b19443224c0b89ca302a55ac5211569305e3f987f11575303e56f80b906b128061c88a009817302c607837b17c5303e5718add142e2b6c6168633185e) (q (ReplayFast.packedGroup 6 0x26044e4487f887e21fa5f0c1d917c1304e1bc83731545209e1cd80a106e1105e4148421104e068a147c3a7055a105c1478c3491a312c461743619d0a23441b04c038db6298c3424bd3819a21dc3178981122d2f0e3f0883696db2db441b40278316009c0c245c38f02170c2e2850d0ac61e625dfc06d175f0d44193495992b22b92542cae5155222544acca85176225625c8c6790ca51a1e36d8a630d0d2e365728a81186d2c1e57282ed17852ba643586cf0f392b167828ef5143a299455fc5331d2104961298be5024929e6247848d0d0905b60b685c90b8601c4499832294af2a34541847093ef1f444fb4a1b93c6307416d4a0995ca1b54540842493e728544e149d78bde2daa108c6db13e504de10881368d1f2b74156878700ba27b209ccadd089a24b430d80d995ba1e1c156813913d9035e06b80d90d1d027603f809c933b1b6c15586e90c2221c23bccadf0ef21e5c35544458f46111247bc78713d921de317887089073bb47718ef1158a3c1c241487595ba11440218674863321dc43a8318809f013c023834291b3286c19248bf9a9e35a429b47d3942a2efa357c569123e171217ec2fd15d1089e12981c1044e1a9a333c1070a120ab2011c195004605aa2f7c3df0dfa345c5ce8d5107ce199c1d2424d849a2b6a25fc9fb097d16de3e18bd2880b0b1457143578cf201f217fc3bf0de5080649788d8806f257c554820105e200dc1c88af4840329845cd820115021a1a100caa9006e0dec5f141af95c611341dd8668833f044c4ea887312a900de67d8adb15ba234c6878c7507be2e541ab84050b3a168437480b715c629840cf8201125e1f7c5548b9b10220ae41638af30b6e1bcc5388799133a0e44175807f06e20bfc3ef892f15e61e6451989790c1606bc21082af0a7619243f3837d006e1ada17fc687151a0bfa2dbc5a1056a1d144bc858e86af2e6c0cf86dd19f62b746878adb11a629842028c7507be2e540cf8201154a2a7c51c8a331122223c49787df15c6204415c8af3160e2b8c16282c7110a0e4417883570a0e25e415a8831055201fc18386b686af24bc45485c082e738844d28172806f2b6c01b8c1506ae2e32100c92f0fbe2a9454f81110aca17bc08f81170c263cdc4d480a31a2e2e746aa8d511ad216dc63a87df15523a647868ae31736002c38580b70ed216742cc85a11b0a1ba46448ba707ce0fac100888505e225e42a68acf057e0ad41b18e0d1c421bcc5d785150a0201fc5b58e2d0e7638547218e290e9215ac5ea87d3060e1ada100c565125e1a1c46c88bf05ae23dc1c88a8d14120d0c408807f0d5e080437945ef90f2171451c8a33034a17bc0d385f1184230444eb499b87221bcc1b2807f01ed20c6178854d058a19e2100c2b50e89067e49787df14c22e6c51a8a3f040223642b28879117e1d6447b81a9033e280438c4201947e28d451e840514c22b745cd8aa5153e2e4452b87630fbe0b043a28201106225ec55f4831933a06bc29d4201925e1f7c4cd89a304021e64210850d06ba20c252bc92f15c62b6c53c89fb16321afc2868a5694f30b0453c892f0fbe2b8c50b866910220ae416385a705662bcc5834a79925e1f7c57182b9102229e25c8c7df15c611341dd8811057219a44fd899b134608041024b07934e255452b899d10c206bc57382aa95e7219c53a4a578fbe269c4aa82af10e7078c4ce440595b62b8c21d84051e6e0ebc51f866910e520063d08801055d21e62b28b910b89180e29882aa880b2bcc56d812d18ea2b74571843b17ba2aa44ec8e991e1a2e6c5528a9f10220ae443c8d850c061d6420283af147e21cc334460395b62b745718af305722e6c530881108762f745528a9f14ad10162cc8c890b4214047108cfb1352028c56d8add11a6343c68b8b9d1aaa0f7c5ca8d511ad216dc005870b1c1a1cd439f8ba70a2a38b47218749125e04b43ef8a71180625f44ea89d313a213d4271883b0c26144c26183e70d1a2ebc0cc8b6b000e3854301840494af24bc58385c10a0e171427a87df15c6300c1d78a3f0cd222fc50b81a714ad300e02986dc960f2b8c2b28a57142e19a41d788a90db9295e49787df14f121e657182c715b610ec1628769047e21e44518b0702d22cb403881f5079619a40bb8c2514ad2bce554837b05ae2bca5fcc17d0f392fc616b8af29607188c61640f396062b6a068c17901e5033e06780d102d12fae1c9838d15452b0e1d88ac28e5b1cb436f4bdd95c60e9c226843097af38343614bc98fda1ea2173c00d05ce019c35041ab83562b6a2eec0850bba03ba4f2cae50dca27925cbcadb04a604b40b44b238dca1a0a564cae514fe2b22322cae3089e0ec4334454d91160e441b843a587be1bf468b8b9d074215345f88d470c460e9459186449583299c560487790d621dc18c4b7395ca29845b94b8b89b21e6a5b9c6e909ad0eb613383ac8d3309b434c4b0189b2135a172c88b182509a613a82e4831f1e1c0c7425b84b609a233ac26f0ce91f564b087d495971b4c5f4445995ca1b6c5548458836b2b9436d8a670b6104660da811895870aa42df8118950b2b943728a8495132b9436d8a88810f021c0f9445d84de11724ebc6ad15e116a620385a88d3318d434c8184826f04dc10748ed83861ef2458c94317391c5638a8b970e2d20960e285f48fbb12b457746fb8846) (ReplayFast.packedGroup 6 0x1ac5d740e9973e20d2071c0990c3a038c07486b68d8338a42b586c11c6d09fe42a827f10b90e1e1c3887e8fd70e6c4a383708fd32b6c01a883b13f605a23afc8ef055d1076257841c8a2312bc28846bd8e36067438946a195ca257c53e460f90fa1af450645878f4e1f5c1ad8b2a8b0b04a43d087d68acf0ccc23d44d385722b8a047c5670006023a254c26d0f3e12a2209c9fb142e10c2201ca8d0c6616aa1b0c7eb15c907fe2cb84308237201c21040b193f61612040cadd09a615c45458633116a21ec15787990fd22732006c00d11aa2b743af87690b42167450a811b080629fc2118081058a0b1c19985a10b3a2354006875f0236100c2118a7f15ba28543ad87650d420ad4317841308ae1bcc48b812f0a361e6411f8067091a02c451d81fe810302041b082ab17a5100e57283bb05b21ff208dc00d11aa2b743e9400d91aa2b743af80b70eb61d9408d82c50b4a0b5c1638a1507220dc42d0859d08062b94199800d0f562a342598b60880716742d087650eb60e4456e8a150ebe02dc21189f91886183c3198586835b12bc16c892c823706b405b82d7058a0b1c1c885a506e20dcc201842d13020b1c162811b0c121bca4c0c3d1096a129c11d85968807100c1df86090de5100e0d6843108060b1c162811b0c121bca201c39105ae11541e886b7080601fc61c411b9146046a0d6c2c7035920ce572888f16e506b630488d50b4a1d6c3b282b905ae0b14379871d056a24cc3a287d1102208fc4518121005627ec2168833168a144c31a81ad07091a862ce85a1073e1d1426386a08fd71ba453183608d431fac4ba407380c201cc35041af93f606ba4b7c3bb145110be2178ae4929f2e7c41c4945847e2eda49dc43b17b92476224844f15dd0e361c6837306e123ee433842691e71f742188a17138110be1dd82c5058e0ccc217400d88ea191c18b80110019236615483b1164d235611f80b704ce08e40de81bb0de51db67318e7d0eda1dbc3ba8ac5136d21be20081848d8315ac360886f1c6913862b884e111a9234631589cc91432934443c5331d19050631a81410e2521de54684af0c6214ea413ca8d095e270a3fbc42111e60aba1fcc23f07f11a264978a6b13ea1e2c34447dd95c611341dd84308f372b742918a1508ad002650880088eef2b941dd8b428e83157458a4009929e0022382cadd089a1c1239bcb6d10751cb63f987f1068d1c7605b839106e11bee25187dc8ddf294456d469197d22b92180c80f060119f61e286f308de027233ac421084d0b4e1cd82d30981183e022852304ca03ba303c0cd130117be05189a919f50b7616e88a0874b2c0c1d2425d819a21da058c1b3016108ee11d825c8bd3033430345dd8372277a2e2c3bb11a10f3e1e785ee8b6f0f3c4eb459b8b6e2b7a2c5cacb15c915d60898bfe84af04ac12b455781fa1bea006c00d143d0dd647d8ade836f06dc1ba454f927e209a25fc43b097d0a9e153872c88bb117456e42e7838a0b9a2a6c961179115264b089f68a4f0bc42a645038cea2b72275c58b15bd12f632c8ab4890724ec56f446589d62b92217c74115c910ae1628ae288370ae457144198836120a1cac7a10eed0d8657286851756135a150c52715c90a1638e871a84c709b42ee411987660462109c7370855083e447860e8413221c59841c9910e15d2079c9330729023e1b08e8280db01b446c408181aa04245728a7f0a9d008e0118ae2807702543c34039851a0d344cb40278bd2306a012c5c504a62cfa011c28515ba0dbc16282c7004a0db43e482c7058a16fc011402595be072413140238102008c44a82b50cfa284c5548811127e248c48c40238046298c040828515ba04ec56d87b912ca0f14504402381060a1456e808102760dac1b6836f004602041428add057e19f4408836f06da0dac109813b056a0d9c4af802515b61ee42178209004e2a3425e8a1315521e843728465177e2b6c28182ac804b257c2598a8d097a0ad45098aa904de0094077804504061b94591844508ca1a144848bbf14aa296c21384c3055a04740fd8419148d008e01c8081056a20441b6836b050a0b1c15f82b91552251c01184930b3500e61378025041d008e19e87f306862b7409d88110a3e1f9456d87b9024204fc3c6842d011e155c0b580f30542008c01d80388a4b2aa42498b8a8a0716ec29244bd869a265c0498344842704ec15a8aa9111624742a4808304de009428184bd041f084c107467d8fda2222281c7df11162aa436c896e81030dbc37980810ca50a1656d836f050a2b8c16382c5039208fc33e428586da0a143e443758102194a142c95f10220a1444e8bc8850b2b7c142889f0f86140c3cf8910850b2b7c40882850dde0dd426c428595be2b8c15f88111552248c2a48083187e24644a2893506d60db41b7867b0f362aec5298adb0efa1e2c50a813f050a216c3fb8691138e2f92529c6f3056616da281c81106ea1362142c8650986140c501828514a52aee3f987f1157530fe2d28ade8fef011429084d90fed00960418024986f2b945408618986b39ec2b58bda8c0f132c303487393aa21cc4e4460b8c162ab2616c95f14c61fd2506ca0d05992f6e76d8bda96472c8c5724b0196022b925edce6f0d9a235c5ed45b18b622b9260ecae50da61fea60ac12f0c2207ea310c6210c1621c24c0c62f10ee))) (q (ReplayFast.packedGroup 6 0x1bcc1de82b5027a02640c4826d03fe0d04022809904da2b74226813d03120ad44dd84130702267c15787d111ea0aac56f85030dc61c4c042857707220b5c35b878d15b50d0642f8acd0fe61fb43f889bf15be0aac28183910dc60b5c577878d15b507fe21084270a2e04c43d98413107907d64dc89bd10bd06de4a784f682c30ae45568add008a108440882ef036e000c0a5816101b211545d98ada836f0bbc4dd87f1155a123c56e842110220abc20a80050fb60e0426889fb1186231c56d854d0fba104c57284fb07f61e1c13684cb0e262efc1b281b682c32ab4530877681b3123c0338327064a24cc3f0883881830bbc1598811057e0ae421086bb084e01144d680af072201fc35b80c113762e9405c82af0296146407780d90a9a1f4441c893312020dc206cc6b715ba09b4137826715be292c3898adb0bb62ecc2bd857f09920e64001845481830e44177807f0d6e02bc40882bf135a2b742268421084e011442f8c290fe603bc07b8b9304c209d406083fd094e264456d40b98fb60d4c268408f90220afc4d68add089a10842138045058a0b1c097898b011e1fcc42787ed0fe226f44df8c29072225bc379867905d62e4c03f8b6301ee1adc1fe84b5094e0984060899115b5023e4c5812f10220afc4d68add089a10844d786bb084e011442f89bb137202e428b814b0a32053c0a68c891a46327c06c81ff15b6117415c82bf0a0238842f7800b02862a6c6aa870b1c1a356c6b385370e6a1cfc05782b315ba0b1416388111766023c0fa82ab0c22351c48a85491012361467d8b951cb62e9c590863d0a3a14545f382b30556184456e80af025e3b6c68782b9057e14047108e0d10222b7c6c28b6b1c2a38a42b58bd50eae202472d8e631cfa2afc1f18a4b00ce0d0456e844d02c10d062128e9914ca28741a08e8d0d8e1b0c1c883a318ea28621a0cadd05663c34097844d0556292c308806702c212620ffc6f3056a1eec281809903ea0704136882b0555036628c8003137226ec56e844d008a0e441a080af05de01fc5b180f70d6e098413a80c100a22b6c06c809506aa0ff40ff43418a2e04bc56e844d008a0b1c37983bd056a1eec28180990826070413688f513461c4c56f87d10556059c3e382a081730afc408842110be1aec15787db09a20abc00287db1316204415f8421135e2b6c4d68add084e0114226866113f610c427d8787058e0ef41fe83ff077e0d4c16f8341058e2b742268811057e26bc3ed866113f62b6c21883bd084e01141df83fb0fba26e44dd8ae5058a02e404288c10caa0a8456f40b984da09bc389848b16ae02e456f49918b2e10c24b7c811057e0e4421084270f66145c4d68add089a26bc02282b50f76140c04c82ab038209b4566871315be02140b382a105da12bc19e454984ce25120fac54904361b644d181af15c905863e387dd091a25bc0fa840d02c2062224ccf37084a126474c8a4c90131b5c4048a4b035e29c21a0c0750681262e40882b9084226444c58736935f26d44d8885e935b10842138a150a361eca35dc9af135a217a054c2a70152130a1abc2c506ae1bca305c9d50c15126676d8ee10d750b5624c825106f20b525d5ca6118412e3e1dd8baa8027004c0088b8e9767007c00e8019089a03625d7c3c516892c762d289fe9583222c560445995ca11645d98b1c975706fc07f4927924e171a3dbc6110f6d225e15c8ae281eb0e4407a40ff85b2225a06dc7990f5621da018c0ff0062036a5c5c8a30be92bbe1a286b3010a2a3438948ed917e2e9a223c44708962bba034cadb024e01a40fd406d88aa01b4156457d8a0a15f239dc95f04210f061e088ec8e731ce439d8a491c5921965c28ae28f5b28543d643a187be0e822f1c5791296178a36fc7810ad229bc12b455381a60382153c86510c60a9c2a986de91b7248c40688db115e274a5c2c2c5058e1b4a5b6c5a51741274e2108b5d11e1271e3ed89d3138d03a657988670a1a03a25acc4f50b851bb668b8b9c8c43033407d81090dda1882564c95f15912cfe0118bf084170bb460b41a19cde396c7318e7d157e0f8c46b80bb143a1dec0d041e583ca082c29d4b31857e2b8a593c80d18151e46572879108212c8e6b38d7c963714245ba4b039c4214045dc41fd825e07f460a4acb8c2e26521e9c2f105b20f4a562c2bf15c52aee2d384e49353383428a89a8956b04cc0c64a7d923e29ae2b485ca82bb057456e478b8f162a7c25b4a538f322732528ce5b1cde38342808e151c8638a459a8c34948339ec5ed4a3b820627da4d4cedb1c421404716873f135121be540860487f70fec437440192ca18d420089c4943f1e641c54a0d963612ea44bc4af112d14462888ae483172b942388633104d057609e818b02ba1a8a3c4c13b0f1205740c548fb88222b922f2cc2d0bca27da044c51911f501a6034808902dd27de3c0894693bf054442f495392be2f123e7c2bf15c51ee63d085790f9d078e4ea8117022629fc4af895507de078c20989528e3f1e8438f42f385e604ec3dc49d7803e007456d81270f0e290234fc045142e1a7c0c249c793462e144cf49b793f61fd24d4ce4317bd2606096802a8a97152c33b40918122008601082a8928f158c58a492d942e10c246ac487083922d624382d9096611ea43ec2d70f9520d65ac82ac8c3b0aac1cf84bc80d7) (q (ReplayFast.packedGroup 6 0xbc418d8c2a814f094c0d1404f83622bea01dcadf015a20fc0e886f2806b2b8c01a8adf04da291451f803b060a0c7a01dc7c7147e2914136803515be224444787c315ba2b6c521803b097e0c143558253009e0f1420a404f85e220c418d8c2a8077224401a8adf111e1f0c56e826d15b6291451f888505e204bc0d88979056205240a286ab04a600ec4978b1880770e440b78177086211ac1e285a7185601fc027803a806b2b6c05a83591122099c447822511160bc41c880b506e224cc1328b7d102209b451b8a43148a2b743e1861d0c5a17a435e871b070a04bc0fc8205084227ec48d816f0fb21ae2013c03512f2188c56d8a371486291451f8ba91122223c571812507f6009c33e824f0f8e105404d86f2804f2b8c3ee80a7060a009c4f783af09962044122892f0a0e2a5458587df00ea2002013c7dd00120c1420d839f125e1a2428380270fbe01d45e7819f055d04962bf8ae2814f0afc571403585e222144458a3f148a290c51b8adb0c4614dc01a87a10c621af438d8ae3019a0c145d48481014e1f742a086ff024a27bc0968811125e10843ef891a814f12fc4fd843b03f21afc497876b055d00d63d08631092e021438d8ae3056a03341828259090200d425f843f086a04bc0d88bb50b120c7c19681bf07f207ec12d403595c619f415f86bd0fba10c4408892d11e61e542a086f30892005c61483910fe6219c05387e101e61fac19e832d006a0dfc12686fa8a6f0ad43178ae315b6188c3d083051486291451f86ff1616049425f81b10cfe0c7a092ca3f0c46224452180cd0c62120420d86890fbe00241828ba90fba009c29e8799102201d2013c7df184224bc2b287b5152a009c289866b024a24f429b462f95c61644379448195ba195c31741fb8902088c0fd462f95ba1e943cd462395c62b7c56d8623056a28ac1ac462395c62b6c58289790afe303c2188bf68be31f7c5738873084115fe22089fb0fbe30f221bcae311f210da2bdc6231431155e4428a610fbe080229bc8630be21a92171c2e300f9127e50b844d093d0b9e16b8ace80230044173450383ee0fba27fc62f13d113ee43586b089ef130c5788a0b10bd134634c8adc88af2b7422b862f0d52053c46744cb942e0eda264c06f091a070c4f544a78f2e2ba224cc4ff0be90c161828ae2885b0de41b843c1820e1424321861286bb24cc4828370860b02dc18282b50de601fc17343058e8a0c142d282d90e3a0dcc1bc893310220d742ce85a1084615343e88adb146212343e383c113f610b421a8ae109c611ec28984a3095a1bec609846e878302dc16c830515b61f1c3f682c70b3a16842118a8109322b6c3f682c70b3a16842118a8100ce1bcc2d383c0893330ac17483c0890710844a789d288df092c0b843c187822d4449687f888d310ec56d4305816e204415f859d0b42108c3728a8115ba27e43cf8633142a11a43a287ed139a120c56e86330b3a16842118a15016e27e423487450fda2a5c4088305140211ba241c6bd0aea1e62237c4c70a9911a615a82e70de510de48e84370861119e1c883a2882b309433443ff8d8e19321fec74f006d0fee56e8a1516f50f561bd8b3e860b169417680b70e3a0c1418182c7039e0ba423d43cd95be1f0c24143cb8f5a2b72099cae5110a2a0c150411d823a04cc1e286a2879304242638556878f39bc46b43b7887619a21c0ce5b0d8e221a1b1ca6312be30b41578b9f0fc50b064b086d704520b021aac3eb13510d064ef885486531b3c3d087a6864b0acc37942df901a22742a642a38c6627ca00ac015001e004457285a70f2107fe24681b7877611ea06ccae511362562060c6eb167101d64978af280a7030415f808f102226b4210842700a6030415f808f1022108421381ff00ea20442a682b30262052c15587990a6101d640882b9057e109c0db893305f2019c151801280a70be403382b90842204416f8a31146e257c17c8ba5142e2b7402284210262052c157879912aa00141be87db0a62014c31a8353098e03640c489a315b6104c3c3846b08ce01d41a18363064d0b7e0db8933120202bc1c88370854711a4237832308262f0a14bc413134507fe40882b90a9a0acc21081ff0262052c15587990a6107fe49781b68183030415f808f102226b42108427052e07fa14fca7f0d0d0a5e15c82bf00220b1c16f8811084e052c0db8933015e248c1c88370852b25f44c3883683ff2b944af8ba51416284415c842110220abc1be81ff14c2083c45388e911de22b41db8bcf13ea04c45788b010efa00da0ffc2b9057e10845d282af06fa0d4c3ed80050f32004416382df15ca257c50b8add008a0b144088adb150214c44aa863503121e1c03081ff06822b94408829705460a5414f83250652123c4998363171a20e409884c716cd0d061e483c708261cda0ffc43b125a0f341e5832483eb29940b0ce6f07e60fd43c240d9857210845d282af06fa0d4c40883af090e24b420983d511e224cc19540c195be004451582c5058e2a6456d408f811e204415f89ad15ba2b6c21d8bdc811f204415f82b9084207d44d68add089a26bc35d8427008a0b1c04781ff10220afc15c8421135e1aec0478aad03ea109c17180c10a2e04c415787b3036e1f6c3f384d111560d4c06c40c190220afc2108427135a1aec4d7808f01821fc40b0885e83ff) (ReplayFast.packedGroup 6 0x13ac40685a5034625c401941a39246072c09587810906308c0d1464d95ca298c4af8a088257044c08b803982560d8a019c0330072275c246806c839709b40e580b5090e1f2c3d08a810722098c02487170f0e2d2a07acf39060a3cda03bc635170d014603b8a0100a203d231dc92309262c9a305c80b0d61004644a80108acb1594572437589da0dd22b3c95f0c1613522a6c54d0c9915060828a7c842b085454e43419a8e188a17ac9831db50976706863b16aa15043b642378f021d02114c0351a8e22fa10dc2bf15c506b63c08a6a824b0aac44987ef1025033607d80cd0f560972084c98d132620ea008c9230249000608480010cf21bcc03f801082131fb4084821b10a206b456d421b82120f1415c81770452086c11b87ed10b6104c39b42378fda210c56d81ad878a070c5148baf0c6a209a0d0c7a3174104261e282b902ee08a410d87ed0212219c1a0885d08261b82084c00f12d61fb40008109142a181c26e41098722343c0058567078a3c3415c85011c1a05dc00b810901aa131c2998e5b1cde2914114821b146228fc54086bf1d3216344b587ed1c4200040d0817715b6159c5228a810da606b431a813b0d7a09b43d08236835b2b6c1e28b50834332245ad807518ea345c310841f0e161b6408b82b7023e22bc3098adb19f6234c1f883e7162e11cc39a84bf15f2147459b874d0342003c22684bb05ea06b447b41a19dda070c5a984e5175e36146ad86350b6e278c4e08e150d862d542658edb03411b860a588368db31e6436c829715b51b6646887b28daf1af44aa46d3878a05dc10d8a3112d61e64369829789960a5a369c00f02ee2a040008607078a08b431a8b508d7f1fb4444456795ba159c56f86bf150218cc372879f0b8a2b744b58a150fda273440581110d7a1e622b3c6bf0776000417684af058e12342b346bf95ba1fb44b58a1509bb2a0426e43ff95020a8a045c3ff0701021e04580868d77396c737863b16aa150452046b988062dfc08385428d631f4436c46ad95b610ec01546a99cde296229bcbcb0d0e14da352c3df19f51536686854c8d472cdc2a08687949238a233fcadb047e260233ec23f047119862fc85468cab2b942598b068397072c513464d99f60fc2321c7190d321c5231ec65704bd18de3798ae28b8f1bcc571416395b610ec5cb415f82c6057c2e343df87be2e745998ab9074118be2478a6308e9188e5ec8a9d0902177610a85dc8c432e744a1814284e309bc138460b94c2005c4fe460785b212bc36981fe8be302a439b45ef92be25945a145ed92be1ddc57145e98d5a239447082ae837312c40dc81fe8b3f0edc2e342f5827a103c17a82a887af167c1eb45dd9ab62dfa2e3c79f0e2516261cf87a8831f11340c7457f85ae25743e5804b055915d66b184728acb1b4c165414382862e745998ab917f5153603a8d17166633ec5fd40a78e12029a056c415083e1c2c01a80ac8353042430340db81f6036a0d2c73d034a06a43a18af10b061a92032c07500c915067228b348a7b39145ea45379c8a1d2228ace4317a913fe4d2873889a7269471744bf8a2a1ce225ecd7b15a512066bd8b6a88d717bc6aa400b8bde002a051c0a31aa5107e0518d54882b028c00544118dde18da201c6ef0c790fc63778d5087bf0f7c1f843f987be1bf20a1c14307e10f3e3c48adc87930d1c577419f822e067a105c4b304150ede37186e116f50ea62d2871c874b0f3c1d2425d82120972013c5a7004d0e8e4b684fe872b0edc571438792c6182a1bfc7ff15c507f630881fc86b31044572432d96da2b7a178cac915c90bbe6018ae485c70b6446a42d394da1e0a165c5ed15c90ac6128887e84cb03f4419425584aa0e1a12dc2b915c509662598402849b1a1c572424587521772088c1110ae9089605782e2840b03541e4401385de004a060c891018107ee5d98adc83f325a43104179942e0b4a0bbc80b0a99052644187d4828b203c25e4125901a253206bc95f1719013e4af8a0880770c742f7803b009e2e52068c89b1009029e38580a6815b2e9c56840a791da2b4203ac1430df9013e0a18395191100ee6aa8d51162d00d66ad86511645009e572896510dd005e00b8add15b600d4571888f112228fc522803b058a009a01dcadf015a02d420f86f2804f187415a867907f2166a00bc02715c6222c56d80a708d612cc01a803b147e2ea45218a0d060a106c497846d146e204416282c701a2013c21d83b7099604b400b87e100ea035c1c8817502f2034a06bc16f0d1a094c28981a3168d013e4458ba9147e290c51b8adb004e2b8c01a803b014e283423684ad094611ac2598305083603444088a450fbe1a2403a804f0326035c4fd857f0b2e268c4bc82cb182218c43d18a110f29035e1c8843102ea05e45b18c40809f222c0138ae3014e11ac01a803b147e2ea45218a0d060a106c4088a3708da03443ef8075125e013c496816b168e144c2b281a30b8e094c2f98415133620c2069cb6311b1013e5718adb006a00ec51f8a43060a24bc52284bf163215fc097851312f2013c0b840d1872202841d140a795c61f1c57180351116009c56d803b146e290c5d48891111e0bc409282b512f20ad4269839f0e8a24bc2838b19078a0e443ee8431142e029c0508ad701a6034406b40a78a0e0f145768415014e17c2092cae31062))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc0ba814905da1e041b882c7058a24cc01e802700663074036c26d117a098c0368a8112be06342298bcd0c6a1c5202bcadb00420114136839116c62b8c3798123075e0e54227843b0d3a0bb43c080e106e2033c49980bd006610b402b8c1300da11f202bcadb02462b8c1d7843b031a05bc02b808d086d052656d88d31912343c03a8d170c4233ec5fd8b8904da0e445b180b70eb61d4c45e8d850a02052457182c70de6009c0d182ed060a1e3a0d1cae5150204ba0a4cedb001611ac3858e0d162e1cd45d38a2d09fe385426985370ca23c345718e99017e0afc7768e2101ea16342e7821f1c521d140a4856b0a2a04c20cbcaf91c2a2cdc714856b026106160e788b482eb0ae4571414b912206d209ac423070504c672d876c8197025c1c540c58e221c344e14097808a285c4278a0b0d322cf44e2402195b620343d08020812712bc09c4021812e2b8c010826d008a0e445b1890f06de1bcc0708263056a024c1b481310556156a05fcae3013218da04bc7a100421164571841b0b4a008448f80710d3a15a404b8399073a19741c88045017e09b45b185a5075e10ec1b786f301c2098c15a812301260da42898ac10cb605a41138770817f1f7c34480bf14de15a43c0888d01f2184438087ab0816205205fc91914e60a943cb86df108a1cdc4f885830cd61d7a04bc781028e141c06584ea8127247c2d287810a822c72038c14d029606b2010c2d7004101b61368049117a03841318787000a2a0417b82af00d717cc4fb404b8322065455e83d0807b03142a9402186ce0082019c14d177500860198aa915ca1234022826d0d3a00cc554875d1b0a012c70680210f1a2b8c79c8ae51e1a1d542998e5b11a6343c0058781064e0cac04b87e10262144c67d831d08d61c2c26f803d00662aa43e4403d9ab600d43d08ba7191212fc5fd851d171228b470a84d30d461d5c01e85cf00da2b8c786880d108e214c39b8e21082625941d7806b14a101b60388c890f1a0c9c0cb88d30c6a01b2038c18503c207a40f68477085205a2036c03d1e722b945f982b103c201bc23a82cb16ca31d425686bb16d2278a035c8e3024900f657284af077611e2010c03315522b94246804504da1a740198ae309ce1404710818d0c6a061c50b853f009638345548f390eba361478685331cb6234c687800b00d62b8c13680450a6a2bdc2878a8d00ae16140f084e906420cbc19a828b01de00f4010406b80d62aa43e4406b9ab619443d08bf30e1e322473784df00ea1cfc68b851d173a1d342358035174e2be45288a2d17122fec67d404b80662aa4572848d0095016e30b8aac8097012c0ca81910f1a0cac146806c80972b8c22087810096025c289816a80970b24190404782961722019c0450d3a00cc09885130296068c025804700b61e342478ae5124616942d88493113a227c4b68685053601ac24d804680d70b4c3088997155a1f8427a85c3181220a441081eb03de1fa202dc48f15ca248c1368781030e14fc0c68a170c6a16c4249896d15c61a1414d82d30c22016c038806b026a0f643464047809600cc09885a50f02011c0ba878d0f0e0cac0498ae514c602fc5468a7f0d6505d6571869d04da01140c686350a7e061c50b804b15ca00cc491814b0a2604c43c082d314c6257c35080bf09260a6c308805b00e201ac190813507b61a32097cae512be0bba02dc16b0e0227ec21d8439041a26844e781a48097123402d804b02ea1e341938ae300ce07845d786f280b7123402d8ae280d7158c2ae87990f562b2c556405b8d3a09b4022818d0c6a14fc0258a170066068c491814b0a2604c4227880d05a61e5c3d1805b00d600cc289843b02d501ae0358a6314d2130c09789fb02d504be39b87e112ee25fc191853b151a078423a406b8f0201ac0388701025e07a40b8406b8f020c8419387e1069e0d2c035816b0e02165c097846e80d7158c2ae87ab0fc62652023c351008e0c9a025cae3091a16940d1869d04da01140c3878d09a2248c193832b0fc220340f481e103da246c4238841108a209c48c81ff126e11d2023c07104da0114035804700962c542e8839101e1068e0d88ae5091a068c0ef828d032a064403641df83461e344cb41cb8e06016a0d8c03303461e340d88a630296257c0e587e1051a1e1c15b8799105e268a0e5c78d132d06c6148899683472b8c0198513088205aa082c7a3063100ce0198ae514c62b944af8a08817f2b941778665113e1ba2019cae300660ae424680be81bb0e6429786628197248c2d2826d008a11842e585d1020a027c07040bf8f02025c49183230fc22034300883880b71c1c40a87e7138500ce571805b15ca1e0404b80330f1a0c9c4af8a810dca29e2019c05b15ca1e0420d8097124600cc0a3869d04da01140c3880d019610ec274834f069604b40b78b2f017d032e53186a1092606c41c385ff090502fe128891c80b7016c571409792461694136804500e211842e580bf01961744070405b8f02016c3c6848d03460c9a02dc41b0b4a1a741368781008a063429f8187142e113c22481a3091a2efc158880d0c6a248c4ee83270fc2025c06e84e31072092c4fd8841108a016c4e188271232077c51b8474834701c40378460806700cc0d18ae512ca2a0417741a3806613ac57183c507862f42019cae30c9a1a7402284eb0ffa) (q (ReplayFast.packedGroup 6 0x99c408886d009202143ce85ab03562b6c609878706e2001449181971029036e6c286ab0756137c0a386951a1e345c310841f006a2e9c25f851d0262051c367839107320e7432e814d028e2a34487817701b607b435e40db81b6196a0a6cb5b031a036c32d4131822a05340a786131a4607ac74c8b5b158a31d401982371c420f844998af917120dc41628b37145a19e470a82b51c520aac2b580011e7204c20f5c923101a065a0c6c6cf0319054615c8ae280f32b8c16c81ef0042078436789d915c60ebc24383910f020b6402280790d560eac0a38151008a00840f08ae30f0201e4367850b0f8e2c320a8cb5b03d6101440882c7040a05340a8850d046e05b43d5814912fa0e2c43b88fe840b2a34571856512be254c0008a3f11be07b45a341ef8f8e164a0f6c55917c107ae2658ada83d3132c56d41918d7a0aba0c6c72517f227da03cc391016a099c43680e1010a2b6c2438a8d095a128c12c85ab0c6a06340c8819500f1078e3c381aa83c32b8c0efc4e5078a0b641ab41a3872205d20cbc197173e068a0e6c84d08261cda01cc1130071071e28188f2836b25ec4c2873683632a2c3eb41ad823e28ea0d5c0450c6a1a6c0c641a5872a132c2118503093d04963d58a8b034a04920d3ca1708a2217a0d2c6310a75068e0a88a74832f05445ae418595422a9c49185a516b105d613788bc821b2054086416f8926298c5fa41558ca211ca010c6cf004105263f082910e6d04ee0a68781014219e40198237056a20b410282aa821b17fc15740cf8f022a7c52f84b68023169455480108117085c04540cb8782278a05fc4ab072609a205ecb89145900f670a803c8133147c2d44047829a011a04bc5e11911022e4e789d109ea25041694079982615fa010c5e1004101de15c8ae280db21042be405f939e25042e1403d89a61a8a014cae3075e0612013c72b00be071c3794021902205d4010804504da0e445b18e990d3a1e04013875905261d746c2802915ca3cdc54f8adb11a601dc5718adb11a600a479b8ae502ea383434e8d0f0016322403a8d170c4211ac38580270eba361426f875900420114136839116c63c3474c8781087610144ec803d1c42140439f8cfb006e2fec72d8b890a660b5c28e8b1715ea2e9c63a8af9166e1d5c03680b30cf20ec43228123021a0e54224836500ae327413885b71ab638544f1863f0d822f5c7318381170239f455f86ca80db1a74013802915ca008456d839105ae2bd4022826d16c600f43ac806c80ef33ec01b8e5b05ae2bd403b858d1dda383434e8d0f0016322403a8d170c4211ac38584df17f62e2458b8ba7097e31d476d83911e1a2b8c04582b500f2044c08a814d0a2e184c11b85b705560afc358817280f3257c2c68eed1c1a1a74687800b191201d468b862108d61c2c26f8bfb17122c5c5d384bf0a3a31d42998edb1e1a01e44af8f0d15c61a74136804504e204ec43a806b0d3e26a43cc83ef1cdd022e022826d07222d8c3798ae280f3356c516879715023854269825d13c6327c64e85fd09ea01ac04b8b4680ef2b8c04c86f280af0b5c05e403d95c60264379402982ea383434e8d0f0016322403a8d170c4211ac38580270eba361426f8021008a09b41c88b631e1a2b8c74c8adb19f6234c5fd80bf17123bb458b8ba7097e00a476d858d00ae396c28e850100ee009c51e8a2f153e00a4022826d0d3a00841c88b6315c62b6c05f817500ae1e5c7068d0f0016322403a8d170c4211ac385875d1b0a137c4698cfb17f62e2458b8ba7097e396c28e8533007a31d42c68edb1dda0bb414987591e1a3a64280806d0166169c03c84b3185d01e66ad8a2d1c2a134c35187570ede1dd410d8e211c5215ac7318e7d157e299450e8ef51e0a18e429c83dd16f218547808ef11dc229341e3808b0fe2078c5eb89e3193e327430985fd019501de79c80770166169c10d8e2115f22cdc098856b1c523854516886506b101de72d83911e1a2b8c74c88bd057e28b4710819680db00841c8869d0f0201141b8806d126600ca02bc04504da0084013803d00523b6c34e839116c62b6c05f88d31912343c03a8d170c4233ec5fd8b8902ea3834005846b0e161d746c284df05261d543ac8f0d1d321e0401b892f00e21f7c79c86510b9e1b7c33b80c307320e745578aab050e1cdc02b8a7b080e163477688411092211c062821e80af069c0aa403d807a2f8a014c1751c1a1a74687800b191201d468b862108d61c2c013875d1b0a137c56d88d319f62fec5c48b17174e12fc022826d00420e445b18ae3017e0bb43ac8f0d1d320ebc02b843b080a0dfc1ca80b3014219e47108365142e31d40e681230a022be46ad8a2d17963854714856b0a2a00a43c080370b1500a672d8533090e398c3ab87cb1cfa2afc53283f3021a00a407880cf00f22f5c1568b8100063ce45408a3d179a01da014c0290afd04360c88ab480ef021403c80770e29032e2a880ca819f322464e80f113c601e40d54027804e2b94540812e817b00a422a857f124a124424a810d1629009e022869d004205d40a48ae304da0e445b18781017e009c05a80a10d4e051c37982b50cb61e5c3d1865d073a0e640a68033046e24c449582ab0f56141404b87ed071502360a38ae3125e01c41cc839d0cba196c15a86f2804f0114136869d00422b8c56d839116c6) (ReplayFast.packedGroup 6 0x204416387b311d61592006c021004e002c497807100ea29bc03b8695001a063404d808c80ef1b3c0108781075620440058adb004e1b7c1c8892f00e2011413380b510da106c098407595c60ebc01086cf001624bc3c0804515b60e54163840500ee0ebc176807517fa0eb41998677047a092447c810f123901de35583ab0d2a00dc2b2400d828e1a5406e800c80eb099c05a80e0804f002c010878100ea1b3c0058ae300ee00845858523004e005403c85910de501e6010800b15c601dc291892f00e22c2c013807915b61e0453787df05da12cc2b48b2d0cee27fc3da8799013225943f18c210f6226dc20b810313ea20840b580050fce0df447780b90bd61e1c508807b140d01d657286db00ea148c56d8037015a1aaa03ac00b15ca1b6c0108781008a068c59289db00e902b605a87c081330bb4398402795b61f7c4978781002e257c5d580370d561a2439d80270a9501e628f81c905821eac04c87b70f32155c2784077801600843c08045034602bc36789db0d2a023203ac695006d00be4b187b6801b1a5407a89630cb5002e0058ae315b600346c280450b3202dc2d281a3191201d44698021005e2b9436d85a10b3a108c54080331a1e345c5ce841f006a2e9c16b83a906ee383432884151ab61c3c26f8e990a023cdc2998e5b057e388439f851d1e1a2be459b87570c0a1d8c67d85cf17f6011c5c48e6f145a39ec70a8e911c5229942b5816080671a6c50a851b0f29002e0178ae505ae002c1bd8a6312be282456b400b95b6234c01985231a1e002c28c851f15c600bc5728f0d1e6e14cc72d8c7507f2345c5ce841f0e1633ec1d08b89162e01e42f28a6312be2e7c3f181ad0f322ab4308863b008e3a64737812318ea0fe456d88d30066148c6878d17173a107c67d83a117122c5c005870b1cb600bc79b8ae31e1a2b9403c851f12be298c28c85e5173e1f8c0d68799155a184431d80471cde02b405a8d85174e0fac74c82af0fce108405c82d70a660e4403b834705a226a2091cd5b1ac60ae415f815506a902b674c8533057e0ae4706873513522e9c3e08d8480f31e04010803300f2174c2ed86f9162901e657182d7009304641ab404795ca257c263829e806700bc57282d707222a040198af5155204ba019c047191201d467d8143083e00d456d88d3005e2b9436d802100f238843c085010a66396c01980b513b6361428581470d2a02b45d38e991a1e1cfc5fd851d171228b46028b370eae2b945408e211e1a3cdc72d840513de19e470682b51c2a38a42b58e6312be093473e84c71d2207d2019c021008e063456d802f15ca1b6c47583910f020b5c0228123008a248c285803304ce21b41578049010a00140f1849682470dc42de8811126600cc09183ab04ce21b4098c049010a053a091ca81028e1a541cc839d0cba196c0ec8954808f01e47108c8900ea10541c8878100422b8c0178ae50db60b5c78685011e6e3bb40228175178209c413780b513b631d40358d850a16051c34a8e991a1e345c310841f0e162b6c469867301b63b6c01c858d14c6257c2108cfb17f62e2458b8ba707d61cfc07a81150006143401980470c26115449985b71252204415c82c502e61f8409d883681eb051c1cc8799073a2ab432e86110cb5036e1378673072205d405980af04e22f04571843b080a0ec433486450cf20d94224812300ad01e615f8ae280c32a042c3405397c21c4a017c045005e02dc2cc81a3060a008457182c5058e014c2b28ae280a727842d28ae30b320e4478682bf016e0b641b8837305ce38341ae8d5b191201d420a86510e1e1b3c21688111d3203d42998e5b151a12b425187d715b633ec0068aa30286361420f84df006a2e9c4d48e6f100e120c4e9851313f605aa017c1e10d9e0b64010878115c601e428f8b710a461464194879901b6108415787db0fce0df405c806102a205340178ae3016a0b14163854915b500be35583ab00a62b8c3678131056a076c30882fb0de62ab41b5862f005e0d0a029c05312c6065a029cb4f039a0b1c2d380530f25054615c8ae280c3054425184ad151a01e428c81e106521e6406d8421055e1f9c05c87db000a00842918b7115c61b3c16c8045057e204416381a70b0e073456d84630802169c0c48c130f0e0184193419792be25843d588b711860b74452852b0cb5053603c851903c20ca406d8421055e1f9c5b88ae3075e27640f4881110bd04c648788b71831036e01081e100f21b3c2ed84f880f31e04571858d03c21b3c28082d91cb63bb40108c89072201d403c8edb01b63c340a681971b0a0eac0a386951a1e345c310841f015a00d45d381ab1c1a12fc28e813103561e040f086cf0042065c1d58695028e1aac57180db029a0e441cc839d0cba2abc0f587810d9e00840cb8ae301b6142c16389e083d72d6c0c68421055e1e643ed88110e6e27d432d81db0a622d3c5088aaa83570ae45714197804207843678ae301b60534022839105b202d413382b9102221b4024808515b6053c0f58afd01d1053e01086cf0f3a18043928045102a00143ed87e706fa1e1c39b81ab08a627c44fa8713150e2ba442b827d0f65053647582c713c1036e03c8edb03c2356c3288c8900ea1054387839115c61634367850105b2396c77680210f022a3425684a30fae3c340a88e0d01b61b3c0108045016a))) (q (ReplayFast.packedGroup 6 0x2a7c475806106b630a428685e7127a151c0b681490502177c5744051805e14cc7378ae300422b6c15f85011cb638347108d8518ea0fe467d83df083e00a401a8ba715f22cdc73d8e91082a1c2c26f873f0a3a1d3474c8a6507e6356c00382c7075e0e542028f0d0996234c5408eed19120e444af858d12a62d343ba861307e228b470a8e290ad6235c52683ed1dea3c1431c853907ba2de430a8f011de23b8c36486c517ae278c6878279030605fc3e380d280772a940d0402f800e1e0453380c3005e01d406b803709da25e2017c92f000e299c2b48a810f020c1400b815312be159c3ef86df14f600dc43c827a800f2b8c3bb86cf000e0ae457140079b0a383463a83f9082a33ec1ef841f0e16137c56d88d3000e3bb4010839115c62b941768f391d32194401787630b3202dc2d0859d06ba0b1464482bf10220b1c786858d0b9e1eac07487450aca1fb476d803b18ea0f7c5c483f10742327c64e8d0f0be6285450f403b843e020c13780150966073c028813707ed00be7868ae505da2b8c40882bf005e2b8c16282c70ac900be76d802f002a12cc0e78c2b03e211d2017c58d0ca236147068c7507f2105467d83df083e1c2c26f8adb11a6002c77680211e723a643c0821f17120e846878a150f3e3004345818d0c96052c21089ad029e14342a385d71705001e20d800b1dda00841c88ae315ca0bb479c8e9918ea19442b08c89005e02dc2d0859d06ba0b1415f8811058e3c342c687ab05a6159476d800700422b8c57280b7057e38846c28c7507f2105467d83df083e1c2c70684df0a021cfc17682c715b6234c79c8e990ea61e7c01d8d0f174e0e840b98b8910ca28b427782f303e20ba2003c681011628541ba86330d161fb40bb822d0716216c53b8a8709ea001a017c561191219446c28c7507f2105467d83df083e1c2c70684df15b6234c776802107222b8c57282ed1e723a643c0867b1a1e0e845c48b17174e12fc2c68f0d005e10ac1638564805f3b6c15f8173043e020c259802e800f001c261408b9c4236141fc841519f60f7c20f870b1c1a137c280873f15b6234c68783a117122c5c10f8ba7010612cc0b9802f812a0532010c02115ca2aa406e4021804213b44ec8a15103616943c086cf180e19ec32c86950d16192c017868b0c961a543cf8a150b4a1e04491880d02a6052c278818c805f158c2ae82ab102e1fb442a885b120e23f40ac872e804327647108c7507f2343c68b80ad083e2b6c4698cfb07422e2458b84150e1636145d383eb0a021cfc571802115522a9c5508f0d005e2b8c55482d90f8e143a017c18501160ae4017402195c60ae4010402f85b214cc2808e211cde383457c8bcb0e9a3ce47108ae301261b3c406892301d2169400687810d5e030c2b486df0cde00bc04c82ab06120acc35a855514f6021421082af11e223bc121842713f627c442d839b0b0224b407b83c50121024e52884af07760c4a045c4f1145900862b08d0f15b62b8c3c0839100421b6c285826d01263bb42d2800d0db61e042858c890a6639bc4ec85011c4231d41fc8d17015a107c56d88d319f60e845c48b17082a1c2c6c28ba707d61cfc7068af917961d3440689231502111404586db0f02142c01485a515c62b6c491880d08760ebc4968a810f02257c07481cb168e158c4fb817d0b461b440b7408b9db616344af80e90ace3c3472d8b371cf63a441f1877501761c344aa853b011627da05dc5671cb62a0439d880d124603a42c68edb1c1a140471085a518ea39bc6ad8a2d1c2a38a42b588d70176287477a8f050c7214e41da8b790c2a3c047788ee106be1b144848bd7084e278c4308189193900862788ae315b6248c4ec880d0b4a0e44196826d01261e8c01086cf1e7214cc73785011c4231d41fc8d0f1a2e02b420f88d319f60e845c48b17082a1c2c6c28ba707d61cfc7068af917961d343c08a2d027605d4571413b80f603a47868a51018615a436f89a70cde0b1c01782ab06120acc2aa8a7b0b4e23c41578421082604ea0c4c06b06c5024e16c8ad9012505d63e38b0c82d7166408b81ac82c339bc36681511cf5055673785330e99054628a86870a79053e64f85f91939053667d8d0f04de2b6c4698d8510ca16dc09b86668297108458482ae828f0e44547413b8486216a09ac85b139627040fb84168263109c42d839b177904be16b839107a1048e6b887331add043e572895f053d035e06b8ae481eb1ba409940e195c611341d3839481bb2b94540812e817333ec1d040ad91620f7a04cc3b90cde0aaa046c6a9149901ee49082d280f3299479c881c80ef1f8c3cc8421052e20445954071894a11ea019c7af05a61412013c9fb0fb900360058ae3058e0b14303400b804e003405b800b060a2b8c17683a9058e2e143fd831b05d1009e5728045001a166405b800b0db616742d0842303462a0409a802100660ff2006c027001600843c0800d15ca2a04367812f12be01c203ac14b026901c60198036801b00840138ae3001624bc0388781001a2dc419487df0dbe2b6c15784210fce0df447488ef00ee002c013800d00ea24bc03883290f3200bc36f82af0fce10841be839f114e22da03bc25b13a6192415f89fb13e227d40b587b3033228442f584fb09ed01d6006800b125e2dc4013832900421b3c571807113b20ebc56d84050996) (q (ReplayFast.packedGroup 6 0x129c2704093858e0b1460e407b800e109c3f8827f00f61f9405f87dd06d610d421f87f115161b3c21384c1063226ec05482850e2e0b3c1368085020102464e889ab0151022e49f880d0ce901f657286db06c101ee54586cf0f4215e419487b90bf62ba203bc3a30c3901d628c85e70bc501ae6ad86510ae9016e3cc805b08410186201862480af27ec2184055886611242184051896a19b2003cae315b6001c05a8405058e1522020c7f3079100863f3886106f9001e01083d5000d00fe4dd806080733834710850104310086571802112be298c5408adb00821b6c003802f15522fd450484bb07a6227c44e830507d207ec0108aa915c61b6c16282c7025e00e401f81950f02279a021c79f0e8e00da020c007005e00840208aa90ac1010657182b915b60084003802f15521b6c531895f14120c143bc8ae3001a2fd4540803b00a20084003802f1552298c4af8a09060a2e84136892317ea227444f83e900522b8c56d8a810db6114402183970586283c020808500fe001432185a7020a205440680b116b9014640682c712121f1c213809d10c6169c379803316222d42010c00715c60b141638020809738545814041830e2cec507402f8142119a014caa100f50086572809b0b4e3072004c7a30985001e0038009005e298c57180290b32008411b85e702d615743c080c904ae28e40818adb01c21f6c15987cf05fe01da017c0290b32008411b80070db61e042ea86aa8043008416b839100122b6456d802915c60b140178ae30f02001c36d8009005216643d08933045e01041e68ae315b60b5c36d896700d5010656d839105ae0de41b9804b058a0b1c226803913d900be1b880ed01d6039c33c86b7027a0d340c740298012001c017802915b60e4416b8ae307520de41b9804b04b602dc1ae881101d20b1c2d0859d0dd20b143ac86db008218f4035861c80832b8c16b844d007227b2014c00712be008416b8ae300121134003802f15b62a7c552802907221e0402082b3046e015c05983bd0cd227ec21f84350de6015460086930d2e1e7c36d8a81138e13d44e687f30b9a237c30f860f0bee21aa020c2d715c600242268007005e2b6c12d83910db61e0402080af01660ef433489fb087e10d440882c50de60ad409e805518021e7c30e86930fa21cdc30087bf00a10106571802100122b6c16b8391057e0dc41bc837300962b8c0048021089a001c12d839110220dc449980e9058a0b1c3c0803913da300450a89f90d2a1a2c07b864b008101ae5408633142a1fb44e687990d7a04fc1ab40578f02157415982d715c62b6c1c883710de624cc1bc83730242170402587bb0a2607740b84055827a0b5c1c8844d13da038c0c9827501ca2eb2028c71b098a28cc042829d0b110106035814a807304f4206840f17260aa2017c00915c6037416282c70c0d00a600480e115b5002657182b9000e00240148f0d0b1a3b6c79b802f0a66396c54086511c1a002c77680211d3231d41fc84150f0236147378adb19f6234c1ef841f00a216640b587a100ea00e42ca84cf1c4210841988b890742343c319868b00822552028cc7507f233ec1ef841f15b6234c786858d1db614cc72d86511c1a3bb474c84151cde322428080510662388415f8ae280831434020405187be2a045c483f10742327c64e814f1a1e17cc02840418bce151a014c0091e6e00bc00380211b0a2b6c67d80290a6639bc72d8ae30f4227642808e0d18ea0fe420a83df083e1c2c26f8e210e7e14743a68f0d02d6234c16b8a81102201041d08d0f0092015a014cd851c1a31d41fc841519f60f7c20f870b09be2b8c56d88d300123cdc010802f05ae14cc72d80071502002c36d8e6f19120e4478680290b4216741d484231266276471088110a021cfc28e874d00820c541d08c9f193a14240a78d0f0b7217cc3cf8633142a08d426e87950576015202bc6db100618342ef89ac80ab1154396404185ae14cc72d8e9917122c5c5d38af9166e39ec7488a6507e61e1452688d70ad638a470a8049145900a67868c891b0a383463a83f9082a33ec1ef841f0e16137c5718adb11a6002479b8021005e0b5c2998e5b1d321e0473789d9080a3884280873f0a3a1d340148ae3000e1e0450a89f918021a2c0208965076613743f683250f8501065718adb13b2285420283910876002c3c0866910221124227817b0302060c0bf82c716c603c407788d9055201ac1b2805500ae1a3415d8513084219840a540299a1e0e845c48b17174e2be459b8e7b1d2229941f98785149a235c2b58e291c2a28b42db80db193a010406f807d15850026004858d1db6001c1828ae3005e3834776802118ea0fe420a87811b0a39bc56d8cfb11a60f7c20f870b09be022c2b6816b0f4228fc01c8f0d099e22dc2ca80751c4200043e18d0f074200a2045cd851c1a31d41fc841519f60f7c20f870b09be2b6c46980090b1a3b6c003830515c600840178a811dda39bc6448f0d057e38842808029062a0e8464e814f1a1e01ac0284075857e2b8a028c63312a900a62998e5b1d322e2458b8ba7097e14743a6876f0eea2be459b8e7b1d22299450e8ef51e0a18e429c83dd16f218547808ef11dc2293446b856b1c5238540ef8a2c8013121c57183af000e0c1416b8a8100161b6c3c08adb057e132c408802900a215b40b587a10012) (ReplayFast.packedGroup 6 0x18cc09bc4f50a7501461c7805080f301e457141219db6037e77080ed0332038c1ee895101bd03de1ee80ed01ed045656d8469025a25f40b4851309c5029e50d811502e901e656f860915b608fc3b981bb0de5003e57182b91cb631d41fc8d4701461a940908d85014e22fc5d381370a3a003c572848d032e2b7401c814505b213c403c8923101a03a40af8165038a070c379407995ca1ddc77687d30b1a39bc3e38e990a66143c76d807882cb2b743198a150f3e2b9423a8a8d104e1fb4525879512ca11da0afc00f0eed01e678680788243003c57282d90ffa0f140c2400f801e2b8a040cc7501022dfa007c2b9001d0476239895b0239047e4af89e4801f065c0078aa90b4a004456e811f07222b6c0a2879f0dca04840078197023e1b945548add028a1e7c340865702be0eec3e380fe82bf257c16f8c3682431a042dd83ff0cae257c16f8633150204ec61b411f95ba065c0078adb047e047c0a282df09b2257c50a801112462034074879f07fe18cc54087f3072227e45128795067e12740d9852504061f0c0fe8ab2823f003c0cb8b8f15522b7440681450f3e1b9456d8ab112be0b7c3198a8113ca186435e890903f226b2030cd4718ea1a946a78d630242045c08f88af00c104866a386a51a9e358c68683a115ba150c35c812080c3184c0304121874a2c6c312411d88e612f4457854316fd036656d81a30376061a007c2b915ba31d41fc8d470146039435288bf032e003c2998e991cb6388470685010fa61cd439f8e6f0a3a1d3408e8add032e003c4af8a1502421d843b3875d18860362090c197001e04840008add028a13644af8a150f3e18cc5408adb031e2ac4408893301d21e52090cadd032e003c061411d9b0a2e9c01c8869023a2a9454f8b9b019904763e98f0d0241033656e8f0d028a257c776879f07fe18cc54087ed0a7613d456d80cd07220c143f68add142a082c09d8b6104a61f0c0af8b14819b163408e8edb13062624096843b0542033443881650e8a2c54012892b17c904862c6895f1dda1e7c37283ff0c662a0434087ed0a76195c3a2839115b616ec090813b8fe60b5c50a89f904160f2419f89570f2a0d34236800308aa08840938a5c824304ec17a868481b32ac456d40c392be285437283ff1502279434287ed018618740b3860d15622b6a063c6e512b2226406c859a8103220420186b9023e184a007c2b9001e0eec3e380fe801f2b6c0828d0d18ea065c67d83a101022b6c3728add0f3e14cc7378e5b07f2351c05186a5117e039470687351c42140439f851d0e9a3c3474c8d4f1ab6358c0078d85174e00e44348a6507e605c40258e631cee293c06386c90d8a2f5c0858add0a461b943cf8811142a18344ab856f0bbe079c6144105827e06a2063cee301da16340778104801f0e4404982d7047e02d43048147058a1bcc1b982c7037604841df800f0476251452e863504d6069c0638223178e2eb2040c2d715b6020409f835681032b740cb860b028a13643cf808083530b5c1ab41a1949e0682040cbed0f8602020d0cb990b1a0522080cee101da06640d08100834f165c2238430834708fc24d843b00d208fc096867f009a0a3a0d0c58d1e0904960778124813305c467d8098832f065c57141998b1a03aa0cbcadf0c122b6c11f877303761bca0c9c7ed0222294a040cadd142a257c040418f85ae051a0c4c6130805061e24d87cd0b8d06063f68180830b1824379418395be08fc11841818846285426e4171842a05c20bfc623153a0f840bec509169105ee457830e82ef1dfc20c41759a8e0b6c58d857a82e714cc0a641719ab6358c54e84090c4504ee7378533027505be7108e0d15f2012c0b740bb8a3602ea0b7ce1502aa058408e413b8e9a04ea0b6cc2707c6046a0a5c14b07bd04f66028e1502aa38a43b7856b0eea058409e41598a02145209dc76f027504c6299875717de0f8c098412581c604920a6c75717de04720a5c9430dd9016e0a1894300b501e63a688690ede01e20a4c77f020904060718100827b036c53283dd103e034a09dc869026104de71085010e7d04c63ba8a6501c604be40c8125876a03de78280f6823b1dbc532811b8eea2064082c0e31e0a04061ee80f78c72037a078ce8d06bd03be1f6877a81db0fb477b40eb943a1dea073c4150e1d039620a870a81c73cdc32040df9e6e1bda06dcf390c81034e79c86f6819324cc4818370818703ec0d440bb90b204c2007c00f0ae502c607e858880a3112c028403b80762b7a03ac07507cd02b644683d68153070c08e409980ea1042049c43f05a9022e0e18bae80f70354132407587be0fc2032c7a10b3201d2004c00915c5016e0328b9c80973834025403390ce016a006c94b10b900261ea82bf000e0dec04580dd05c2153c00687f10d9e2b6c26088111422109c43388630c0202543cb8093013200bc01980090b6a16cc092400981160374006842710c6001c3f884c114221b3c04a8797012618044338a8b005200cc03d80090bd21ca430b864b05ee079446089651232132c20988231331026654585ef1376193c0d787170ae21fd2045c08b005d025654581b10235024e5348a6d09ed024654581b1100e023a045c90b15522a9c4878aa112260afc0038a85001a2a2c36787f115b6109c260827f10c6024403d809312ca14ec315808b0ae2)))) (q (q (ReplayFast.packedGroup 6 0x12fc5e5874d1d3229941f98775095a128c3728a8d12be024c17080550ace010c36b86350116042a02acae311a63224786858d1dda396c1fa8b991e0a22ec0668ee11dc63b6c364805509961b145b48b4f17ae0f845bb40fb8dca2a3425184ad0722257c04982e10f3e18cc1518a15156e04ec1a5824b123a165c33440d99662018200bcae3023a28a44af82e101662b6c53f80d901061b94408801706760cdc4978933126204144cb86f30fc22d1431a83890a76104c50889d10be1005e56d80d315c6036407c87d30fe2204407485330a0231d41fc8d47013238345a98d8509be020c6ad805b174e12fc7108af91796234c687814b1a9e358c03481590eae012c53f8e9912be3224786858d1dda28a419d8cfb00f22f5c7328bef14ca0fcc3ba810501023b6c40c8f05117603347708a4f0d8e396c00b8a6101f5047617083c502171bcc0338c2a820b02bc32940fb94fe257c2c68eed1db6206478288bb019a3b8452786c71cb61f7c100819f186502065718405087623cc163808081f30afc57140d996620182069c53312be02cc5718adb01260b846448f0d0b1a3bb47068c7507f2351c04c89231552004473780d311a62d4c0418d851ab6137c37282e51502016c72d8ba7097e14743a68501101a03a406c82bf15c50366710803910d2036c687814b1a9e358c034804b1cc639dc61383f30eea33ec03c8bd70d8a03c45cc81771e0a22ec0668ee11db60ebc57688f900aa132c2568b6902f62d1a069c0b312462b8c56e86e5101a03a406980d881b71e7c3198a150f29036650a895f150218cc3cf86bd168d034e1638225157501a66448d4718ea05fc3118069153902ce58f8ada810708940418391157602cc33840cd9dda163446e40c38c121bca03dce5b1cc62b9403d814d15523a62034c06907c101ee72d8e630eae01ec0088e990261029e05a8267058e251202dcc8918ea0fe46a380a3117e2c8c053805b00d3048c5b7404d85ae126c5df887d055900960268069005620d401240a787f2351c05188bf164605f402d40059a8e32240a18d4f1ac631d40538a9d090200145a48509080502b66a38bd90185029e0a18d4f18ea358c54e84810246062204cc0a301c9020631a88d880f739bc731816102d101e66a38c7507422dfc053406195b601e40078b1f15c9003e03c8add001e1f4c3bb8ae2801f01e4571877715ba285400780610cde0edc06c892f101a03a42d2863300f22b8c3cf814515ca0bb41c884f1010225941d78b4f0f2a3b6c5118a8d00f6195c3e180f9015a15540428b5f143d02065728ae30f8e1fea03dc0d90a0231d41fc8d4701461a9445f80e51c1a1cd4710873f15ba2b6c6868cfb0742353c6ad8d63023a2be45e5858d1dda01e47868e6f0796322429980810e9a18940258e1502c20f8c3ba80db07ba034c31c8f051032307c5eb80cd0215018603c8ae505da2b8c03083c50f8e1bcc0338c2a80c303642808c7507f2351c05186a5117e039470687351c421cfc56e8adb1a1a33ec1d08d4f01f6356c6b1811d15f22f2c03c8ae505da3a64319858d142a3bb4786879f062602642ec8a8d0cae1f9c3f6807b07f60edc76d830b0d7a04f464484f300c2041c1d240fb80f213c2030cd471a1a31d41d2814f00c1036615c8ae281332b743cf87c50a42285443d86330bb202643f387ed1366292c459819081332b743cf87c50a42285404c85d8819b11946c2409986261fb45468a4b16c101ee5718ae50f8e0b2a03cc00f15ba01e4571879f00f6082404c80cd0c16187415a862d0b8a122c04282c50f8e2e4437940cd95ba01e403d800f0412051407a40c388e6177425e4099828a060403b407b801e01e403d8ae3125e2b7406680c315c60b1c04c40cd95ba1e7c3728ae3019a0b1c04c40cd830e0302061c6e50f3e0ffc5408633060a00042b3820b0d7a25543e1874b0abe054a04cc2c50c0d01ee56d809915ba01e40a286e5001e0e4406686570eca1d9c4bc807b018604145b940cd801e01e404c8ab107221b9456e879f0182033407d80fd02410336007807901322b743cf86e51562030406c8171019a05143748add0f3e1b9406083910fbe298450a8a810c66159c16b89f9184222cc1c286bd154a1adc21e87f682431674082c5af010a063a06cc0d915c5030656e8a15189102660078add00f2051404c80c1020a195c3e18979073e163a082c3cb01332b7403c81450dca003c04c865712f21b72066ca9f0d1102660ba8e0d1c4231d41fc8d4701461a9445f8d85174e2be456e8d4f1a1a003c67d83a10132012c70a81610a02039439a873f179605544978079028a1b943cf8f0d0d022aa474c8a6507e603340828120819b01e456e879f0dca1a045548e99153e2a940ba8e0d1c4231d41fc8d4701461a9445f8d85174e2be40258e1502c2140407287350e7e2f2c0aa80cd15c5048609087df15ba285454086330dba257c3e2820f11222acc4c78989139a2104425883a820b3a640ba8c7515ba351c3528d4f1a1a33ec1d08099009639bc5718533149e39dc7328bd7020a042a07aca6101e9026664486230132327c64e81070be6150a0c7ca61028a24bc3ef861d12f2157c1f2418795c608941638aba830b091417c8ae3027e1bca0bac2b915c505667108c0502b20ae40254171912e05b6497881101d105a673b816c82bf) (q (ReplayFast.packedGroup 6 0xa0c4a08926802b2b8c00a83af116a000c01d80bf15c600541658a9f146a2e6c5528027006a000c01d80bf15c600541658aa5173628d454f802705c228f41d7804101c22b6a020c00b060a1fc456d8395099602040bc83ef015e03245ac403580d22b72013c00705c62b7430f879f063203ea00ac003017e1e0401d8015006a2a9451e8a35153e182c182804100b62b8c01382e10371016e03b87f10aba022c5014041800600ec05f8ae3004e005401a8aa900b60c1402f82e10f022b740208add04de0b8403888e70fba11341398705090a0b1456d8beb1826057433c83708083002c039804102d6020a02fc3c505c20d5a02dc2bf15c500d6013803511f50106162881115ba09bc21089d310b2109c50b892d01e619e41e78ada806b2b8c01382e1078a0d5a00ac02715c6000c05f87810076001c56e8035008213b400a8aa5147a28d454f8305000218742ae8b1509ea082c501401585da009c2598ae3002a11d4500830d1855010601385c515c500d615f8ae2804f000c05f878100763c3406280270082016c3e98add0016017c0688adb0c16234c03f8cfb006e322472d80350b9e022202fcae3023a1fea01aceed0b1a2aa474c8edb0a0238847068d5b18ea0fe432880e70fa62b74687814b083e00d439a873f0a3a0e845c4806b0072010c3b78775153e2a9454586cf0eaa1d9c4038d85145a012c731804d14ca206478288bb019a3b8402a8bd713c6053c3098c2d004223844f88c0c80b72b8c1dd80fe8083009c05f80030d9e00ec0038add0f3e02443198a1500822a9451e8a35153e255c0af89c90e4e1c8402f40418076031400180bf000e2b7404880270f3e063404a8e9905c23c34571805b1022010202dc58d1dda14047108e0d1ab631d41fc80030ca2039c05f80070d4a107c01a87350e7e2b740a28adb1a1a3b6c01d87671b0a33ec5d383a115f22f2c058800715ba2854319858d1dda14047108edb1c1a016c09489951d3222e405e813c816304f464480b314590256489890b1359024657183bb01fd009e06280bf00061b3c01d87590b3a16843b180c1012a030400180bf05c22b8c01380690a21009e00180bf0d9e00ec3ac80c105c22b8c1dd8a57100e02dc56e80271022274c0798090812b1f4c3d585cf0fe2025456e8745073e02c400587d110b2109c39b8289141624e4464828715d1030606285011c42356c63a83f9000619440738e0d007602fc3b48d8509be1cfc2cc8c890b4a3a643b185a10b3a1d641708f0d0d9e3b6c571800707520e4456e86a5083e00d45d38af917960304408800715ba1d8c1dd8511095e28fc12f847b05fa034c3a240c19dda03042c687ab142a04f45a78a2d0c261532069c7f312e9031615f8ae280830b843c080070082300456e40bf963e2b6a045c4f5162900ee01d8ada81130c041554073882e104c408885880d3182c0a2863d098e2ca430e403b80760364001810500d201cc2578ae305da07fa039cae300020bb453184ed12be187403984b3182e0ffa039c60d02ce27f201dc003020a2b7406c808900e6001c53f87f1060a2d4c4af86db0f021aac3bc803b018a1c3450589c513a2250416981370b8502260398ae3077612c461740738006041456e800701b22a0c03980890226045c31589548113204400180d905c201cc4af8069020a2b7400580070fe22b8c00083051506343c3c08089075e132c04084c1026a0e2c057894901e6022a044c007001601fc6448e210a02383463a83f90296107c07280350e6a1cfc2b38e5b0a3a16347868eed1ab6004474c88d31db62d4c6c28ba719f600e41d0804317121dbc51687750096398c0268a6510323c1445d80cd1dc201545eb89e3193e32740a785f301a501fe18280d10fe21b6c3c0816b129603e404482fb073d01ce571800301b22b7408282e10206001c16287dd0776113400886db0f0207ec05f807304c208ac08340738c36057431b867900e60ab417084af0722115403f82990691041e1c68596820b2c7c56d410388fe12840db40fb950218cc36a895f0dae14ec2868811052903e643084210206251a044c08910ba1e6428f860281b32b8c08e87fa81a70abc22f88c5004101061c880b5000e2b7450a8145028e0b1c49980e901a60c0c18b82e90d9e062c319879f0081034e288852d02c9033e73785330a8902ce63a86a50a9a2e2464f8c9d020e17cc2a140a98bbe136a045c0cf16b101c623f807080d30afc571406795be1e7c196405b92ca1eac2388a8d0615015636388a0809b14cc5f740438a661d5a001c00315c60eec07f400395c6000c1e282e10215004e4ea8b40800713943fd80b3000628a45468ae315b60b8415f88110dca1e840858b450c6a125c36b85df0111000e57180030ff60f1437980670025005e4f8860e80070b847868ae30b1a3bb40598adb1c1a31d41fc8d4701320e4429980d31d320474514801709ca39bc6ad80d911a62d4c07c805b1b0a388439a8ba70a022be425f8bcb0e9a204407d8d0f0296353c6b180691c2a012c0b08a6507e61dd4021800301d224bc49983f506e20b145cc86791e0a02a445d804d158e0332021c58d1dda383456d80b301a6005c06c8b531b0a234c571811d1452139407c80fb1a1e351c63a83f90296353c6ad8d6300d2385402d8ba71c422be402581610a6639bc28080990e6a) (ReplayFast.packedGroup 6 0xcc0408e5b00723c342c68eed15b6234c6a78e99000633ec1d083410096398c012817317ae3b6c01e812d11a6019416b80b11ab62dfc16d8d6f16ea0754356403d991201e416b80b11ab500ce01a8073001e113456d88d30a02388463a83f91a8e0264706805b1b0a137c39f80a31a1e052c45f8ba715f22f2c6a78e9900ae396c01c804319f60e841a0804b1cc6013453283f31e1a038476d80af1ab600cc001803500e6003c56d844d00ae02bc6ad8e5b1a8e31d41fc8d0f0296353c02d8d8511a633ec1d083410096398c05188bf174e00e42808e210132383426f873f15f22f2c5728a83038215e402f803d17ad00ce6448079006501ce15f8ae280bf01340218e9914ca0fcc7868e5b00aa00942c68adb00fe3bb202dc0030376030c571404595ca017c3414035806a0afc5714035922a0182019cbd700b5000e0018ae2804b396c0394003806a00940018ae51552037456d804500062b9401a802515521b943cf82bf001e051401986810cae124c03ac11f15c9014e56e826f097204e2022cc7507f22b74687814b083e039401a80250b4a000c5728aa91246383415f8e210a0220340088e6f000e351c6a788bf010616344af82df0e6a1cfc3728a8105ca279422284251cb6227c4848a550a66147456d874d11a63c340198d85148e2e9c2618cfb0072109c08483a110d2011476d834107c6012c7318e77019e03ac03a804101e23bb4362845d17ae356c03c8c89012e116c2ed805280832b944af8a810dca109452a8aa90b1a11142618f0d0212022a01dcd8518ea0d0405c400d8fe21e0402080f9001900ce05a8267047e08e2012c00315ca00d4041803300ee257c54080250f02001c06e8add154a18f431983ff028a057c3f6899d0e8a1d02012c39100062b9403b858d1dda0b5c01a86e5006631d41fc8cfb07be107c0728adb1c1a351c6a788bf0e6a0afc710800f0a02024439f8d85174e2be45e580250f3e18cc1ff81450fe61f9c1e4834d1862012436e897906220ad46154025806639bc29982bf0a0238847068c7507f233ec1ef841f01ca351c45f87350e7e2b6c01a800f012236145d38af917961d34469807700062b94540895f0026353c16b86e51d32343c1d086231c2a012c0b08a6507e600ec5eb80b307ea24bc26a86dd11520ff401b8f0d002a01ec129843b025a126c6ad8025014d02ce001858d1dda3c3402740499e1a39bc299874d0122361416b8e991cb600e44348a65009e0fcc1fa811b00963b6c54e8d630092356a053cc8900f101de01a839100660b5c03b8003057e2b6c0578ae5000e2b7431e81450f3e298c3c086e513f223ac50a80d70c1a255c35b81670dea0d4c155839f00421fb4088810c80ef2b6c15f803500ee003a048c2c5014d02263a880368107296c4fa878a80ff03bc78680e101c63b6c77080f680f73c3474c8049002900ee2c68eed011a3c3401d40759dc203b42c68124807b351c56d8add11a633ec63a8d0f07422dfc16d80791ade35c464487a100ca0504109819513d900ce04887d3000600d404880811cb62b944af8f0d05ae16347768a8318ea0fe467d83df083e039456d8e0d15ba343c46983a117122c5c39a803d0ca2002c0878083119a232c25f851d057e388401c84c100262be403f8003006a043c46180210c2638344698c7507420f7c5c483f9083e2c5c32880831c422be40408e5b0072039439a84bf0a3a14cc5728f0d05ae16340198c8900ea38340448d85153a3854025807b00923b6a03fcd5b1ac614cc70680891b0a2a7470a804b00f63b6c03f84ca807b383463a83f919f60f7c20f80e51a1e0e8456d8add11a62e2458b8735000600d404880810a66396c572895f1e1a1b9416b858d1dda2a0c74c8d47015a022425f8d850a3a0d0470a84d3007a010c15f804b0fe2398c03d804d1db629941f981a10d8e2f5c0588d5b16fe01e416d8c891ade35c44578065140a084c50f8635032a285c4f640b182320d5a048cadb006a000c57282bf012201a403b800e81232b6c03b8adc80af1f7c0488057016100ce53187f105ae257c4a5816b009200cc408885c80e7015403940b195ca082407a40af827e0894379409195ca2984099408b81c63b6c097405792ca015c61e4089816a099c33e407195ca22140388a8881072e9c0358ab11b0902065728a7f12be298444282a080ff0ecc085407785ae042c1df87bc80e701340218a6507e6163401d405f9762199202dc0550201013e53283f300772e640a4403595b62b7c05a8182804f2b94531804e802b3b6c776858d02dd000e01a8015000602fc01d805b15b6017c013862700e628f40c2862913d101ce001803b017e005401a805b00be009c47d8626804f001c1768691154a28f451a8ae31616009a02fc035075e2b8a02dc035002a000c05f803b15ba001c02d805f00e628f451a8adb0fe22b8c21d84cb038d01ce0398b0f006901ce0018add017e016c02f800b0076005401a8ae3000e1b3c54582f7036215dc3aa8759060201cc0d28ada80e7016c373803480e31e0401b405f806a038456d405b806a0ebc57140418d9e1c8c315871e806b000c00a803500060b8400a86170076259457183bb13aa2ab45498a8d002500d609587fa804f2b74367879f004e0bb4244841c804f036c182861f0c662854286851b0e4e1c8429d81570cbe))) (q (q (ReplayFast.packedGroup 6 0x12a436a83d511d5006e57286550042006c5758024802b002c5718adb02560052005cae315b6002c00acae515fe0bb40098add005e00a437982c70036074400b8646801700ac0098add0daa2b8c408895f142a2b6c01783d5004e0054276800a80572b8c2178a810daa2b6c2f6801315ba18cc57180ab048e12a401783d5004e1af4047801b012a2424108400b95022aa406e873b0002002a014c1d3013900561238a81013e004c56e863304660ce4254802d152211b43ca86010029005e50a880d005218cc367879f151a209c30f86bd10061f9c3938721055e26b42c189cf002d0096367861e802b021405d4013801213f2007cae30572000a006c7ed07f5002e44f83fa800f035407e8180800b069c571400395c6001400182c7058a16fa002cae300061f1c5728015000e002c002806880172b8c0028007002a002c2ce85a115ca01f402387630885002e0038015001e001456e800300562b6c019893b00163bb421d8d0f18ea33ec1d083f90296234c5c48d85145a012c5728a8300e2396c7318f0d1c1a388420f822900d62be470a81510a0219446ad80e70e6a1cfc5e580111d32257c012801317ae20440068c8903ba16b406540339c1a003c7108c7507f22b74687814b083e08a40028cfb07422b6c4698b8900d62be40158d85145a012c70a8151002a001c5728a8300e2396c731804d0a0219446ad80e70e6a1cfc5e5804300223a6453283f31e1a034476d80df00aa2f5c16d8b1302e604ac7768add15b6234c67d8d0f1ab6001c00a800f000a000c0e08c7503f60f0431f8c890f420bec0328277073e00fa015cae3000606ec0de86f28043074c0e885c6800f001c57187c70005001e0038ae3000610ac16385be800f00140078015000e2b740a28ae50c1a1e7c00181c10c662a0435e8ae5150218cc50a8a6312be13b406b8167133a0e7c0c9401580062b8c56f82c5058e228a007c2bf15c50016001800510ca2b92002c00f000a000c0e08015001e0014172401595be06fc44586dc801f2b8c01080150f3e003c0a280051552020c2d2880d00c2248c00181c10056000c0de81bb0de500ae52386810cae1a5c3458493123224d402b8045099a14a44f882cd0e6e25cc4bf84d6804300540078061000a000c0e08aa90106169401985331cb620342808e21124639bc63a83f91a8e02640518e0d1a1e052c6a788bf0e6a1cfc28e874d15b6234c0108eed0b1a33ec1d080ad007221a40158003037a06ec379402b9b0a291c1a0804b1cc6033c1f987750082070c0e286f2804300cc2998e6f1cb6003c68780611a8e31d41fc814b1a9e005456d88d305ae0e4456c80531ab600d401d804b1cc639dc6c2802b17ae1b140788e0d1c42028c45f8ba715f238540b0850101321cd439f851d0e9a033c1f98ba3004100ae007806111a6001455485a5101a248c0748d47000631d467d83a100f22dfc64482db0dfe35bc46d8b7503ae27ec0154035800606ec0de86f28043003c030805700fd0056007891500c1003e15f8ae2800b000c002886515c900160078035000a2b8c0198003002a1f1c1ff87f30c66257c540853b03820b5c0a2820f0fbe24bc36e889110e225ec1c889f909c60cf4286820701b500560028e0d18ea0fe46a380990146003c67d83df117e1cd46a78adb006a2b8c2808e990066000c0e08add1a1e234c1d080ad097e005415f8ae2802b388457c8bcb0ace022401b83fd1b0a0d043e3877d04a6159c786874b154a257c04187df125e2b8c36e80151122058c08a85130a62138c4bc839f13e22b9c1808863108e01b2007cae30006003c3e38ae4801f31d41fc8d47013238340018033006a0014571803d1b0a137c1c882d71cb614042c68eed0146257c0108e21001e1cfc28e804f13f228541ff8b4f0fe60cf41a28adb040e11b41a68cfb1ab630c41ef8b231a9e2e9c024404f80062b8c3e380330a6639bc0108e5b000600d40028ae3007a361463a83f91a8e028c0078d0f029622fc5d3803910d2353c2808e210132383426f873f0a3a1d342c68eed1d323c3402783f500962b6c4698341074233ea01ec1bb0185008615f8ae2800b2b8c00187c7006a00f4019800303820b5c1c8850118ea0fe46a380991c1a016c6c284df1c421cfc3bb80a315b633ec1ef88bf174e2be45e580050dba083c448802113f2187435b82b5060e0b1433c8526804300d4019803d001e2b6c67d850118ea0fe46a380991c1a016c6c284df1c421cfc05183df117e2e9c57c8bcb000a03840b6800303821b746a78edb11a6163474c8e6f1a1e0e841a0853302b2012c0aa88690ede299403f808d17ae02bc4538d5b00422dda002c05b1b0a31d41fc8d4701460f7c45f8ba71a9e00d400780e11db6234c2c680330eee3a6473780030382396c29980af00721d346ad88690ede358c532807f07ea012c54e8341000a048c45783a1011e02a4687405b95c6000c0dd81bd0de500d601a891500c100d60018adf037606f415e403395c600d4019800303821f1c1784057800607140e18636807b0afc571403395c6000c3e3805b006a000c0e08ae501062a0c30580330f3e031c0a287d315b62a9457180af12be18cc50a8bed12ae245c43882a7102206d2019cae300e614047108c7507f2351c04c8e0d00b6361426f873f014600d40078d0f029622fc5d38af91796) (ReplayFast.packedGroup 4 0x2456e800f00461e7c000800b00262b94554895711d61c944d68909121a16c43788ad48003002456e80230f3e2854042836f06da003c000800f05661bcc00282b302ce2aa403a86f30992003a002c4c915c90006000800512ae001c540819d07f61f0c4b68456800b2b7450a82c715ca209437985a7056a00342ec40018eee004400787770dca2a04554800915ba1e7c1b7836d00021f0c0028017063e284c3e3801c800b002456e80010f8602141b6836b0d6e003c3bb86e515022aa43cf836f058a0b1c02289111716095411d801b077a0012000c7770dca2a0455482bf113a00040224009802a2b94004800f0992026c3794015801e0b943728a8115520b5c0128009049e01bc1bd80a10062024c193834f069611540938087002a0084052891d0031007615a862d09321bca00bc01715c60ae4001401795c6002c56d84c9002d005602e805903e5002600480148033007c00e8019049e049c0f9821d0c3e1a3a012c95f14f1008600f801d0336056a00dc26b00a100161a7834b0009005e16382c511461bcc175806314410026005800915bd005600182b915c5004e57182bf00162b7c0048add07aa005c0098aa9058e2782009c00b15be00240338adc80172b8c15f8ae300262b7456d800b0e46005400d8adb0016004c56e80ab048e)) (q (ReplayFast.packedGroup 2 0x2b8a001c00305722b8a000cadb00022b7c0078241037606f43794001800a2b94007800915ba00041b682c7000e002c002877680172854011809b0b4e0c4c2ec8a8d0fda167a003c0090c662b72002c00915ba0004011860c800300043728001038202141b7836d001e2b9400985f509921bca000c2bf1022) (ReplayFast.packedGroup 0 0x602840018c3b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000a00000801000200000000400000008a008000020040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000a00000801000200000000400000008a008000020040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000a00000801000200000000400000008a008000020040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 75, 85, 87, 91, 122, 157, 172, 183, 205, 207, 229, 231, 234] 0x4a00000a00000801000200000000400000008a008000020040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
