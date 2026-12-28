import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10f18d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1cc32855) (leaf 0x12781e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x114197) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722d44c839) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c678cb)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1181ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x20230440841)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f861) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11018f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xee1d439833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x13623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x106151) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xbf57723a)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1822844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x10e1f5)) (.fork (leaf 0x1da2b45282d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a23346288d)) (.fork (leaf 0x10c16f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1171a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1111d3)) (.fork (leaf 0x15224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xba56d236)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c64859)) (.fork (leaf 0x1a224447889) (leaf 0x131832))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xde19c17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234467891)) (.fork (leaf 0x102a03) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x1422744d88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63d479873)) (.fork (leaf 0x1131a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b899) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc357f23c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10e1e9)) (.fork (leaf 0x14227c4e891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x17e2dc578a7)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a23346588d)) (.fork (leaf 0x10416f) (leaf 0x124898))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c53867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb8569236)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x11718f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x112a23)) (.fork (leaf 0x17e2c45788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758e3)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x19a2444688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x79072)) (.fork (leaf 0x1e22c456831) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xc157b2f4)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c48821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x104177) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021c437831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x133836))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x1622bc48831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xb4561234)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45a839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12620c09803)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xc4d82302)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1181c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c698c7)) (.fork (leaf 0x13e2444788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1da394568a5)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d633c6588b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822c4578ad) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x139842))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11b806)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227448821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x11318f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a472865)) (.fork (leaf 0x17627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xf61cc31833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10e195) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10c15f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x13a2444688b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10c151) (leaf 0x6a054)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xc05792f0)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1822844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1ba354668c5)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c437869) (leaf 0x12581a))) (.fork (.fork (leaf 0x109147) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba35469855)) (.fork (leaf 0x15226444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x87)) (.fork (leaf 0x1822c457831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c4b81f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xbc5712e0)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23646b859)) (.fork (leaf 0x16224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x116a2b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4781f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc3d802fe)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c63897)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1722644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0x108a0f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10e1a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e635c69853)) (.fork (leaf 0x18628c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4d897) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb956b236)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1101a1) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b859)) (.fork (leaf 0x14224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x1f61ec3985b) (leaf 0x129822))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12689c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d1a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2744688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x10e1b1) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11e88c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ca38c62865)) (.fork (leaf 0x1762744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3446684d)) (.fork (leaf 0xf61dc3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea35469855)) (.fork (leaf 0x13623445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x102151) (leaf 0x5702e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11d80a)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc59897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c71867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c728e3)) (.fork (leaf 0x10d197) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459833) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x11f88e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10f1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b897)) (.fork (leaf 0x11218d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17a2d4568a5)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xda19426845)) (.fork (leaf 0x17e2dc53897) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x12622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x110a1f)) (.fork (leaf 0x1622bc568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11218f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1762744d81b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3346288d)) (.fork (leaf 0xea1cc29833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x109151) (leaf 0x5d03a)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xbfd782ee)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2782f02003d0740d01601c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e27c4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x420740c815)) (.fork (leaf 0x1722d452895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d639c71863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c43786d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be2844f897) (leaf 0x13a844))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xbbd702de)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16629c51883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0x14224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc53897) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234467851)) (.fork (leaf 0x104a07) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be344678cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1161a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xc357f2fc)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1101e9)) (.fork (leaf 0x1822844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee35c698c7)) (.fork (leaf 0x15e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2cc52895) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1de39c578a7)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ba3346584d)) (.fork (leaf 0x10716f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc56831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb8d6a236)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b899)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xda19416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c64851)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2c45782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822e45b899) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3746a855)) (.fork (leaf 0x15a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2102202402803004)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11e80c)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b42682d) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19e2bc4780f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x106a0b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea39471865)) (.fork (leaf 0x13e2744d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1de39c678c7)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c62855)) (.fork (leaf 0x11e23445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x5602c)) (.fork (leaf 0x1e22c457831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4781f) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xbdd742e6)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10e1ed)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b23544c859)) (.fork (leaf 0x1a228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11f80e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14227c4e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x15e2444788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d4598a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3945a8a5)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1d633c6584b)) (.fork (leaf 0x10116f) (leaf 0x124818))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2dc53837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635c69893)) (.fork (leaf 0x18622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1622bc56891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x122814))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844e821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x11518f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1422741081d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1111f7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239462865)) (.fork (leaf 0x17627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a3144684d)) (.fork (leaf 0xf61cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x6b056)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d81f) (leaf 0x128649276))) (.fork (.fork (leaf 0x105169) (leaf 0xc0d7a2f2)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b43284d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844f891) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ea3946a8c5)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c437851) (leaf 0x12589a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea354698c5)) (.fork (leaf 0x19226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x4e01c)) (.fork (leaf 0x1e22c457891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e2844f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xbcd722e2)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11a804)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11620c05803)) (.fork (leaf 0x1762d4598a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xc4581300)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4e821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x15a2944682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da344668c5)) (.fork (leaf 0x10a16f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1111a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e29c4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x13224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be2844f89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb9d6c236)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x1422744d895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb1d5c2b6)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1111a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722dc54839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc2d7e23c)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744c821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43a869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0xee1d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x10e1dd)) (.fork (leaf 0x16a2744a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10115f) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104151) (leaf 0x5a034)) (.fork (leaf 0x1622b454831) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11d88a)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1121ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2cc53837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c728e3)) (.fork (leaf 0x111197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c69897)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc658523e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x278a142c63d0c6909ee797815d1e61045e052811684f33bfc78089ff1402050207dcad9043e03ea13ac0fb15b109ce3d28ae284cf05043fd88f881eb2b6458c80f4813f027c56c42659cb239ba130cec702b63b2212bcf4f04ad097e10a891484bb2d4c239425b8eb62b8212cc81301da2782124c2491eb1095e1248f5684ab27ac4f48af484a72b6c3d2825195b61a6c0638698849f3bfc1eb8f0084973d0c2428f4484933d4c0af8f54848702c434c41af835e2b7211fc0a90192050211dc89f11422bd208bc117028108e64488b9f111d085e10b8ae4813f027c570857915cd08de56d87a5046b2b6c27b8a350d310236046856115c908ce1d283ad00a60f4c09e423182aa18ec31a422f92322e7448b422d95ce248c5498912835b06b456e422b8eea0892114c995132e04aa112c8a3113a0502111c5c515ad08762488aa315c10856490821484370bcc17a8128842f043447a8215924a0502109c5c915ad027604e81ee842303fc080813c841b2a345408472841722f4460812a84130d6457389211235043657288f1021a23d2101c2f105de04a2100cf711f01065e0cb8dd083fb065c6e741f9832e37320f6c1971b9507ae0cb8dc882d305a467241e982d2338a0f2c16919c107860b48cde83bf05a466e417182e2335a0eec17119a9076e0b88cd283b305c466841d782e2333a0b9c173197107560b98cb6839705cc65a41c982e632ca0e3c173196107160058ca88387063462841b9831a313a0dac18d189906c60c68c4a835305e4617417f82fe307a0d3c17f1839061e0c38c10831f061c60741759802063c0ba8bf2834b063c5f741a395a2192a0d0cad50a39067e56884fe82772b3c09d419d902e276a0cdc0070f521de43f1419981ea2b620cbcdc50002371a0caccbb0c9232f20c4c1a915b906060c086a0804b0a6401282a082fb2b6c34f8b650d3905ee6138c2902ef157c56f4173995a05546574171999633340a9cadd02a619a4570416b99762cb465e416999b2056466d40e98b462b8a03fcc99192e31ac5938c6c8017002c6498c828017065403f818d18a6062c6228189186a05fc61280e902d605c40b9817702d2002c7bf8f7d1769002e0058bc282d305a45e8417782f62f6a0b9c17717d105c60b98bf882d705ac60440e982fa305a03fc18d031605e40bf818718ce31a462a8c5718a231046218c371862307c60880e902ea05c45f88bf317da2f8403f8bde81d330045fd80e915b106560c6818b02f231f463f8c6b18da064c6318c51188630bc6138b171851064e6368c6b18aa2c8462b418f831e2f740a38bde831f05c45f0418d988e055c624418b82f206246194179831606340bc817502e2300c6028bfd17e22fcc5f68be100fa2f7a0c6c1871825062e0bf8c20831306240c3817d182906260bf8c22830f302c0018c0c82ff30640a48c1a82fb05ac0bc8c0682d705cc0b58bf682e705dc0b98be682ef05ec0bb8bd882f705ec0be8f7d1ef62eca0bec00b178105ee0b48bce82f305ac0ba8bf482d705cc0b58be482e705dc0b98bd682ef05dc0bc8f7b1ef22ec20bcc00b177d05de0b48bcc82eb05ac0b88be282d705cc0b58bd482e705cc0ba8f791eee2eba0bac00b177905ce0b48bca82e305ac5e9817102e63dd47b98baa82e7002c5dc417182d22f1a0b5c16b02e23ddc7ba8bac82e3002c5dd416b979205a65698bc480172b3c5db400980122d8c005416180122d84005415f80122d7c005415d80122d74005415b80122d5c005400780122d040054005800a2c140034159800a2c0c0034157800a2c040034003800a2bfc003400180022bf4001415580022bec001414980022be4001414780022bdc001414195aa2b44578413d95a62b3c577412b95a22b545764129959e2b4c575412780162b3400441259592002a091caad00150486533800a823f298c005411d94c2002a08dc979001504664bb800a822f20b400341159052001a089c827000d043641280068213208c00340fd9042001a077c7ed000503b63f4800281d71f8400540e78fba002a072c7db001503563ec800a81a71f5c00540d18d0e001a067c685000d0336341800681971a0400340c98cfe001a063c67d000d031633d8006818719e400340c18cee001a05fc675000d02c631780028157164400340a98b1e001a053c58d000d02962c480068147161c00340a18b0a001a04cc5450005025e2a08002812b14ec00340938a72001a048c537000d023e29a8006811714cc00340898a62001a043c52f000d02162968006810714ac003408189be000a03fc4dd000501f626d800280f7001c26c800480f3001c26b800480ef001c26a800480eb001c269800480e7001c268800480e3001c267800480df000c266800080db000c265800080d7000c264800080d3000c263800080cf000c262800080cb000c261800080c70d9c004405d84ba001202dc259000901560ad800480a70564002404d82ae0012025c11d0001012608d8000808f0464000403f81520012017c0a5000900b6051800480570284002402981020002013c06d000900960358004804701940024021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0x71a197cce719d109ee642820198b231ba0bdcbed02f505865f5817a8013080400481611ecd00260048f6e8403080413d81611ec909ee0048f6c849709ec796824b1e4509ee13d8f36863f0c7c795824b1e410c7e13d8f3483fb07f41938ec483fb098476841f983f20c9c76141f984c23b3a0f6c1ed064e3afa0f6c2611d9507960f281ed064637ba0f6c32b1bf907961948e0a83c307840f283231bd907961958dfa83c30ca470441db83b607841918dea83c30cac6fc41db8652381a0ecc1d903b60c8c6f441db865637da0ecc3291c09065e0cb81d9066636d20ecc32d1b8507260fe81c9066636ca0e4c32d1b8106c60fc81b1066636c20d8c32d1b7d069e0f681a7066636ba0d3c32d1b7906960d281e5030e330c0ed41a599ce33b20c7c18f03c207640e48cc0831f339c675417b83620c7c0bd81a7031e069419743d389f2010c56b43d19d620cfc75743cf92de2b9a16dc49105b504b60aa816d029604b2180c80d06010dbe0a4854f0a910af60aa836f026604b2142c15505090aee4f489eb057a0aea1e6ca291486288a1e5c1710f990f2656b85c316e6084a1e3cadf0e4e2dd4392405b80b601741d443c595d211cc5aa424384862b6a07ac0f501f10f0e2398ae8877f1d6457043bd8eaa2b821dcc72315bd0ed63908ade87671c9c56f43b18eae2b821d0c75315c1001e00387e2873f1a8456d439d80021fc20aec15d14d9057e0af8ab08737001441740dd81ba2b5a1ccc5c115ad0e5e2df8ad6872b055c2c9439391ee2b921c8c91915cd0e3e4898ae6871b246c573438b91e62b921c4c15315aa19aa1c2c8f515c90e0e001853e82b7056c4bd438182aa04b2070c0e115ad036606c8ad681b7036c56b40df81be2b5a018c147006106ae0d58adc8307060c56d437d82aa18d20f9c1f315c107d60fa8ae083e307c457041f783ee2b821bac69d15b50db634b8ada86cf1a7c56d43658d322b6a1b1c91715cd0d864888ae686bf29ec574422f8e3e2b7a079c0f315b103c60788ad8839708bc57341b5829215220d1c79515c502c656d8139017e02c40d14187839606d46508ca31932325c03f835f036a328403f8ca31906321c638818718aa03a462b435f95ae041c6408c8718e2061c62a80b718ad06d60da8c82830b061456d435d817602e4094435b95ae1e7c2ae822286870d0c4a1832486b31b9c10a435795b2087c02b80f086ab0dd409440f781ee2b62197c32f17fd06d60da8c8a8387070c7a4435183863d1a0bdc17b18550c7e18f8c3a869f2b7c2ad834d95be1d8c391434b9e4a294479342d19c6a0b4471b43499ade1d9c6b8434195be1d84320872686733a244938e8a866f001409e43339b5605c46d442279afa35fc6b78d711ac62cfc6ad41c59c6a229471b41b98ea22b8206bcad701b22c7406b404985422c2414e40478092011c0c4406180c22b620d4c17115ba2b6421b805f0311064e0a68adc831b248c48f8af4831709041e983a882f3091424083a482e710c40b383fe82e32b641138adc82d70dc420283a482d3051c27140e395be1c9c5c38722817b2b8432e87610ea9002e0b5833302d205c40bf8cc902e606e40d4800b02f2062c0c68ca91956064c0718c5718aa326464b8c27185202f42d78ad681c730bc62181c518aa325c61b80e315b107166288c3f189e319463c8c83191d06a60d48c5f038a01fc63a41b9838a01fc0dc8c791922002c655433399ce33c20b5cd051a060ccc679816b19e90cce0bf8cc503ba07a40eacce719dd05fe0ea8333036a32440bf81b918f50cce65381b51916320a0dac17f18ee31d40c9818782ea316a0bfc175035231820bac1b506660cdc0bf8187065e05d219bc17b18590cce18f8c3c865f2b645fd806117f90cb66db80071b710cae6f880051be50ca66ff826f1c010c9e56c8ebb06b23af2125cf1b082e3c720e1c1c31e8a120c7a141c384962ba20b0cf6102c23d8a004cf6900123daa0dcc1a918ca070c18f818b188106a60dc832702f606a2193c31f187d05ee6138adf185205ec0468ad686472b9c6f188191bc907be0f78ae08643191c38f431f986e027c61c431b992e3264312861f02810c667178e431c8a38d471b8e29169e3882189c4eb0b810c460a0830d82ae04f2185c4f10d410c264a7894915e90c1e3b1876104490c165228a2914450c0e3928ade860327fc4f242ff915a050217eca2f14450bee0a9809f0e9e07ba17cc835145a288a178c2e70eee08ea177c8ef15c90bae38e8ade85cf1dec3bf822485cb0b64169813c85c726144c3812a85c31a6c56d42df854200941d683a500ba0b7a01ec211007a036a16fc05302790b763cf879d0f462b5c56d804101b50b6e40b891a85af171c56b42cf80822b6a0a7c14f03dd0b3641f8845025501860308adc85970f4c1ea813c858b0e1c1c2812885832b9447a8b9711ed0afe4788ae4822f2b9c48d811712210af6310862315e90aee4f789eb13d227b40a0861b056f187457a42b19dfe27c478042af927224ec0a042ad87aa04dc1d542ab8c4e18a457a42a98dca1b8457a42a78dc61ba457a424b9e863d141258a8315c90a964f989f915e90a8e48a8ae6852b26444c7812a8527348469b40f981f22b62147c8f915c90a3648d8b7912310a2e40a812a81532b5c05480a70b7d06b656e81af166206b2144c9df1736)) (q (ReplayFast.packedGroup 6 0x1fa188c17b02c20c446b2440980161022201c00b08050ff61a583fc83870d2c0e1431f86960c7a193c34b064d10d60ca84348867065421941f987a207e20fec3d11d5a07f228dc1951db114660ca8eda8a2f16742cf812a8a2b05440fb4513844e350c6a64511944a28ac57a450f8f021df40a040df8282115c40689e081bb037c58380dc896b204c25a450d87162e541c2449f94fa127a285cad9015e03da283cadb073e2e14170450583562cdc0d745039c6a0b4c71b44ff806e0a6a046c08d15bd09a6134826d025113f62b682a289f32b6c27584e98f5e0d92273c16102f60b6468443a19a3606ec3718ada83730e845c781b889c720c441b812a89bf12b45748ab915c507a641a8a22801705ec0f484e31a0e138426f800a89c7069400544e1837633ca0caced313263b520bdccbb197a05ec0ca8ade82f704e456d416189c205ec1e9816089c32b6c0b0804502f5137e0c3817e88f711ec57244dd9932041c64b44db82560a5433182308907120c57044d995b604ac31d849a806b00d401844a595d22a64252428f96e60a3a08ac11502120e2a027c30316e2116a019c033009e00c226bc42b07fd116e56f876108b50c0e56f87610c8a0c0a26ac81713cd0486521812113c9032611780c907710d1e1a3895715c9134e01c8030812302540488396893f25fc1af40a586c2127c1c680a50281134616583a8899f3be421f8491099b3c1c784824f1dde3bca265c7f3073913267798f028383346c0e08d1c898f349c0c7cd09065505d656f83b517060ee203fc17500fe063a262c12115e9130e70a8e288983346c36f8d1c8377346c0dd8d1c897f024c17044bd95b6190436f836689773b8c77944b983aa002225bcd451a990abe051814081573a241578e8a814f02ac0538384896b1fd41ce44b391262e6444a44b19ba6091c6ea44a98ffe26d2253cd6f0efa35c2252cba906bd128e3af84a288cf2b843b0846689471d9457a44a19d023a5a24fcae710160e3408a8898893b08940a0880b1131126e1b2808f06cd12665148a3315e9125e77384959dee3c1a249c817149a2262248c3fd064e09241a881d504ae0022246c7630281122e6a68d62890f15540da4485817e0f1a241c7630ada0ec223fc5510369099e5728217042a156c133447b842a05043fd839288ef101c0b9447595ca1ffc54582be88e72b5c4a884f715ae15743d7839888e32b940a082150ab60e4a237ca8d090a2b92236c22f014e0c0a05ac8b3115e2bd2059c0b3016a04a217fc2ff0efa1e0423642ff8ef21e043c1877d05fe2bd2236c8b1028111ae2058041053111a60f98b2f03e9119e32e83be88cb13b40b44461829a0e0222ec16307010a6e14d8b43053d116e32283b488b326044c1812a88af27b44f7814082ef05dc56b437384d602d4228435586e60d52110c21904422bca22ac035016a05940184453839e073409441b7847a04a40998379039a06160a583808307060c59a8184836706cc0db813c88a300dc0b78030889f09f413f8128889b20441ce40e195ae038458a80da88973b8477a44499dc23bc20f6ced71d6607b2223ce8f1d410fee7318e7887f338ec72841a7834e38921f7ce111c490cb67088e2a86530cb419443ed9aea36221f4cd751b1d0f9e1888d5e87cb35246af43df9a92359216cc2d91a6d071e0e38d1287bb33e46894333838e3432195ccf91a190c8e19183fb1d450c8e19183f91d210c8e19183ef1cf50c8e19183ed1cc90c8e0f583e91ca507ae0ec83331c7907660d3832b1c4d069e19181a703b207ac6ed43238646384a0d3c3db034e0f9c6d043db87b20f946c543d9865e0f7c6bb432f86220f746b0431186220f6c6a5431185b20f6469c42d983be0cbc69141df838e077c68741c783ae071c67d403d802e005456b80af00790b4e16c88ab116a0b4c188444592ea149a221ca5f0ce1110652f852484f72aa4553424b9552193a100cac3141507765618520827f113409f417582ea07720c7c175190e063c13d8c9e83af05d40eb82011911070e12581c287fb0ff40e1443f9dfa3c3221ecefb1e1910ee77e8f0a88733bec78544359dba3bb2219cedd1dd510b675581fc88533a1474e44279d0e3a6a212ce851d35108e72c8e70883f396c737441d9c62391a20dce331c8d10667198e488827079470e41979b2a065a208cd97032d103e6b68d80881b35b46c144099a7e3552201cd411aad002e0058d2e83d3002c69641dd990e075a0bac1dd02ea31720eecc5918e500267ad800883ab3d6c7af417f82fe345a0d2c17f1a29002e0bf800b1a31061e0d28cfc82ff100c0ea81e903ba061c0bf8cc6880706946804401834a33fa004cf5d001109267a8824883873cfc0e143519e760d42125cf1904950ff678b824a863f3c5418f43279e260c7a0feceb903f907e675b81f884c33ad413083271d8109861308ecc87f73a341fcce7707df39841f6ce4f07d338e4199ce2306570c8c70741e59bc207920f0cddf03c1076e6ee81da865337640ec432383d60ca41958dd70646379a195c32b1be90ca61948e02832f369c0cb41c99b4a07220d8cda303610cb66cf81a683d70f9c0f5832d1b3a0ccc6d6432d865a36ea1f3cd8707cb35cc1efcd5d07bb351c1edcd3507b3347c197cd0b03bf071c67b41d7993a063a0e3c27b065e077c0eb8cbf1936) (ReplayFast.packedGroup 6 0x17a620a82968bcf14f471045e595ce3d2c5508f4c85db0bb457388c31c990bb657282ed1c99100e2ec8d3d0805089e6b482268bc72ae457445e184462d9c10945df8ece081c570423f8e260d6c1cc808b047d1776117823f0771176e09981848bb334c42a98d328a272b846ad8d670a25175e57482e88bab2ba417445a79d26169a2e9c52b1ded174641e88430255173e2e682988b930fb41944245848a17222e6c3d3008a2b6a2e4c4810759171e02283988b8b35bc1028d708b870d4c057832483bf16f456c8c8309ba077a2e0c2cd096516fe04f80f08b6316c42decc55016e315a2c5cd4f1ac6162a2a9c55315c516e629c8e2c85df2b944a8855d05dd16d641c883b025516ce37b86f9025516c603f8c82866327845ce89e2864705b40b7821a85af03fc08582d682030cc4191403b95ae040401d45af9c6a0b9471b45ad9c860c6471a8e370b1a3854455850f0b5706c46bc8d8c8b5338d42168e368b4f0984771457985720acc14e4435865a07f215ac061056a223a1a6c34d0869072609983a4836315e40d841618af205820cbc57903da35a40cb8d7d0826364420e81c904ca14e42128e2d0a9a390c21c8e570abe0f42194c579065116962bc81c8882315e420845a38af2065a0ecc57903b1069e2bc81a683d715e40f5459b877208bc1cb8085047d0ac6777817b1dee0d2c21f8ee307a23b7c1588f0681c302ec02b803080772b5c01d80e0892f2b5c4a884f707310d7e5748a81117e0d7a20fce151c5e0c6420c8e57083e39ac2128e810a9a3a5c21c8569092e0f422ccc9870ac1165e19c8e74896f35f41138349096d165610e848f13b9164e5738a9f0ae60e3a2c8cd1b0dce34722c7cae710162484146458d9c6a22d471b458b9af6350c1f24545893615141b3458993b62e944ee45879e063c141588edf0891161677f8f01140215da2c1c3a5027304e456f45278a4e2b922c0c005028115fe5738215071a15b40e5416b82d6101402983ac8a4f149c10b428f95ca2484147436f8ace0dba264cee3099115f6331837c8af7186c31082788af3366c1078d9882ff05fc6848d108aef3bfc2308f0088cb167c232457595b61e7424845538dfa2b7a0dac553036915c657a8765150e0ee21c7cae706c22e841c7455f9cd63c1c7408ef71d2e15a4295451999ea0f7456d8d251a4e06ec683832a89630cfc1c2443581920502206cadb09e21032219c81715cd103e0228168851f1ff4147438d95ce08540a0880f071910360438506867703340be432386762bca0fece3f05a2036a0f6c40f081a35bc6b88d671ab62cfc6ac4135826a06120cac1ed032907960fe819483b707f421941b18362076a0d2c1a51a5105fe0bf8d2a832b146421a417b8a323ba20b0c195096205840bd832283c3078425881e51c3d14fe0f08e1a8a73078470c41f99d5207e20c0c3d30301083e29c8adf0f66083c56b453995b61ec456f452d80da14fa12cc06b0a7103b6076881304b22e344f244b580da157a228c8310969013e0278ade81d309c4228406f80de03a201ac057006910b645582e5116a10b2230c3e30a590dfe1bf84608a1b143457245058a0a2b72263c3dd098d0e861d08d1c87bb10041ee456f95b2026c07b41b983722b822b5c63b045d0a361468ae6893f2ba445f8a97093d15a675381f8894b2ba445f8a810dea12922b2c4f707a60a622b1cadb09d612422b0c63f06f9157e03488bd102a14fa0adc94b02b515661d383ad0272105c1b2455181d204aa2a7c37706f204a229bcadf0a6e08ba272c4e502d103a603580670de2136a05bc0b701d22b5a07ccad901ee2c3c07c454d83da10ca01ac0ad02ca00d22a5c1df05b20a4c0dd8d06861f0c3c573833915c9146e74982618a363a9413045499a360a9c68e454782162b62234c46915c10b5e56b822316ca0b5a1accd1b1a3a13041ac4545819e05022a1c2a902810c3e744830f1d15150664c8c9702162b6229fc2e30ff20e7229ece35169e38da223c447032914ee083861f15ad11be2378ade88ff1bcc2b9847e833b29340ce40dd81ba2b5a29cc20b090d14de5c782ea8a6b2b846ac83490a67358c6bc44e995b613dc27441d795ae31b40eb44978a32125a298cadf0f5e0d020d4c1930351089e6bf82271ab2358a297c4eb02d1143e6b7850f1ae104e609c864915b514b61f0813d13fe148a295c5191dcd14a64d4822e8a4f15640a0446182da1182292cadf026604d456d879d045d05de3cf855d0731023604681768a47000c0a04521902a0e720f9cae103ee2c640f944cf901e0a8a082c199005603c206dce211c7e39040e28e0d07dd00be06c802f01b5040e081810515e5124656d8647145e0d920ebc07f03ae1374640442d82b20502147cae5051e0e2a1a5c34b099d061e0bd8d0915ba2b6c67a81bb030e344469243d1869612420f6c3d1085906560ca83d103d909861e88260880305ec200432989620ca20edc4b103b50f660bd816107b2363a0f0c4b103c1104e2588412834b05ec0d2451f82f6061a0e3c16102f6071a0bfc17b02fd07660bd84b102c207620d3c16102f612c40d343e782f605841f3432f82f6058419741eb82c205ec25881eb1ca10cce0b0817b06650f6e0bd816107b514760b0817b07b2362216cc17b02c20b620efc17b02c2077a0ebc17b02c2075a03fc17b02c2))) (q (q (ReplayFast.packedGroup 6 0x4e432383a508c5007e1f883f300022b6c56f855d003e189c2eb862f00de2b742188ae907d60fd45268ae7102e2b6417b847f059a2b8c37785310bea1d7c02d834712a2252c4aa85650542008445a84e51132084c1e780af088500865738817153e13f410a857f02820a8c4b582a50041016e5738817153e13f404a821502820e4c151811300431ccc4ee401f95c22b74218842f084218bc56f855d0c322ba40008adb07e20fac1fa83f707e62934573881701ee0d1c4a885650542124419d8489003e285c5088a29004222d444c88950c56021c09a839e80430854010846f041a0eb416f821d02ae0882010cae905ee25441a382a1053225544a58ae7102e2b84010845f043a0b6c1d283ad05be27944b581390302055c06789ff13fa150a010cae109122b9c57483c308fa044424981cb05a60b5404f814503fd007e17b8951068e0094150829915b615945738ae115ba0d941708139026a0e9402d821b0c56117c23e8021006e007c03185f1043206fc0498505042a05140e5813d013e040207bc62f15ba10c4573881715c210bc2108adf0aba2ba40008adb07e20fac1fa83f3149a03dc3178ae7102e2b7c2ae8ae900022b6c5268a2f151625f405f82f705d212fc10b40f78bae122417b833b012a085c10a820d083e0b6c10e8139079e0a8c11a8ad9013e087c07b83990b96041c2854221860205020ffc22103dd04464aa894b15c22b7c2ae896b0c562b6409a814b03e60bac3c1877915e904060ff846881ef2b642b283d302020c5419e85e1022203da04acadb09e212fc2e58a17012a17da19dcadf0aba000456d83f107d60fcc5268641067611bc10683ad043a28042ca89e5018228441b3433b95be2b6c32080bf05d6284419d462f88562b7227ecae7124a13f2226c703089918b62b381ca8c570f3c2218ad90176086a314c3d301c22b6225fcadb09e212fc2e5462795be2a2c32385368c332af457145cf93fe0e6a23acb8d0c2d022e0458222889b15cc0da40998132167c37b82e30b660b341c44443868e251419243898ff2113213dc55d08e908fe21285cf0a9a10e2092c5df0279048e31f80d30f3e049409183cb0fa21f3c221827b07122a9419889ed0576255411f461780ea01e414445cf9c42385c18c8e290a52036c73585ce8a4f0a3c29346158ff20afa272c2cd012a021427288131129176628484e589ca04aa144c45713ca0a24406865d0281173e74086031d2e399c2ec41018202173a309ca9f033918460ab81408be30f242e685e18bc217c411141a7834e0fe2307c085072d18364fb89fd15e905ce0b9812a8c1722ac0a0460982720ea2000c00115c5131608d84c48c0f1d8c3b084a311520502302c7390e66276a2f2c31f03860d4412482570971161e7778ef30b0d176673e85691d2614ac1308ef71dc63c1c77981c31e06092418f84b90b7b0d4412b406382022bcc031832489132ba423c84890785107e2378a8b0749000655c800083af16f40eb42ed85da179420f42b18bca0ac22a5c5d90b7a152a0b0c2ed0b7a17640b0419785da17940cb434b8bca0d2a273c5d90b7a139a1e8c5e507a10fe617683f887b316f42ec83d888470bb4211426585da09920e3c5bd038d069e2de85d9034d0f9e2de85d907cd0cbe2de85d9065d07ae2de82ed0bb207aa199c5bd06650f6e2de85d907b514762de85d90a390b662de85d905b101fe2de807e8527176414943118bb216f418844098bb21022005c5d9001634fc6ab42498bca092212bc5e504ad180e1768e548be7176469e45c78bb234ea294c2ed1cad118627d8461054113ee4a884fb073111d64a88474860f15743cf829d01160e6214ec79f06b617cc1e4400195d2000417b4173852a198c4ed416b81c617d2000cae700022ba41f883eb07ea29342e38ae102d625440b9883515be1e7c2ae86ef053a10ac56e429d8a5217d43b18761060e12cc56c82e908f613cc0428add0b960e5c01a829d0a2d05ae5708ae715d20fc41f583f507ee293456f879f0aba1bbc0b9816b08562b720b5c5290bea1d84510816b08de118c1178add02722b645738a9f07e20fd41fb85ef04360e040a98a1d03390a760aa821a82d70e940b58133053a086a084c091042a050408483928a532b7c54585290c010a7601c8299053a0c5416984d300c212ca0b9c3f107d60fd41f9817315b9180654f897d102e2792115c2f1045608ea2ffc10706a602bc07a45c795d20fd41fb85c7039a086c01c8ad901c22b722e3cae907ea0fc41fb8ad90b8e2b722fec0c9042d171e17985db04360d7402b84d2821b04342ee4461868e171a0fac10d047d028e051809f01a20e941d4845f03ea0bec2ef846113c112363b0848c8bf7118c1d245f9813603ca2f9c5cd0be30d1c14c439d82660e02000c83f000201a456e898f102611441ce84cb0a5a0fac1f88adf0aba1e7c1fa846b07ee0fcc26b8431149a2b9c2f98ae90be207340e781290072038456c45f7810a22522fac3b9078e11bc2c145f395c21bbc54f89db0b3611bc47383a5054604e439983b28b370ee41a687330546238404888950106166a2f8c5db15d22b6410d85ef8072038205fc0d105d6032c05f83308bdb04e411740d1818603444f0446b867a11aa0ecc5d905da16f40ec83f90bce07aa2f5cd7b1a8a0f920a1c3e9036104be0a1812f0701) (ReplayFast.packedGroup 6 0x814092420793da20344f241a182c6082206fc07b00ea01e406f41799ade35c42878207040a0cda09bc0610341017671a88af1c6d00ee020841500760d140bc82450bd200bc09b805d027903a637880e886e70ea45ac83a286a333d456d833b06a20ca403b807907da0c6c2a583e486a333d456d833b1c7e0ca471a8e3707da10b41f285410a950d1e71a8e370b1a182a19dce0d08690c8628180e68117022c1cc42d599ea2b6c56e8d0903760b5206dc6030a7a036a0acc15902790be66c885a485e334942e342e784de014a16fce3f0c05012615982b900910b5619582928433086478042af8ad23a4c15742b58526353a157c26105610a8614983e4853f0fbc2d483f884e738fc3018e6684af353c6ac85351ac617aa11fce7d0a3508de6c681b0846b0a4c6a78d6284570a84586829e844312541e8421987c20f8c09e413192fa293417c4103842a12740a0822517321fec1cd40e98cc6158200fc01f157a2b8a056c057015a03a2060c98f08a1007e56e8431026220d4217842115c6007c0008ad707e20fac1fa83f3149a2b9c40b8adf02062b7400f800115ae0fc41fa83f701822b6c104821882072b843778a9f15b213f4057810315b202bc1e7833d0649040e11c8493071e0184112809f0cba04d42338589075a05c423e8479020609d210ccad9006b00d410d413f8c6e195c1be40c195c62b7c56e84310262007c0008ad707e20fac1fa83f305d228745268ae70f3a28d440b883508a22acc55a80c115b202bc1e7833d06490306249813f0c8203441e385b309de03043514209839a176a0ffc6410f3a09441b384ef019a16cc1e3413f914604fc11285530ab60bc40b541dd85ce08aa0a2c1dd0a0104d632e8a0113b904c657183f500022b5c2358adb07d6014c1e9801f07e22b7c2ba8131028a118c0ff413195c62b9c56f83f500022b5c2358adb07d61e7456e8431102e0cf402483f3149a082457183f500022b5c2358adb15be1e7456e8ae7102e007c56c83f508d62b6c1f5805307a60cf4024843107e20fdc1f98a4d043e02bc0a283250296061409a83cf02620d940c08a1711320ad4169821884132b84377806f153e2b640578325079e08242c982cd113222d42bf848d0c820f1a10cc6df0a09030606780c1066107fe02583a483a72a240e8ca8715e905160298037043504fe10a849d05b6156c106850c81cf0fbc1fc40a98fea1482053cadf0ab6029c0ba4099924a1432029c33d053100a63fe89b4803f2ba455c8ae2800300042158adc800304fc57482f707d60fc400f800115b609cc04c855315be1574051802102d62b8c2ce859f052a2b9c5268029153e136c40a860513ca0a8c1b089f7123e25ac55984a28053000456d801f07e604fc1398adf0aba02642a980a31dbe0fac1f8816b15c616742cf82951dde33cc28f817f080617cc6a18d5103da320c03f84c70b8e353411384110b422b9c19c8e731d3e3ce45268d5b1b0a36442d281e103a2388440b80d103fe3974684832b00a601c42c8858d052610742c583e504ca363421281b10a9a00a2029cae1003e2b8c56c8add043e0fcc09f800115b602dc1fb8ae904e62b7c2ae80990aa6028c0ff8a4d07d60fc40b5859d0b3e0a541fa8ae7039a074440b80d10042074c2378a87083e1c540298237043600cc02b80e1028a0dcc1e98181142e039c0548ae71296086454d849884330d1c22182df079e055c1c640a9815204240a08493000a0f3c082813c83ff2ba417441d38aa62b7c2ae822f027217ea0e8c43115b9028e56f8a8b0641026609f8ae905ee0fcc1fa801f016e2b8c2d08ae715ba10c440b859d0b3e0a5456f855d00022b6c13983f107d6293404c80a30dde01bc54f84db0c2617d401082cd0602148439982a306c2239c1e781d10b35028e1f8813f003e2b8c2d083f300022b6c05b8ae904e60fd456c8ae715ba10c404c85d71cba3b7c40b8e21190601fc6798d09065616742cf82951dde147c0bf84030be6350c6a881ed098e171c6a6822708220ce47398e9f15be157479c83eb149a2b846ad821f06761e4c2fa80a300e216442c682930b160f946c985a503c2107413284250a9a36146c681b10051074619e8324805314fc7168e430a5239ac7408e970ad214ac77b843f0052383451a845109b100a67778e151c5238fc3018e671cfa3a4c1308ee300523bcc266844703860fec12483f909720fbc12b832906a20fb418f8d6f1e06177c2bb41bf9ade177c6b8409995be15745458647013208ba051cae7102e2b7c2ae80210bea0854051820d043a0c0415782a281472b9c10a8adf0aba17d4570822f042e04e422180a3079e0e4202dc80f00b5044e1328112828b2b6c1b28add07a6038209fcab915c504ee049839682272b9c7398339047d007e00f811195722b8a014ceef1dca161c7798028820304e41b240f79c6a02d471b40959012132a031c09f071d007e0008adb003e1e9457140299e121792010c3ad075211bc2f6401f95ba0fac1f88adf0aba007c2a9800115b60084570862700520fac1f8802115c22b7c2ae801f00022b6c3138ae902720e9423140298a6e11bc20f83ad0096014c09d813f03a600a40e8405b93fe2772010c3eb07e20fd41fb8adf0aba007c2a9816b15d2000456d81cd142a008438a83650c52086a010cae915be15742a98adb045e)) (q (ReplayFast.packedGroup 6 0x2fc0918ae0807300e41a28ae280732b6c56e81bb1c1a2b8c573833919ea147c0bf85f3080629347878d09030e171c6a981ed0072081c1158e2102b631b40eb82d51a9e089c208841315722af455984ad0f261e2c79c8e9f1b0a36442d285391c5a106456f8d4307be16b42948423008a010420a82e6808b011451184171a862b7c40b833919ea3c3c54f86130cba0d244f28d79023a269476f8a39051628fc39b824b016101166ad858b1b1a06c470a8d5b15b2320c26e80451ce61092058c0b1078d056e571803915ce2b7456d8a4d15b207f45598ab50f26056c57081f6840f2b8c01c8ae715ba2b6c5268ad715b22acc55a879302b62b84100c1f703fb09b4244415b95be15745be859f0b3a205c54f8613090202d40b982cd096a14845118417023a28e451f824b016214dc1e388e7040d02d6331861280732b6c56e8ae3149a00e40208adf016a1be437b86ef059a2b84511841700a609b40fb40459a86383428e832906760fbc30183d3008902d601c8adb00822b7452680b502b6288c20b805304da2b6c57081f6839f07340e7826882b72b6c020841505cd02d67068cf50a3e05fc20185f3030e171c6a981ed1a863534113841108262b9c5718adf15723ce401c833d15b608ac7108041102e342456e81bb067229347878a9f0c260d2432e89e503fa288c20b811d052e080476f8abd15662ad425682990c26105c40b8a9f13ca047451c8a3f049602c456f855d0f3e08741d9875f0eca128c0c680b502b50a6663681d705aa0f7c6bc8d930b4a14e4716841905161d3c3a382a303461e5c0c6428b9d3e0d247108e0d1ab20f941f481b11c2a0c64294842315b2320c26e83db1ce613f41948425068e0cec1f7854d07f2180c1fa415b92c2056a100c33d03fa288c20b8297153e205c25a81eb09fa0a2445a8509096507f640b8845107e07ae54f8173024f15cc243403995ba2b8c56d803915be1bbc570812704da07da093c03915c62b7c3778ae115b62b7456c848903ed00e601c8ade808b39b473482b08073293457181eb14462b6c01c844115ce2b745598ab5051609b45a481f715ae1e7c2ae8adb082a205c5708a9f0c261974331821d13ca07f41ad83c9023a01f44a58045147212cc1868297147a22ac169812704020f8c503428b95ae2b6c20a829d043a2b8456c848903ed08763cf855d15b6105440b8a9f0c2611fc32e866313ca139408e8215147228fc12580b10766081e30284a312c224720fecad70f3e157456d8415102e2b840fe8613051602fc1ad811d0a4225544748a39045e28fc12580b083fb1e7c2ae881715c22a7c309847f051602fc32e84e5023a02540a085dd0c3618742418a890f7e0c320f5cae715c62b7456d8a4d102e2b5c41f8845017e2b84137812395b212240fb403980722b7a05fca9f08d500e62208e211c1a33d428f817f080617cc0c385c71aa607b463585b105aa353c113841108262b8c5738ad7157a3a7c40b8d0915b62b740dd8339149a3c3c55c855d0f3e2a2c24a8ae11ab6162c6b18d930b4a14e471684190246288c25a8417057e00e46a180bf07ca08742a986f90dee16cc2ec84ad1b0a2b6464182151b1a16b410f81b10a5238542118e2903fa180c7368427056239a40f580790ffa27b410380df07361184550829705f60b042074039949a2b9c571881715ae11040918a23096a105c15f849515c22b7456d8299007207da160c879072107ae18d850f03d50ac679c82b0843b205c3cf8a8b0aba02fc25a83b9045e268c4d6863f13ca2a6c549821d0256176410a88fb1296144406981a2843b2b840a4821d039a09a210ecae115160524243826915b2027c0a5821f03de1c7c10e89a313c90afe5458ad70f3e157419f8b49066a05dc16082bf060e08544d689a101a2279439489010b6601f4447412384de29345738ae3108a20fc2d98ad7092a2a2c3cf855d1572205c5598ab50246105456d4123853a0aec4f28aa1034602fc1dc822f0245129e0b281630251127628e8328892b2a2c3cf855d102e2a7c30986010dde185c23f8663059a288c25a89a302e61ca42ec848c88832b8c56d8adf15ae0ae42ae879f082a1102248c263067a2d542e1448982ca17ba240ca9f0662279433188150a2d086610c8efe85172a7c23f828b13c911f656c85470bf111ae226817284570ae4159833d045507de17a846a805b07bc01681f688f32d54221446b8436153c0d044698ace121a230c60b07e1110656b82b308c215e20a1cd7902850ade77f8f0113fa3c0413c857b13ee0ada122c2450b150ac67418e970ad2079415882611d2639cc73e43f1842a115c1f88140886b10e472183d10a52157a217c7f3072505de0bb8ad687471bbc1d1435188821f420fecc6b15ae0d442e281fc87eb39b473483f488432a7c2468215099d107e7808279137213f2110c43904410fde2da80a902550fd674082af9cfa3a5c15743f39a8614721dec57307790fc640787fd07350fb60c385c687d7390430140dd842203720fece3f03fa140c19484a707d9037604680dc87a7350c56f83f903b238d471b858d1156143a122c2451af10f0e13484d2875332640878c96874b0eb459583a6821b11bc240810c87471e7c0d14399836a04aa1a2cab915d10c362b88ade848b0d246ad42099dfe3c0413c83e307c20c32092cd6f1ae2) (q (ReplayFast.packedGroup 6 0x1c440fa40658b3e01942ec413f93221bdc09f41e1882207820ebc5a303c10756208841283a3168c20941b9849207520d8c529084506962948e6c834314a47354187834a17ca0bfc17f0be506066c985a482d7349c2e3410982122b920adc3a50ab1029e0538ae482930e8c57141178df62b8a089c8bd071103a627d8ad6818701a429640c180ca096205fc36902ce101c26b40b186f2068204bc98301d1014e13d8ae480a304e40c040398e02260c3318284805f2b8c0298051005e2b6c0a38add03ed00be5718051007229340178ae7012e00e45718abd00a6124456c409795be2b8456d8add0376014c37782e90161014656f8ae315b62b9c0178053022e2b6c5738039149a2b8c0178053017e02dc55e809702623b7c55c84df1b0a320c03f85190b8e33d428f817f0be6354c20181131c422b6426e8835038a3a7c2ce8c6d0a96353c02883cf09262b740fe80c280a3388428f817f080617cc6a981ed0b46320c56c84dd0a96353c1138d910b4a078420e8f391d3e3bbc19c8f0f05d239741328e73084a153456e81bb043e34241888245018238b472185291cd6014208bc0d102aa045c56e412387e60ca2089c49115b1030629f81b11b0a3632028ce811d2e15a42958ef7087e0f447838eff1e020f841f182110ade03d40288218812f2b7c5738ae1153e2934571802f017e2af405b80390dde20d440b80c102e6025c05e8ab3156a137c3c8848303720ec41128113092612cc4b084a3144e288c4dd8103010e0572089c2b905860cf419240d1852a0fda05fcadf15b629345738ae3005e00e405f80d115ba06ec55c8ae905d2044c55c8ae915ba051c56d81f682272b8437780b0818707b41138411114622742878e7315723ce457481311dbe205c0e28eef06723c3c6c28d910b4a078420e8113132606841018e5d1a8609941ef84251af215346c681b10a7e38b472185291cd63a0474b85690a563bdc21f83d101863c1a089c83510ba288a061c0c31dfd02c672e8ab3156a320c56c84df157a2ae479c80c10262205c41a81c515c22a7c1a4812301620524233865d0f6a056a058c99319ea147c0bf84030be601fc28c85c71aa607b46ac8d671afa10445708a9f00ce137474f8e211dbe3bbc56d84b30a12342416a8257082a02c46c98d4318da16941ed83d9083e078419481b1083a14fc089412395c220d451186130cba048c57086130cba20d45118a27082e2a7c40b89e5156a2acc55c8ae90262124c25989610a12128c0b58301054a0dcc3cb8139078d05ae27e814082b727744fd823a829322744518ae1042a0504241855b0f6a1434543823a81a32b9c571802f017e00e426f8abd15722ba40608adb15ba052471081c519ea147c0bf84030be6320c03f85190b8e354c0f68a4d0182205c2d981eb0a26104455c8ae11b0a36442d281e1083a2b6410f8d5b015e20d419c846904b2027c0ad88a304f203440d88d8d0b160b520a4c12b02aa045a091c8a3113a21544278470822f2b640fe821a81a33a7c7108f3915d204c476f81c51dde3c3c29f8e2d1c8614a42118e73084a153421c83d11e0e3bdc29585691d2e3a047358e5d05d1030e78089b71402045a05fcae3157200e455e8ae909222b6202cc9fb02bd014e55c8ae8807702bc56c4039805e2b8c5738a4d15ae00e42ce859f16fa0a541fb879303d221bc0f48a27007a2ae45748ab515662b5c4a88adf0aba0e5c01d86230c42063457a8a8705d2143201dcadf15d200ec174403995c600bc0608039008a2b7a01dc55d12a211ec10b861b0c3a074201cca4d15b62b9c571802f00a604c440b8ad712a2016401d8993131a2ba456f855d02ee0d6c27984ed021a0a541d281b508d2030c04f8adf0aba2ba440b8835149a032450080bf150e2a244ee85951536243c1e281cd0346039411d84930071030e10a822502821fec2e740bf8186121201dcae3157200bc526883515c6288c20b805915ce04c456b80c1102e25445748adf0aba05dc27984ed10c6216c0918ad712a22b7c0bb84f30aba06d4234809f15b202fc1bb837900760d740ad8171034502fe010816b01a2085405f4123825600f410a839305d102fe2e7814080b32b8c56b879f15bd014e060881715ae254457080bf09da05dc56f403995b20d4c1798039043501263068f00808b2b5c4a8817709da16ca01dcad7029206d404f803a807b195c19880cb06f900ee56c835306ee0de42a7803986ba01640788171034500be56d803912fa10540228041009226345748d431e72264c56e81bb15c62b9c67a8a4d00a609b409181d70a32171c6a68abd095a07dc74f8e0d0a3e05fc20185f31a8635440f682270822104c6368e21082a205c56f8edf1dde0ce47878ae11ab214d454f86ef0692364c2d28ad903be14e41498e2d1ce60f9420c83e9036200bc1078d0905161d8409a8206805f02bc19e80411dbe3834017803b007a39740c342078c120f1a0c3c21905d9056e259849300c20f3c078412395b625f420a804100a609b4173898d15d2263c4c88993149a02c457081f6808b2b6c01c897d082a263c4c8899315ba2b8c5738a4d15ae01140588ae1131a2ba4091826d03ed048e4c68ae9024502c656f855d0a2e1e7c40b8a9f0dde11fc05f816b004217643b0848d00b61ccc210404595ae263c4c88517102e2634574826f108a) (ReplayFast.packedGroup 6 0xf9627383e488d7139c6a743dd8b620f72200c5b1080101fe03f83dc8253059c094421d8ec208720f5c71303d50da61b4846a8127024c56b438987122b7a228c98f08a105360a68adc81b31e7c06c406580ce019215ec16305790dbe460836e898f15b426340a9907202a214bc8bd052d049e3798126831f320c03f818e89cb13d4436886701ad138e12383c4875f07b41d741d785f2075a1d7c3af03ad136e03f840089132b846ac8349091111c60df80170b2211c2197cad9190613740e342bd829a0af216ec32f05b9135e7108e2901b5134e11d8af5148e2262267c3230789114641f852087e7020c30742c995ba05c40a982c887030cf41358324814b1214052433795ca0ba216ec2dd07e5044e2a083a9066e0c6a077c981022603bc228437f86fe0e040a98248890b121444744c78ab61d8c492839481b7036c16f43ef82a605340a5861315c1077655a8ab303b90fae16f83eb0bce0fba17ec97d05f90ffe13584ab07fd12fe56d8a3709de0d9225ccc99192e150429d85a8896f2b6c517817c8847108c0c443f98a560fe20a7cae1091e053a20dc33d04c6170a1d7c31105f1096e570825b0f7e0eba20cc4190836179c71644779a860c420f3c835102e02a423b41e384060342078c1e303ce03c2195c5b1065512060a8848086031e7c2ae8a8b060112d60fe821a82b315041d481590635129668882f0893b361417c449593be2e9c4ee44899ace35f2219c5910865121e2ae85ca85df091c17741838272060a240c48115b912160448898890310dc0c4447f84362ba223bca9f08eb080c0b944718b8a0cdc287446b880a135a1e2c40500020ffa133c26715bd0b3e56f879d078903362e88965111d031e06380cd0e51036656b820f0f3a0b3c06c44699c52092e16f824b1c6d116e0df845a87f33bdc21d83f888cb08141e3445b8692143c57080030b8a04f213dc48d042a09ec0a040a9931e02a201fca9f102e2772015c02b007e07c2219c4c10c2207021c3ca4d059a288a017c02f15cd09f62418224825309fc13e844f029a04a21aac387043504a609483550739043e64c810f192d108600c850284970b7c12588ab1c69012e41f804a87d315ec02443bf8b9a084a0cfc4f70f4a172a0c3c1871a3605fc28f8cf519e62ce468e404395ae010c0cf42a985522b6a103c6f1040d08762108ae683d71c540f541ff83fe2b6a049c09315b5035e10e8ae4809f013c06b423986a60f3c219823885b305b41f4424585b209121c8c39115b50b061608ae2860301ec180429d853a2b7a032c06900c9049e46081268133026457240a9917a02a212ecae904b9096e570825b077d0f4e0b883d2840723041014017802e004c0e04019803a00640e0418383062b6a226c37108ed094e56d8a3509ee094a220cadb146a18ec274410595b20d4c02f8104886320ec23242c98592108e59a81aa8827264c1b88a4d03d110465738a9f0ada0e3a207c32915c50f161e28ade880f033c065817c846704f41208232848b091411b44039d2a09820c7c40115ba3424688818e862335342898d69096d064668d81c103220412122c5b1080234441788d4f0622091456f43f99e0e0c9c1be43f789c6044a1fac1550a2d0fce6ad849c8093012477f43e98252113c07043db95b2320c26e833287b30f3c04f8ad9015e041c07c437d838616f419480088383346c68e8add03820df21e9c09f01e1030e2da80c302550f463da8006868b164410440d184160342164c17106890b1e1328424849b093416482c6878b155405143b3898216440a043b18f3a191c1b343af8f6a06321d1c6dd06cd0a5e4c08296872f0e5c55c8ae88553248c15441ff83fe2b7a1cbc37108620ca413b8323080a0ffa1c9cae7153e13f21c8cadf0c820d9c06683c6871b190414e43898aba028a087cad908fa043a1bec1bd0279027610f809c86ef13042c8838c8553247c10a84f505510d8e1e781ca84cf1bdc2b5421d84ce085410e416d82de05b21a2c15303110cfe570821f03dd063e0c7833b89c20bc2049c4f10792024c28342a985520b820f7cae1091e05440f7433595c2123c28a43318a6608da0c7c3dd031e05aa0b6c16d02510ca62568ab915d10c6656c80ff0add0a6614c8ade860f35e40c04207951618fc1038598860727945c689e0828b051409b430180e619140dc42fb945a20d451140df92fa037a145cad70b3e0a2a087c10f02790bbe17782f7003e0bbe5708adf094a2b9a0efcad718da077a176cba105dd0b9e72181b085bb17241a48ade85ab2b7c1f382d4838b071470642d586921722169c7ff10e10b0e45386068583145c0a442bf80e202aa017c36317320a8a00fc02f15ba10ac00f42b9815a086a04cca8b0ab60262158c53f1c59096e5bc825a853b1bbc24683c6853315743cf853681af0c0c22d820f011a035a14bc7f90a4106e6377848d0e5100260dc800881bf11d406f42938a6a08da145cad712a213b40bb427b8ab615b41ca402f805e2b62025c985022500be017836b005e09ec56d8add03fa118c10d804b076e10541d74285820e0b7213dcadb15ba07f40178b310436058c15e425980fe0caa12bce430341092e16f83eb0b1a0fbc28785c883f307e40f24249953e205c2c4422b9d063a5a10ecb750725081e39587288407167422641f5828208541ca41eb95ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc72e8edf1ce62b9c2dc82571d023a5c157856905be14ac71482211c2a3bfc78085ab07c227fc22d4047848e151a01bc0d515ce2b6c023899306d600dc3da87bf040601bc55980e4806f011c1bc8ab50f2215743cf82f5043609a401b8ad881cb2b9c54f8613059a1d0c182818d05ee00ba01bc14701c200dc10983bf026e03941a84047808e2b6457382030f7e1ed46848c8319e6096456d855d01aa3c3c70684db1a2214540b8879f157a3a7c0a582f705d2397455c8ab30f223ce46c2881700de0e4c16680f71116106c2c7828d04260504491891f031a190424c83a281ef2b9c40b8393153e293476f8e730672342400584ed03da12240ea82f909e60994212854d06922b6c0308e210b7206bc242828d06ee03dc56d8ae7014a0a3425e8a29031903de13c8923056a06b407b8eef032d06be5738a9f067239cc43c89611c6e095c7408e970ad214ac1a58ee304c23a4c73e8e6705be38a470a8293056a13042c883590a920504543876513f2057a0c2ca330319017671a8e3700ba163445588b303060d320a5cadb15ce05c403087470e961d3417b802f1246247c24c81b3042a12f420381ad149a00fa023c06102e2320c68484db1a2214547398e0d01aa3c3c573833915b633cc12c8ae11ab62af474f8ab91b0a13d417c800b09da07b40ea84f31e723b7c1748e5d04ca10942a68369008e22147108420808f01840b88c831a12136c68885151ce603547878ae706722b6c679825915c2356c55e8e9f1572361427a82f905d2397476f800b09da07b470681d509e60994212854d06d20bcc17b8f3915662ad42ae879f15b2097c05d831d062a0d7422981850296149402381af150e08342108e2111160acc16d829b123e0a9c028425f95b22b6c55e8e9f1dbe39cc57383391a12002c64184db1a22145427681ed1c1a13d40ea8d8505f213cc1748e5d04ca10942a6806102e203547878ae11ab62ae440b879115662ad42ae84651116098c20d8353088606641e9835b04be030411682ab052a0f32232c06102e2320c68484db1a2214547398ae706722b6c67982591d3e39741b48f391c42108672e8e0d1ce62b9c6a18d4d1ac614e470a84fb1d0208f415743699e723b7c70684811c42350c6a68d630a72385427d8e811d2e15a4295834b1dc609847498e7d1cce08f611e846909820a8211ece0d1c5211a416f84210541035625580d5064506ce043808305c103561358a1d14322acc55a8ae702e2018419b837106d20f141238241102e151c06a81b301aa08f20d9cae10f6a080c05a83030c262a7c09580c502a61d0c28481af071e06cc4b081570a6e050211ec1f703fa2b6206acae7066e09ac1b48371078a091c2a38817143a286456d80d504060c0c3098a9f0aa203143a18509042a0a8c46140d5847a0dc450a8ab50f3e2b8417a84f915c22b642a580d5010e11922a5c36705c204e42e6800d05b113e60a384f9043604e40064547917a1142291c2b50a450d863a1874506c1084e042821286db021c041836c8a87252c186453f951625f43238a2f0e521d8c01444fb89f60682064c951019114de15285368a7b356c6b18ae1060e0604238853b9a860a8229cc20f08e216aa051c79f0aba028a185c08706162b6a29bca4d060514d63a487430b11108e70a856909f6108a299c08501060322246c3790391084e0418212876b1cac1da4465826e0d461a883ca876b1cbc246880d0b110d8e55c8f3883071efc3da81d281ff2b6404d80ff04e905d622b89b4804f2b7c54580e302ea060c1da40238046009c07a425f80ce01a412f41f995ce39cc19c8e7d1d2e3a4c0fc41bf81ce17140df85ae809b013423242af95ca397419c8e67055d028656c853b01420d8c07a453185a2095a204c40915e9148e6b1820e87f33a042138e970a9a15a41fc4487867239d473e409d813a2b82064c79f090d029e2be812a8043029c01080c90a460b2a232c3d508ca191c1d3400d801a114c09645218a420d3c05242719c2e0cb20b7c27102de0da2290c52115cd14b6174826b078a2b92126c43700be0d4c12645299b0a0be2205c40b07fd131e17383dd0361108e74b8e810343095c0d083dd8bce38a20b5c3dd02d63424195434f879e2d5419242ad855a08ca142c42315b9083e6a1820f15bd08de56f86ef069e0a14263420f8b5608dc1a48d5b0541060e107818284db09b410d452192ca029228ec9ef08ae08542ad83aa8a330e4423680298282115c014451585e2138403f450b854213841f244a9946e12a21d5cae515160e2a189c3ab0945053e0e6814e84bf145c3d2831284bb2b9c574825d15ca0bdc12f43b187622b6a27ac4e90a2510260af8933125e0502161c2c309190eae458860686eb28dc32384f5010e0dd21d3c3ab16860e9a1fbcd63060d0cc61fb812a85db383412b81a10a0638a400c85c51c2a0ad4198407f80fe05ac6848258831f063c20440538ffe2a2c17680528813361468484ed1a860ebe20483ae83af139c27481ed0912075a283c38105d20f3c1c78ae48a0b139c27481ed0a26075a0e3c4db038d068672281a0834b39140d241b19c8a06c2280ce430349106629f841889f714fc71744f38a7210620c0cd7b030108de6bd8236830f061c6a844ed830e354a005c187001505fe0bf8d5089d305fc6a944e782fe002a1efc4e707bd) (ReplayFast.packedGroup 6 0x3a7c70680370f3e2b9c7398a9f0672205c56c8c8309b6139c09b898f107e012c45e854701da342430980c509963b7c1c982471a220d1c0a08515010a021c27481ed02da02dc0968e21014a25ac0748f0f1446361408e81d1083a0994212854d02fa2b9c100874f0e6e2b6c1518007030905f66ac848905f203946b18d431a9905b601b8148826f038c5738817153e293401b817300ce0b02096c26309220d4c22183f281ef2b9c54f82a3043a085432e875c81c7034c5728ae70672320c5708ad906c62af46c2820115b633cc03f80e30096151c12380e91e1e342407b40e984d60dc426740e381a62b940748ae7067239cc72e8d851906136c5708ad9040233cc03f85051c1a13d417c84f304ca109456d82f705e60bd410f859f052a0d8c05b8d5b157a3a7c3cf85170b6604fc31d8d090616096410a812d1c4216e41768e811d2e15a40f280e309b601fc27a82f91ab62b8474f8f0f084104b656c806111160d4c2df81ca81d32b9c56c879f006e2b840698ae51572068c37b82cd1b0a293419c8abd04022b6c0748f0f05fa320c570820119e601fc56d8f391a1203da062c817149a2794062819c822311ac27082b481ff04cc09640e984020bdc17982f502da0dc450a852d09f2091c22885b281c7285456d815504620b642e6824281c3136c27a80a103762b6c679846b0a79034e1748ab915d1028615a817c80c709dc255844c80a7358c0a540378f1e00da01ecad9015e03fa01bc03d01a60dac17b818900c62b9c01b8ad915ca080c4a8855d02e2018440b8053153e0e4c3c8853308f604fc05e80d101c6027c03e803b014209d2069cab915d1028608380c880c7044457080b105ea0bcc10d84a704d204440c4803715ca15743cf879101c1014e0b8811100c200f40a8828515ce062401b8ae500a602c44a8855d0f3e0edc3c8853305ea0bcc17b821b094e17f40a380e108de0c7418b83a5048e035c09f80a3013e0d5a01ec18915ca00dc3c8806303122b9401b8a4d0f222ae4574855d02221e7c57080b105ea0bcc17b821b094e051c070831d062e2b84572895115ce1e44299855d00c20f4c09b80c10146111414a803d0fa62ad410a847b07960284069839480c72934573881702e2018454f81e715b201f414580af0192041c0cc8275079e018a070c06108aa03a40708ad883132ae457482e8822300dc56d879f022228d40d9411195ce044401b819104a611040c4419195ce044401b8ae515b613dc23980c904a608540b8806115b202bc0838199079e09d404f811115ca2b9c0e588c28313167c57289510a2e082c3fa80d682230ba40888ae881c70a2c0f140a381a2082c0da4037806e2ae45744037865200da015cad915c2026c0158274806f2b9c3cf803701460ba4572855d0406012c103812b0a122acc1808ae7042a2a2c2ae87bf0f3e0a64071834d05861ff440589a90735050e1f3814283030c042ae879f15b6103429f40a385d22b9401b8ae1014607dc0fe8ad88147028c56d417d9ab6358c29d8180806f00dc57282e882cb0f5c1d3415d856214c20a5c5ab08e2083a087c46f02720e9a02ac017068900de01b8ad900aa058c25a40d584ae397417440559a12320c679825915b6015456c8ae704061efc3da8abd1d3e0ce42ae8edf01aa3c3c7068e730016136c688851509da07b43cf82f705d239746c281d115723ce4526881700de0b3455987910296122417c84f304ca10942a6810f10fe222c20d828d0426248c48f818d042a12644fa815c821f2b9c40b8a9f09fa293456d8e210b7206bc052828d0c82248c48f818d0932043a0aec6dd02b9052e56d855d15ce1d2c3a6802f1246247c24c81b306820852087c6dd02f903de74f8edf1ce6397400584ed03da383426d84f503aa0be42798265084a153412c8d5b15c2108471085e7083631ac07b405595b22b8401b805502ca07da02acae715723ce455e8e9f006e0ce406a8f0f1c1a39cc6418d0909b6344428a817100c22b6c67982e905e639746c2802300aa38842f3841b18d603de7778edf1ce6397400584ed03da136c27a81d505f213cc13284250a9a09646ad8ae115ce350c6a68d630a72385427d8e811d2e0abc2b482df0a560cb41108eff1e0228044ff83e1063610cc16e40559d3e3b7c7398ae70672397400584ed03da383426d84f503aa0be42798265084a1534679825915b63ce46ad842115c1008e74f8edf1a12002c26d8d110a2a13b40f68e0d09ea075417c84f304ca10942a682591e72356c57081511a8635346b185391c2a13ec7408e970ad214ac1a58ee304c23a4c73e8e6701ee38842f3841b04c60d4c21b824d05be31ac0d5832d00aa07341ae819100460a840a5405595c205442478d5b066a00b402a81c1021e048a0a5c1250b9103de706823c8197385427d403f9ab62b8470685b905da0684260820f1c2900de07b8ad915ce00dc2ae80d51e1e342464184db1a221454276879f00c22af40fe81f71ab2122455c8a9f149a205c79c82f705d20bd410d854f007e04cc0b88193057a062423183b7074d00fe0a58e2111160d4c20d838f06c21cb41e9803f078e02dc06582130afd052e72e8d090016320c26d8d110a2a13b40f68e0d03aa3a7c1a48ae706723b7c7398d4300ba353420e8d6304ca0c1c212854d1b0a039207bc03715c207dc0fe8ad881cb)) (q (ReplayFast.packedGroup 6 0x1656b802300762b640218a4d00a2025c377833d15ce2ae44be81fd0082012c02380050dde2b9c40b8127118215cc3c880f6800b04ac166838705fa020c10f8ae7102e2a2c0308151050a0f04461847f0726007c0b18247009e0012041c9a50065011e56b8023031e2af456c84911c4200ec4be8a4d0112107402180511e1e025c377834915ce2ae46c281bb067231b4200832f190614542748e7309ba3a7c7068d590912011c29482cd0b72342417e82e719ea109412283e705aa385423480e701aa39a474081f91d2e15a404140998a22288a044cae7153e205c71a8e3710f2104423084570cba1352041ccf51e7231b40738e691cfa3a4c130817b0696175c7728e5d1a860582028c1fd15ce0ae40b3835502660dfa023cae7153e205c46085730b260e4c05e887907e1010e56d879d0c8e28bc24d803980720d9201dcae505d100e603e8145008500c6215837b0049008e0118130805704446b1402380c200ac018803b15ae008c058821a80632b9c01880ef00722b5c0158061004607da01ccadb0f3a191c25f85b3059e2b6c323879d097e16cc51b8a8b08b21462015cae715b200ac044803912ca0e5c0284039872e2b5c0578817149a20d444c83cf070100ae0158ae1006203bc56c82e9151600e41b88ae115ae059c526824902a60e7415c403995b61e743238039097e011c0954075863e0df455c8f3880a320cc249403b86ea2b6a019ca4d0c0100c65728ab90ba9001e3cb87b50ebe001a015ca2d15ce00ac0188a8b0ffe25f446182e900662b842478ad915c2054404e8a4d05f604a405f403395b61e7432384a903661472018cae505d100ae5738a2d15ae00cc54587ff1572175c17a82f7013200ac57380331572175c5458a2d133e00c417982f515ae018415e84a7043602cc1e1403195b61e740d98050805700ac03082bd0436008c098402b95b61e7432384a9036600ec1b384bf0a8a033c49080fd01ae00c414680c3079e05541a1844f0055014625f82e3008f15540188921037100ce5728ab90bad001617b82e915ae02bc0a38509043608540a0812f0756001406e40318aaa2304286402b945a20d41128a23148a294c4438889051a247c4918215010a021c04182d3129e0c24251879707a100960b3840a804709fc22a402186d60c8c215840507fd000e0758ae700060324010802b006100860758ae700060324015800301d62b9c54f80370dde008c0758ae7102e01141b58ab90bae000c54f86ef15b216742cf80c90aba00dc3cf848f02a2087c461820d04020ee456d81810ece1cec2a881fb01ee00bc2a3809b00ea06cc4708247082e0082011c483026e01141b5859f0b3a2b642d080b7019215743cf82f700460dac14a83bb08be0e9c09c80a7107e151c04a824702820e941d6841706d9008e10683b90eca1d7c01182bd0049008e40b8a4d052a15743cf8adb00de15441668095028204b424281b312c2008a018c0eb15ce205c526804506d6000c54f86ef0b3e167414a8ad9016e03242ae80370f3e0184018836b15ce2a7c07883cf071e1cec3a783b9078e279c237813902c900c609b848305ee118c01881fd082a086c0aa81c9008e145a018c29515b601bc2a882cd0a8e02541238141010e020c0d9839f082e160a015c0970096145a012c1fd0435008e4b58498800703ac0648ae70006167c2ce80d10882055456c84b4800703a457080031b0a07340e780eb008a05441748e5d00c202dc2478ad9043e00ac064879f06d6118c10d820102de2b6c7878389004a2b8456c820119e62b6c17985a115ce0ce410f8e7319062ae40114025806200cc2e682cb02b60e9c5a18051046606f40d64003808a03ac56c833f013e2b84247815103e6018405b821f00562b9c2ce80c90aba00dc3cf836b0402083456d83b9045e0e241338205027229341668817004a000c0d9813d082e062a075c0c9008a2b9c55c80eb0aa61bbc37b86f915c203d44a880d10a66051c07640f581d603a2076c951091e15741b585d703ee230c1068253042d03a602286ef15c2123c2a980c915ce1be437b82cd149a205c0a880370f3e018456c821f04020cfc0f9802d013e009400180870106142420681b305960e7c2d984170272151c1238372804b1e7c2ae8ae715720dac247820d15b2080456d80ed1186175c12e8215042e273454d8a9309620e2c0e589551296091c1e780e914460bf41e6841709321de417581390d160dcc0cd82cb0556009418e80f481db1df432082ea81d700dc3cf81a281932b941744045808a16742cf811d01922ba437d822915ce034e5748a9706bd03260228ae701a6047456c859d0b3e03440aa844109690116022803715c21bbc07640458192034c08e80370f3e01140d186f70df22b9c068814703ed032655c8ae8808b0114069811d106a1e7c55989510aba018456d847309ee28d40cf82e1156a2b9c075881715b202bc08380f501f60f3c04f8493045a08ea022c0d3023a1e7c01b8061008a068c37b86f915ce034403e81850191011601b811d15ce034c3cf80a9008a068a0c2c5ff15b105f677783470b0a10d20b6c3eb1ccd047608e85e2826f2b8454f8466823b2b9417440ed8f3e068a069c0d315722ba2069c79f01a61be401b859d0345034e19480d281c7356c29140d3957a034c0718a4d15ca2ae479c855d1cba) (ReplayFast.packedGroup 6 0xce474f80051dbe31b419785151a9a0a4c70a84c7084a153404080831d023a5c2b4852b05d239747338e7d1d260984771834b1df21334787843f00ea00c41c082b91dde0f3c0aa88c31de603ac0528f03026a3bfa040cc8309b60cbc28a8d4d052638547148d590496029c6844073800e383456c84911c42320c26d8cf300fe13a42448d431a9a03542dc818f09e62b8401a8adb009e2b9c057806f01d62a7c40b8a4d15723ce419c8e9f000a3b7c174801f1cba39cc7878265084a153446184fd068e095c7408e970ad214ac0388ee304c23a4c73e8e6705be38a470a8d850525018602180150a060a741a683d5021d016e7778edf1ce613cc72e8265084a15346ac8d631c420a4c020c0e500e6004c059401f867a1244057826b11861482003cad90922001c02080b1003e2b62020cae7102e293441a803501522b6c2568041088215744a880030a2e067c218888f07b216cc051404195b2001c01a8ae715722b6c51a8041082603243ce80a903fe2b6c15c8011001a230c030404195b628d45268ab51566016c6798c6d03be001c01a8ae715721e740548d4303fe0aa46c280051dbe3a7c0648e5d1906136c679807f09d22b6426e846b044e139c0f68adb07be02fc0f08ae7067239cc0f48f0f1dde205c79c80af029601cc77f8f0107c60f844db82110082027c15188c280b72b6c51a879d15ce00d405481ff00422acc02d8ab50551016e003803515ce2ae456d8a35082620d40648ad9015207fc3ce8a4d03d227344de80810ab6123c25680af067a230c056850d039e083202cc1fd0435001e1748e5d156a2ae45598ae115b202bc01a800515ce0cf4248881700b22584066828711860e4c0468ae7102e293441a8a9f082a12d40998379091a0dcc23182bd08ba04d40a9822500b61254259814113ee27f40428087000e2bd2046cd8515b2124440b8a4d106a0cf40c780a915c22a7c79c86ef1906136c0578e9f1dbe2b6c679879d146a01fc274848905f2230c1c980ad04d63c3c51180d9011a3bba06cc81715c20e4c56d879d1ce62a7c19c8d4303fe35341128293096601cc0d9841e80b3205c41a8ae1153e2ad455986ef00b102b656d8a35102e293441a80cd0a42124c42f8250811b2b6c51a8a4d106a2b844de80810ec209442778ae1139a0a544e883bc8103089408181b309650186272810080b3124c1c7841103ba037444f88a1044a1d0c12d87b503060164269404195b203ec07c8061047100d657282e8804f071c1784005810200d40028ad9016212d2002c0db15c2025c573803515b202bc0758005157a2b642488034800b036c26f8ae7015a020456c897d149a288c01a8a2b00820cf420a881701d202bc57086ef000a223c4b589610946009c04680d913620f1a075c26f102e0cf416680cd0b2503a64be8a251486288a06dc03501b5039e132842681b72b9417440d784b2320a040cadb015a28bc3ce8647093615d4573897d149a0bf4040883f0b66035c01a82e881af2b9454580d7027e00a42ad871e81af2a2c56d8a4d05fa20fc2ba80810b6609bc19e897d145e0ec43ce8647093600d41c3820b0aaa2b6406380af042a00a4066862c815b02b42558034815b2b6401a80ad01b60dc406b801e819b25941a740ad815a00d2061c49b08da0e440a040ad815a09ac19e8397015e2b9c0028817043629340aa80c30df203341a782cd111d030e56d8a2f01ce191c3ce8a8b12fa030a073c03515ca0ba206dcad9072e12bc57080db157a2b9c40b86ef093e0014057833d04d602b410d834f02aa164c52682cd111d03765708a9f026e09f206dc03515ca0ba2002c0030009035e0e680fe81ab2b846ac834907ed03062ce80c0819f38846418ad91c5211a416f84b907c9032657482e88187126c28c40bf860e0d2429e40bd801607b46a181868167010c10440a795b2137464183db0a15027619083fa80a7026c16f402f8802344401783330222014a04dc4b902450266297812a804713042c88022811315a4733852b1cfa169c03840838a020f740d2407d9932189464b407b8b5601ce20c803b04ca0fe2038c4ad0695014625c82d4809f1e74039807b071900ee71082b10075011e70b8e2901b500760e281a68037007400d85ae808701c40398346802b01e403d83468027004c00a85ae8077095c0e280ca806b2ae4574402f867605aa011c581038100160178ae715ae008c002857500fa2b64021803b15b600d4171833102aa0ae201dc2e915c900d62a982ce805f008c09880428047008c56b8ad9157a1242011c0050046073456b801f15b1008e0118ae505d1008e56b8ae1067a01040c78abd1d3e2ae479c8a8b012e0d245268e2112fa06ec002855318da100456c832f015e0bc46c28ae71ce6350c027802f102e2a7c0258339046e353401183470526172420e82b11c2e135c17380d5084a3a0474b856903ca00d47398e9f1c4200c478781311c1a039c7348e7d1d2609840bd834b1dca111c1fd8e5d05d100d6300828913d602140438509000e04ac2b985930a0e2584441896b013100be27484770939008e6a18ad71ab231b415083db1a11001656b802315b2010c0028ae10162007e1368034800b008c56b8ad915ce205c526897d008600ec0258097153e01440028085010e1424003820b025615cc2c9802f12c2220c4b589230131))) (q (q (ReplayFast.packedGroup 6 0x356c19580e3046a00fc26184a10ad2014c03f409189e20fcc04880d081ff191c25b40fd8ad209cc07f40ef9cfa15a407e408581de01dc04241018ad2172403f8047047d03fe73e80fd8a3601fa023ce21008d01fe76f807e81df3974572851b057e0216710808480ff016402d803d001200d4078807f049e3bbc25d402b81de3c0a013c027005503ee78180f681f3350c18840658802019456e40399e1200e203fcf0900fd03de784831e81eb3c1c01c40f19e0e01fa077cee3089500f6787803c809f06c402740ed8362109a002c005044d03ae15a8226812b0a5404a407580ea2b7a072c1e100c1038617c83af00c1001e635816b06560ad46b18257000e12e40a140dd95ca2a2c30a40db95be15744aa854281b3006408940d5811e04ea068c6210705033e28b839880a7146c73e8e6700a60faa066c7f9075500767108123037e0072064c5b70a4d030e56d87af0ac501ce2a08072804f009c56e40c195722ba205fc0190982044a059ca4d060502be56b85570c3e088a053cae5031a029a056c44101a1029e0e98384814709040514073875201ca04ac12b059a0252051c3e106e502660fe821a811b05fc020408995b2042c2b7408780ee0c6a023c0471ccd0076710801d03b1021628d8403061e0a7c1fd408389da144a040c7f902e900a63238a2f00510196032816a80ff3c3c193407b9e0e0c7a03acadb0c8e2a2c56d8a2f018501ce20a82ac80072af400140718c760d92032c4e10949018e73e804304e5009e03f84e1004d016e21e805b049e3bba02ccee300b10186710841d038a13ca02ec4491e09016e295843a80b314ac77c40579d063a62027ce81085101367408e988083139c0f6400b801607b201ecf3907f900e679c81c2806b3ce42de403195722b8a016c2630499007e2cf852e8027013c56f4011829e2b82006c84500c9001e0ae803a800b05ac235400380062ae4574400395b200c400180b100b1000e2568c8319e601fc6a18d4d003e356c6b1802d15b200c400384db09d20c4401a8ae715723ce42488817149a063c70680af06723a7c0028d8505f2003400182e900263c3c1c083cf1442223a006c02d15b200c40038d43006a2b9c55c8f3919e62b6c248818f1c1a137419c8e9f000a00341b88f0f05d200f2006c0051d3e2b64018800715ce00d419c818f1c1a33cc6a1849115b600b455c8f39102e29343ce80af09ba032401e8f0f144228541c082b9079e0044006888f090a04e401c40139dbe39cc2798e5d04ca10942a68eef1c42039400d801300860494104807a803f00b46a18adb006a013c1748d8515ce00d456c80070922293440b8a9f015e2b6c03780eb003e3c3c72e80311ce6320c26d8cf300fe13a41888ab91e72087c710818f1c1a137419c8e9f000a3b7c17c84f30b720994212854d007a000c44783cf063205f446184fc807b3b7c7398e5d1906136c03f84e906220be42798265084a15347778d4d1c4231b40ef83df02960102016cad90062001c7398c8319e601fc6a18d4d09b613a41888491149a00d45738adb0f3a087c19e8e0d015e3a7c002836b091e054401082e91186016c6ad8d6300ba000c01682f311860544247836b102e2b6410f833d015e154c23181cf08a6033402b84ff112200f421682e5124a0134030402d841a07bc19a802d013e1e742ae82671cba3c3c1b58ab91e72205c5268e21031e0ce476f8d8505f213cc13284250a9a018c37c82cd0b822acc447811512d6033417f8d7105d616ac09c8e15007638a47408e970ad214ac0388ee304c23a4c73e8e6705be38d4009828305021342031c79d0aba099c52683b901822acc55a85c1022a0bfa02ecc8319e601fc6a1805b0062001c01a8ae715722b6400282e91cba00847878e731e72124456d818f1c1a137419c8e9f1dbe31b40ef80e109e60994212854d1b0a0172030c1cb013e07c202ecc8300fe35346ad8d631c42383476f803f02963a0470a8e97019e022202dcae7006a00c40038ab915b202bc461800505d239740108f0f091e0dac7398c8319e601fc6a18d4d09b613a41888f390922205c5268adb0f3a38840c7833d1c1a137419c8e9f1dbe0d24377804f153e01bc1c9834701d6107455980a50a4209944b58961039e1094106854d1b0a0be42dc82571d023a5c2b4852b00e23b8c1308e931cfa399c16f8e291c2a16ac1ef8c6d0aba000c10183b906261702018c4ad000e2b640398d851906136c6a1817f09120be401a8ae715723ce457084910376063c70683391d3e001403a82e900b6001476f8e9f15b2001c7398ae7006a0ce40c78e0d00e6361464184db1a8605fc24482f909e6124403a82e91cba0994212854d0aba1e7c55c8f3915c21bbc710836b00623c3c02e800506d6000c570803515ce080c56c8073082a02bc03780eb096a0af423181c9048e151c040405d87da01741498d431a99017670a803b1c523a0474b85690a5601c477182611d2639f4733805d05bd016e02d8ae7153e0114377837102ce1e7c2558063066e14b42ae8203149a205c123854702e6019c42285c10582223c50e81210f6a1efc4b08ab30619016e787805b1a9a0bc46888d0880bb017409b80608103145c04c407595b2001c7398e0d092238840398d851906136c0bf848905f216e40c784f3006a2b9c55c8f3915c22a7c40b8a4d015e) (ReplayFast.packedGroup 6 0xd2455c83391cba361474f84ad156600a46ac848903ae0be40308951129611e47068049017239cc179821b09e6129c1638155026606a42a6812b1dde10e440a803d0166002405182a5006a05640788333004e010a030cae315ca05dc56b8ae300222b645738add005a017c0a4817115ca080c14a8a9f149a205c100803f016a184c23a83870592151c34a82ee80ab2b6c0378551041601540378ae315ce2b5c10186ef0f3e0b3418280da80ab2b9c40a8ae315ae2b9454f855d0f3e022c04684fd00260502029ca4d059a0c14053811b0232226a021c5d30b56108a01fc1fd00be10dc14283ef043500b60088ae315ae05243df87b515ce008c5728203052a2a7c377855d0f3e00b44a5895500862b8c573801115ba2b5c56c81fd15ca00b40a48203052a00fa021cadb00de154416683870a8e0c1420b8499048e23a447084a30e52057c09c89fd06e500fe5268ad715c600dc3df87b515ce080c377879f043605541c385c1023e036a016ca4d15c62b9c0088add15ae052401b87bf0f6a2b9410182950aba0d6c01f8d8515c62b9c0088add08022b5c0a48d0900ca13a4572855d153e080c14a87b50f7e00dc526881706b61e7c0458ab3005a03e417c84ad15b2350c07082011ab22b8c573801115ba06ec684806500463b7c56b8ae519062b64377834915720ce42ae8e5d1b0a3a7c3cf836b1a86122c2d5803b01ce1534021810d1185010e6358065091616ac0398e73066612841508100807f2b6c0378ab304160b342e0830501a100b657280b50606031410585c1042e2a1c262402395ae2b941018097059a0182008cae30652100403a8d8515c62b94008828b1c1a074456b859f007e0b446ad8ae115ce2ae419c8e5d1d3e1e7c56c8353190639cc56e821f00be080456d8cf3018613ac0b58edf079213d423e82f909e60b1c2a68d09005a0cac64b802f0c3e008a008cae306522b5c01f8ad906a62b941318ae3008602dc23c8c83002204fc0aa806b05a2356c5708ae715720ce472e8d851d3e100417b8e7315ba087c25a810515b633cc056816b1c1a342427a850506560be401784f301960b1c2508569032a015401680d900a5015656d8ae50aba2a2c07f8575011e085a021cae715ca230c1798d8508022b8c5738ae1007e2b640088ad7095a1e7c37b81a315ba0804679816b0a0a2b9403580ad1c1a13d417c84f315b63424195805f02e204fc0aa835304c60b446ad8ab90672157472e8e9f06ba39cc23c82c706b6022c10b80891516320c0cc8edf005e02bc2a680238046014a008c4ad15ce2b94105803f15b20d4c13182d115c22b5c2ae8d85002202a47068e7315ba342410f802915b633cc02a80b7190611e408280dd011a00b4043804280ab2b8401f8ad900222b740148cf315b634245738ae51ce602a4706820b15ae15746c2805500ee055c03c8925063601fc0168c8280ab2b9c5718ae515c200fc56c80111ce636140548e0d1a122b740148adb19e601b410582d115ae1e7c0408095008500b65738ae506723974200807503a2019427a82f909e60b1c74f8edf0a9a0cac1688d5b15c22b8c55c802f00a6032c0e084a1005a15a4777805480ff0334572404395ce2b9419c8e5d080201d40e8806509ea0be427982c70656356c5718ab91d3e0ecc07180cb094215a40ca807f0086146c2878e7d04e609c42e48d430541020656d898f1516024c5178647010102365728921085d00a6058809880232b9c572820b007e2b641a9826305a2356c5708ae315720ce456b855d1cba361474f879f080216cc28b812b019e068c641836f013e05c456e8d090402017c0328adb19e603cc73984f50a0a11cc19582f91c1a2ad401784f301960b1c2508569032a00a40298d1b1a3a006426083a100461ba408982d700aa252c77781d3002100a656d8ad70aba25f454580ff0126031c01440759a860232008cad715ca15743cf8011077208bc10d81eb017611e201fcae3065201d46418ae315ca0a2c6848add15b22b846c28e9f017a00fc5708ad915ba080201fcadb19e639cc01f40bd95ae030c100407595ce2b944618ae30652342456e8ad915c22b5c572855d1b0a3a7c5738ae30f3e01d42ce8c831ce61e4c1008adb017a28bc07f8a8b009615d426c80c7019102f65728ae715ae2b6c67980ad007d01d66848d8515b22b8456e8ae51d3e01d41008e7315b633cc2398c83007f383476f80bd0802019427a82f901ca2b9c57283391cba0b1c2a6832b1c422b8c55c802f007e032c26180190982128428180fc80870cac200806509ea0be46ad8ae115ce2b8c5728ab90672397402185911906038c029407595b22b8456e8ae715c62b9456b879f1516012c14785b3040201d2030c097052e04aa002ce2118d610040b584e900c2107417c84b9000900be6ad8ae118d6019456b80e3017e00ba068c11b014d01461958e2100ca08d42d584c318d6011c0288272809f03b42cb804e80ab31ac76f807f0ba6146c02d8e7d007a09cc0048271006a048c02a80f08057111c015409b98d6011c04d82728123024456b407d9c4216e4635832b000e08d425085ab0ad2130c03f851b1cfa09cc028816c80a731ac1958e9f15ae032c250856900fe146c73e827304e2048c1d4807d02f217246a182a0807f383476f8c6b080213a402084f505f20394163854d1c42)) (q (ReplayFast.packedGroup 5 0x383406584a10ad23884091801100b2016c01a824f01ea350c004801d005100d677784bb0072002401a80fb01ee3bfc780805d14020f8c04e8446805300d41fd8028805f00d4004c40f001100b672e80cb0986397457284a1009a018c055401b8456121c02b4015883a13cc00d801508660282015cae915ce263408b80d2805300ac03d402799063424679832b15b62b740178ade802339740238e7d0021008e01a851b099201ea005c00b00ca13b2009cae30f6a1e6c0d140119cba0212003cadf000e2af4571400795c6001c55c8ae8800f0ba456b8ae300222b74009806700d20b0401b802d15c62b94009828b1c1a3614635840115ae167c0088d0900ca13a402081d115ce2b740dd806700d20b0401b8845003e33d406b80eb05f213cc0b48ad9095a008c76f8c8306922ae419c8e5d1d3e08040038d590b7608d464c85ab1ce60b54014400795ae2b8c009800d0022019c03482c10f7e167c5598ae506b60adc0118ad915ce2b740a384ad02e200dc00380271dde0a2c7068d850802342403284e9008207440dd8845003e33d406b80eb05f213cc76f834915720ce472e8e9f0402356411a85ab0196039c2a68439007a002401a80f10ba615a473984a0805b2b6c422801e8053032c16384a104e205b42a680ee801f003c25a402780be10dc142814d0435008e56b801115b22b8c5738add000e2b940098ab300ce01a41608ad7060225f43df81710aba293440b800d007e0ed406f80330a6a0aec0fa400795c62b9c0088add0376100456b80131a1201942748ab300ce01a416080370f7e1ed4572828b1c1a12b46418ad904060d2455c83391cba36145268817108a00342e0801f111e0b0c67a896101ae03ac17c800715ce2a7c5718ad706022a2c07482550811001e0038d590401001e76f8e210b72100403284e9008207440028e9f00a2001c11580e703b639cc03e401380522b5c5738ae515c600441018023052a009c56d806f0416154440a80b715b20d4c13184790aba02340378ae315ce2b5c5728203153e15743cf8ab51566004c27e814102120fcc06a84f10122014c1c1402995ce2b5c5718ae50022080c0118adb0aa22054037820b052a2a7c377855d0f3e293455a82cd012a151c559830509fa004c052802912c223a425183b8805329340a0810907e61702011cae315ce004456e802315b22b5c5728203052a00a40aa84b4805304ac2a38247082a12d41bc8133091a0fbc231845c804f2b8c573801115ae2b94101829502921ed43df805515c62b9c0088add15ae2b640fe8023082a00b41a9826318d610040a48d0900ca13a43df87b51dbe2b9410182951906) (q (ReplayFast.packedGroup 4 0x1704447896100262874559812106190006003826b09560dc456b804505d22b945738adb001a0ba45728ad70aba1e7c56d84971c1a33cc6358d0900ca002c5738007005e000455c80231dbe011477783391cba3a7c7108ad91b0a28840e88c83003e00140048ae715ae2a7c0938149052a1d1c0ce4009804e356c041801509860be403b815700f200ec18d80e70a9a39cc008802d002e00642b482190a06174c21c8273001100560118e211a1201940418cf306560ba45728ad70aba1e7c56d84971c1a002c0ea80151ab62b645738ab9149a3bbc19c8e5d005e3a7c40b80071b0a0be464180270b72130c01d804f0a9a2884447896b0052009421c84c10136006c2b485d3003a12ec28d8e731cf900965738ae515723bbc19c8e5d005e3a7c1a38273003615a42e9805b003a12ec28d8e731cf90036570812700de0b3400f85510a8e0c8c271400185d22b9456b8ae7102e2934025800d000e00d40b382e915ca2b5c56c81fd001e0b1401281b7000100365708a9f060200cc55a80df08ea003413d8ab3057500d61748ae515ce012c5458ad70aba1e7c56d80c30c8e16cc38f402f957a2b8a014cad704f213c404583c912aa252c1f44023800e2b8c1cb8adc803b03d407d802e801303d473e80230011004672e851f094a13b412c80eb05f2) (ReplayFast.packedGroup 3 0x56e8adf0002000c5714001800a2b940158add000e103c010800515ca00ac56e8ae300160f3c0118007149a2b5c000859d0b3e0a540228ae7102e223c50b82cd016a2b84004400b800e0dc40178ad9000a2b9456b8001016e09ac573832506460bcc17a83c5048e0a442a383f505b100260aa8ad70f3e2b6400382f305ea080416c8adb0b9a01c2002cae301820ba2000cae3000200c4574400195ba001c01080010046001c13584ab149a0dc456b804505d22b942ae879f15ce205c0b383c5048e151c0028ad903fa001c13582e915ca0dc42558ad702ce0f140db800e800b2b8454f81270dde2ad423a8067108a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000008000000044004000000000000020084820000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000008000000044004000000000000020084820000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000008000000044004000000000000020084820000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 83, 86, 91, 101, 158, 170, 174, 207, 231, 235, 251] 0x800088000008000000044004000000000000020084820000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
