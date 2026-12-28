import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x123896)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb4561234)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xeb5cf252)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e895)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdfdb824c)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc4d82302)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12e82c)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x11e23445883) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12581a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x102139) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16626c49883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1288a0)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x121812)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16629451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xff5f725e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c434851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb8569236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee5d5254)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2dc578a7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e440879)) (.fork (leaf 0x1131ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6785f)) (.fork (leaf 0xf21d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc157b2f4)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x72064)) (.fork (leaf 0x17a2844e89b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3746d89b)) (.fork (leaf 0x10616d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc8250)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x122894)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023c4778ed)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd55a3246)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb6565234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xed5d3254)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c4b857)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c4e89b)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12223c46889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba24c)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc33857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15626c45883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdbdb035e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbf57723a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23644c859)) (.fork (leaf 0xda1ac2682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1141f7)) (.fork (leaf 0x16a2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe6dc6250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xce595242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1422741081d)) (.fork (leaf 0x1c62ac51883) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x19224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e478881)) (.fork (leaf 0x1b22844c889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b8a6)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21b43584d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x105145) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1422744c821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12f8ae)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61bc3686b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3344e88d)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12689c)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d439865) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc357f23c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf7de825a)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb255d2b8)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe95cb252)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd1d9c336)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff260)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2bc53827) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de33c5786f)) (.fork (leaf 0x2022043e861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd4da2246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb5563234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10ea1b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12a8a4)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c63857)) (.fork (leaf 0xf61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1722dc4c897)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe05b924c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21dc39857) (leaf 0x13c848))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11f88e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfadee25c)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xd219c32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15623445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcd593242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219422825) (leaf 0xffdf825e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10114b) (leaf 0x124898)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb956b236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeedd63aa)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10d1df)) (.fork (leaf 0xfa1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11e88c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12d8aa)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb155b2b4)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x129822)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021f43a83d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd159b244)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023c4778b1)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11b806)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xeddd4254)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12789e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc33857) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758730c)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1101d9)) (.fork (leaf 0xda1942682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe75c7250)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1308b0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x720d412815) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf0dda256)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b435865) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668c5)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe45c124e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b875) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xfedf625e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1b43582b) (leaf 0x134838))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de33c5788f)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f636c698cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb355f2bc)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10f195) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xea5cd252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153876))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x103e00260)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0xee1bc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x2022043e879) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd45a1246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb4d62234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12a824)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c4b857)) (.fork (leaf 0xde1ac2582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3545a895)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdfdb836e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11f80e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12e8ac)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45582b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63dc79873)) (.fork (leaf 0x13623445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12589a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbdd742e6)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10815d) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1da1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe5dc4250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x121892)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c629451883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xff5f73ec)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xda19426845)) (.fork (leaf 0x1d22a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x18628c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x124818)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x139842))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb8d6a236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc78881)) (.fork (leaf 0x1722644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d53a8)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe37a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142854))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d439865) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e80c)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x79072)) (.fork (leaf 0x1422744d81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12d82a)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc838e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021f43a86d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd0d9a244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469853)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd55a3344)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x108a0f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb6d66234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xed5d33a4)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe0dba372)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239471865)) (.fork (leaf 0xfe1dc39857) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758723e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 10 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 17 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1b43282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xced96242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x130830)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63d479873)) (.fork (leaf 0x15226444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf05d9256)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3545a875)) (.fork (leaf 0x340580a012223846010) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x106a0b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107145) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xfe5f525e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0xde1b43584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3345688d)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf85e925a)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe9dcc252)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3946686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x114a27)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd4da2342)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb5d64234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x110a1f)) (.fork (leaf 0x110197) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xecdd2254)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xd618c2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee35c5b897)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe05b9370)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc658523e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19623445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdbdb024a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125643274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11d88a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5602c)) (.fork (leaf 0x1b62744d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43582d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c678cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe65c5388)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1662ac51883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xffdf83ee)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3d479873)) (.fork (leaf 0x15224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb9d6c236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f478881)) (.fork (leaf 0x1722844c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b435865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf37c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da39452865)) (.fork (leaf 0xee19c2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x102145) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e899) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12f82e)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12681c)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2744d895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xf75e725a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb1d5c2b6)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1298a2)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a452889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c4768d1)) (.fork (leaf 0x14624c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c436869) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb7d68236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1b22644b889) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeddd43a6)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfc5f125c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023c440871)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63cc69873)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdcdb224a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439865) (leaf 0x126645488))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x6d05a)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf55e3258)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c738c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x122814)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1922a444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd9dac248)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61cc31833) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbcd722e2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf15db256)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x128820)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b839) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcbd9031e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227448821) (leaf 0x150870))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xfedf63ea)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c63897)) (.fork (leaf 0xf61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x17a2d44e895)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2b44680d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdf5b736c)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744a81d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf95eb25a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f636c6589b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xeadce252)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x123816)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e003fe)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x65c1424427877a12b2212c3cb099e128a210c8a7115a26fa201c8510805107e44a888f137d10160e3882f0807215410643ff860e080a1fec103020a082a1f2c95b129a12a21e4c4d109450ede25183b586f20ddc10143b38fa226aa0e3c9ad1056071c41743a38ffa221a1d0c35706ba082a1c9ce271c6d0af615e8c9e871b0af464e4387857a326a1bac2bd19310dce15e8c96845f08bc5d84371845e2eba1a1c22f17590cfe1178baa867b08bc5d4423384662e8a19bc23317410cce1198b9e866308cc5ce432f84662e6a126c24d17010ca61268b7e864f09345be4323849a2dea18fc24d16f10c660058b70862f0a5c58e4315852e2c6a189c29716310bfe14b8b1685fb099458742fb82622be217cc13115ed09e613c8ae685ef09e4572428185022b6214ec28115ad08d6564829d046a2aea17ac29d156d05764d0815c85e726bc4418a67110d0bc64a685750d750b6e04f82d7875603d216ac30308a50b264d7881311562202163c9a90cd628f433442c5935611f41768348858719b42fb8652858301d410142bd9926000464a42bb8dba1b7c37086e3041a0a9e3f787f3137d0a8e0dd89a8854303d401780fa852b269c3298a370ca109c65778af104d315dc4d6424d96ea084c5bb4233972e2e640adc60502b626a2118cbb3176a064e0c989a70c4626a2117cba5042e2e9a113cb6116be2cdc4f4400b80162d345ae400b854208c414b8b1f04ca2c4414a8afd04f22bb4138822f046609341348227001638d47198a7c8017002c5454227844e2a62134c269154509361268ab0846708cc560422f845e2b42138c27115bd08c614b8265026209e41408b33166a2c845918b1d161a2c3c57f8af915ce2b64151823504622ae455d8ab5155204d455342a3959203c456142a1852e09940988b4916962cdc14f8b2f163a2c3c57b8aef13b62bc214fcb3716422794591429d853a2a941078aa6853b08c455442979626085458a426582620a5457d4131852e0a74132823504622b2c5668ac515722aec55a8aa902622a9a14ec28115b50a5e13c8ae8852b0a54140827115b90a5613c8aea85032b4c0018ad484f32b841088ae284e308bc1328ace845f08cc1178abe846709341198aae849b09a41268aa084d309a41388e331c6229ea138c00b151109a61138a9684cb08bc11a8abc845f08cc1178aac846709341198a9e849b09341328e311c5e29e2132c00b150d09361138a94846b08bc1188aaa845f08cc1178a9c846708cc11a8e2f1c5a29da11ac00b150908ce1138a92846308bc54d8231046638ac7148a728467002c5404231844e2a3a117c22f046238b47158a748463002c541422f9522089e4d08a8c8017267453f4009801228d40054225801228cc0054223801228c40054221801228bc005421d8012288c0054007801228440054005800a273c0034217800a27340034215800a272c0034003800a272400340018002271c00142138002271400142118002270c001420f80022704001420d9346267c4dd420b934226744dc4209933e268c4db4203933a26844da41ed8016265400441e7931e002a0f2c9710015078e4b7800a83c3243400541df9212002a0eec8bd0015076e45d800a83b322e400541cf8eee001a0e6c775000d072e3b9800683931dc400341c78ede001a0e2c76d000d07063b58006837f1da400341b98eca001a0dbc745000506d63a1800283671d0400141b18e7e000a0d7c73d000506ae39c800a8353186400341a78c2e001a0d2c615000d068e309800683431844003419f8c1e001a0cec60d000d066e30580068313182400341878c0e001a0c2c5e90005060e2f280028303178c001417f8bc2000a0bec59b000d05ee2cc800682f3165c00341778b2a001a0bac593000d05ce2c8800682e3163c003416f8b1a001a0b6c58b000d05ae2c4800682d3157c00141678aba000a0b2c559000d058e2ab800682c3155400341498aa6001a0a3c551000d050e2a7800682831534003413d8a52000a09dc527000504d6291800282631484001412f800e147c002412d800e1474002412b800e146c0024129800e14640024127800e145c0024121800e145400240eb8006144c00040e98006144400040e38006143c00040e18006143400040df8006142c00040dd8006142400040db8012141c00540d98012141400540d78012140c00540d589fe0022068c4fb0011033e27a8008817f13cc00440b589ba0022059c491001102c62478008815f0bfc00240ad85fa0012055c2fb000902a617c8004814f0bcc00240a5858e0002051c2bd0011021e0ba8004810b05cc002408382de0012040c16d000901fe0b4800480fb059c002407b82ca001203bc163000901d6098800080e704b4000407182520002037c0b5000901b6057800480d702b4002406981520012033c0a70009013e0528004809b028c002404b81020002024c0770009011e03a8004808701cc002404180e2001201ec06f000900de0368004806301ac002402f80d20012016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x144e01c89a7041e009c012803b006e00d406a89df0bae26a407f8513004e009401b89df0b35144e39b89af113a22c44c0877b0a3e1e9444584f50fb210e40d882090a36187430182c70cde068439381e30a3a291436c41a182f214540b5816d0b91035601b8025004e068406a80fc869b0d344d544c597e2301a124cc3d049230fa0dbc2ed06a905fe3a7883081ab06844d38039006a00dc01d8003005200ac0128027041e03544d985110a2606dc284817f0bf226c425b81f5078612a451084a482ff166c4d389b30a22144c26280ff075626ac4d7877b0f4a10e40bf8591135905fe2e4816d02fd06de01480d5005626cc0db89a88a930f2c23e84488a0b20cc4d644ff836208220dbc3cb08fe11220d8c1b1036e1e8a06ac1a1007200dc01d802900560094013820f0bc2035430089a70cda175c07f83ab075e1cdc4d789ab113a1dec163861d0a0a13d4104848f135913d64d785a1103a22220e1c9a70cda18742f7865081ab269c014802b0a0a167c0148037004e009401a803b0342178407f873701aa00e44d3820f07560ebc4d589af113a1dec28f87a50fb210e42bd81c302de15fc0b6816b0b921c843948727050e14740fb86d90c06082424789ac8387083c0138029006a00ec01c89a7135622743bd87a50fb2147c015800d0aca13d439087290e4e147414381f70dae1bc44df8903038513d64d58529134e14240bc85150ab2180c27a8209136206bc1dd854909fd14764af851c8acb1594279417982f205d42e4457b935e22742bd45e1806e009c01281a10bae26a20e1c77b0abe17820dec9a9038627cc0de45e18a1e1e922ebc2b301fd174e2248a270899155623e85548b5b377c1108de08b3f009c0d08037004a166a2ceca09050d166e15880fe8b331dec44441a1808200ac01289df0342124a289c7190a25142e1068755106506860d08029007615f44d38039000600ac10785050a1616444d645978e6e03e22cac3bd1361164e4af89630a1d164629489a70ae215ac24787550b220834104866d0c3a19422c8c5290ae215ac2478755041217bc10641a18056277c0208025092600ac01489a70a0a00a401b8027004a00ec107803913be15f40d0850b134e03e44ee8737001a02842c887210e521c9c2898287136607dc4d7877b09e61e9428f87d903c6180c104848f135916460138025006a00ec01b803913be03e4050850b0afa2774001820f02fe26ba2c7cd2f1a8105fe2e585a10e6e05fc4d6458d9b0a08746c3458b9c0215da0d0c0350076269c24589ae82ff14240d0848f0412180c0bf86da8b130acc07c45878796128a2bec027004a00dc4ef857c8b0b123c104457d93520acc07c457b8b4a25fc3bd88848af326ac241834c8447088c7054577844638222b0c77b1355157e4bc89908abb12ac50384a28ab3269c32d865d0c9d155e1448a05050915561dd8448833f269c327819f0c99148e29189a68aa726bc2d2897f110d15464d3866d0bde19522a7c9a9090606f22a6c66f0ce626fa2a5cdb3083a36d22a4c905089114f63ea8a3d0fa514ee21c850f02fa05ec003866f0e7514a63d18a630f41088e70282231c0d149e3bf881b0e921d1a292c9a90cc618cc3304523830e062432545218d5a1aac10444b3903212ca28fc7db11ea1e920f1c5150da2078c28ec963137d146e35486a7041114666e588ff1b99145e2d085ca89bf269c3d284df0f6a1edc31a863f0cc9141e4d7877b09c113f630182088997080414244c5913a26ba259c8170411070e0e189a8895f00e44d7889d134e00dc01d8025004e1dec07c8737056612bc26e87a5098a18d431f82c6895f14544d780390ef600d444e89a70076000c014802b0b9205e427e88f511fa13ec24084af0c6e141a257c9af113a172428a81ab02f21dec10784b3095e1ea445488af099626fc3a486ed041913f63d284fd0a11145636d8a570da5144e39481f5050d144647c88ff13620f0c225450d8cc2294c33141a18b9214240bc81a10872143224dc49b0cc1143e3ec87db137d143610687550f41142e44e89ae8a13269c3268a530c95141e32082c68a0b23fc27d8a290895140e0e7820c89ff26ac3e68a630f95122e38c848a89fb068421c44fb91f223fc18289b089f31d6c4a388da880b10144d644f58be608243bc87510f45137e4d98601134e1e8c3d287d90fb610e426f87210e4e06cc2d889bf12be1bc40f2c93d03ca1672279c81d0d5216842b144e3881a285c20744e1935e204c455888a89bf269c32686590c95137631d8645058d132e2e585c90b42082435386db0da206ac0f189be898b26a425787b5096512be4d7820f001e221444585a110360824353861d095d12ce4d789a9041e003c24d86610f6e221444585a11036082435384af8da224942f6449b935e26a430e8a530cc61edc442888b0b42125e40d8208892726ac1a88a1506990d461a889aa8297052c2ff89b089230acc147448f8ef212363a787a2891722742d285ca860b0eec2274301860a0c04101448993620fbc1fb80830832082a243c9a902b211fc15143ff86120ffa23cc47f09021982236c9a70a6e19c432a446b92ca1b42234c2130d3a17c42f64467929a24d2230c29903ea0a2a22dc1e9051d06f60de89a8888325cc4a288fd131110fe4d9893b14de24da21cc7dd0fae0832219c4eb040a) (ReplayFast.packedGroup 6 0x342c1b78d0c8017183c308822f046609e45ca824d062a0be4005813104ca0a5c5b88b73053e039c5918b6115e216ba073caf7161e0c645908b5f01ce2bfa18ccb1d16122c6c5988b45169a2d6217cc2f916560c641138b40862b0c641138315168a2d6c0058b728c2308c45df460f97a62f02194c231177909e6194860f06262d6c13c8315168d183e5b78313169a2d52189c27916862d0414f8281846a2c9a13cc23505f22cb211ac3130c1e184413c82810c1a08d2308c27115e9183e2f58b048c1b2b0c01d8ac48c1732140038c868c1333140028cc68c0f26bc669827319a918166be83af1af517862f089b11b9a23ec6e545e19b96118c6e644b98bc237dc25c8df48bc317844d945ff9c2e089470c43179c3e0024710431585f22cc418b85eb04ca2c3217cc3150bfe09c417c45ff8bd62c222f7ccb705de32d212ecc3d04ba30fa2f5caff01422c022f4cb5f16c2177c2ec820c8bcf341468c8d1b1a16343467f8a1f19e9178e173830d0595175e3ac88328b6314cc32a41c1936207040dc88d88b3f1d543d5459b8dc21b7c21c457d8fc215f22c4c56f0d7515f63f2820c877b0ef420e840a884736cc2118db48aef26a4332818902ca08322a3c9ad0a7629ac418453b905226b20c4c9a901aa062433245259aaa355c43289ac8a4726cc4998a6b12751466037806d04750b5623e82d4897312e424dc49b1361129e25389b28a2726ac1d0820b00ae124a27ec2ed080d137e32789a689bb26ac1d584bb80ba0d22257c80b135d126e4a584bb1365125e22c84651379018e1fe820b008a039201dc03b00c626a21ecc4190836082a061c0c10186080a1ebc3d907ae080a188c7ed0fee083217ec9ad0eb6224c40382fb928e0792139c787062226aa131c9ad105e297c418424780fa021c20641e5905626b20ddc8db136106d644389ae8363091c10541ab90c2219c10641a1935e2224525888a82f308ec4ec823e81ab19844d440d188a2287422540c98136032407d406585ca1064020c41113e6102a01ec8a9115e26fa01dc0650a8e26aa01cc68d0d1226fa01bc9a9135615e4241854f069206ec053807b041500d640e8496804b00944d984eb01a900ae3bf8208804f26bc40d8026805326bc0d880278efe220a012c5131af6035401e8beb178200a45d9803716be0c641268027164200945618235050209e417d82fd062e2cbc01a8b37168a09c457a8b0b062a2cac5a08b5b16da0ca45ca8233045e2efc5e9803b156a0bd4563829d05ee2bcc5838313164e2cf45ab8b69064e2e4c19b8371177a2f3c5f48bfd134e00e40208d0b003a331400180190056334c1078b4d01f203f45a880d113ba15f40508b651c3e30a458083230b2e2c0c5c782ff06662c941a18b3b17762d3c5e58b6317ce0c7c5fc8b8b18260cc419f8bb9178e2f8c5fa8c0f184e30e42c482a904e6098c1368bd7190a314c6338c0117ba302c5f88c23180e30d460f8c511862313424d88f511fa13ac27785d7135e1dec44e84fb036e24142f281790e42137431d86450c02180c3328209103613fc179888b0b6e16c445488af0f6e14744df87a90de206cc0f24179935e1dec44e85e5041e13842cd89a711f226c41dd8d8f1a8a152c6b288fd11ea004425788a9035622bc45489a711f217846eb8cf5113a1dec7078de91b36370447e88f518f2318c63a8c8319220af462f8c731902323c1c68cb319c2206c0d08d230c02369c27f8179187e311c62d8c7118fe32341c38caf1986334466f8cf11a0e347469784df0b5a16346b98e190a3233840d981b519461ea465b8cab197e32f46678ccd19ba336c6768ce91a0633fc68c8d151a5a34ac6a18d3f1aa235346b18d6d1af2360c6c68d971b4636bc6de8dc71ba637746f38df11bf6380c1118e131c3a38941c98e231c3638442bb8e011bf237b46f28ddb1ba237146dc8dab1b3e36546c58d811aee35a46ae8d551aae21a429d44df89be06bc3d787a889bf1d1c3a789ac8343068428a852309fd06ae27e851b0a2a078c33781ab058e173430e85e2895f26bc44e888b09ea167c24b449b804e009401b8513134e035407e857d0b2e1624050803900760064107800d09d613bc4d7889d0bae1dec3d2849b095e22bc3da87b70a4a180430184390aca082440d82f30b6e137a257c49b01aa009c01280370a2603f407c89dd0afa26bc01c85d70ef6227427780a10076083c44584f5110a06c42db82090c0612ba2f2c9af0b42207444145e38b4208222f0cdf51bee253c4d645238dda1b9c4df44ff887208343a487a8893700940158041007203542898027006e03f42be80a10b2e06dc277803b0b1213fc4d389af113a13bc107800d13561dec3d287b50f6e126c291860308721594104848f135913fe01a8027004a00dc28980fd0afa03e44ee85970072010401d80030056083c0db89af113a26ac3bd888b09ea167c27f45d7804a144c01582c48b3737f426c8dfe836f11f40db45138072144c4ef80d5006a00dc01d8003004a009c10780ff0bae166c15b84ef075e26bc44e89a9134e0eac4d5877b111613d440d82090c0613742cfc603134e18744d58551034210e410687a9037214f22c8c47d089d156637889be8a27144c1d589aa8a27083c0138025007600dc01c80d513be175c4d48513038613bc4d7889d11621dec44584f509fd))) (q (ReplayFast.packedGroup 6 0xc0c22747b189ae055c203479f84160f640a6840c8f3b34d46a5478f9a6a351a399cd111a4d1cb617b8cfa8e57339467d460b99ca3402303c60b0c0d1c766218c568d3b310c62e4611865e30b2306cc191859182660c8c32863f0c7c60345ff978e2f8a2f7cbc717b90dce19886111a250cc617b860919f90bde2f782f706620dcc65445ef8bde339a17bc5e105ee1ccc63745e18b5a1cb462c45ad867a1cac622433d865e1c74617432f865e1a7460d432f863e1834604431f84620cf45f9423184620cbc5ef4231863e08c45e44033801e0034107805d060200ca2b2c3af116513c6108857f0ac9136e3928225114223f44ab898886e326143fd42d989b60b62130c4f104c108d611a8370853b08d45a8829d0bfe2d9a18fc235063e17845a944b98b5a12e239cc5ad0e71181630287388f1336bc6df47879b6236f23bbcdaf1b791dd66cb8da48ee7365c6d147719ada0e1a3b7cd511ac51db66a98d608ed735446b047699a5e350a3b3cd311a811d966838d1c8e97342468e47499a12347a3a3c34319e10af663182bc8e8b319415e47439876313a3a0cc39189d1cfe61d8c508e7b3044612400b80162ffa1b8cb51063d08d61b8823516510dc65928b3e862f383c18b43379c1a0c5a194ce0f1c250bd67068e1284f309e45f3400b84f2002c5f4428185ea2f2a13cc73d06520dc419b828104f22e4a39ec2f517a11cee17a8bcc862f384418b42239c06088a25ccdf309711ce66f884b88c6b37bc31a47379bda18d22d6cdc90b5918166e385ac8bd737142f5438d9b860e321c3cd79070d0dd66bb83748b1b35d42c686051afd16362c68d888c2333e4304c5ef19c50d0e6588342867f32b419f433399560cca303cca7066117be1b986070c1232942f78cb88c13182466446078c0e335a15ecc7505790c8e639832285ff31c417f460b98da0bda1b9c73306e6182c635861118f5182e3058c888e673154396cc410e5730ac38ecc170d3b3014306cbef067b2f6c197c23117890c7e5b2829c846317fc118833d065e2e1c5b1831e846308c45db45ff969e17865928b3a84e32ad41384393956609c218bc393062e17fc70e4317862e38921c9c3930bc217fc70d45e1862e388a2d6c5ad1bba17846e945ad8b5a379a2f5c5eb1bb617846e845eb8b5a37921c6c38d1bb217846e7438d8b5a378a1c3c3870c0a360a1c3c58d1b190dd61ba86051b010dd62c68d8a86870d0c1ba85ef19810dd63048cd08687181c66f433f867e0d0c2f78cbe86871824667433f8c0e3372199c333067e17bc65e433f8c123332199c60719b50cc619883330bde32ea199c60919950cc63038cd8857b0af4198861119050cc63058c9086470e34191861119010c8e3058c8e85ff0e1c17f861118fd0bfe3058c8c85ef0dd417b861118f90bde3058c8a85eb0bd41a18281171a0cca17ac23117750a7614e833f06620c8c5c4429d84622ee2138c2ff0bd609c417b829d05ea18322f1cdd50902375a2cfc8c30bea1a742f643b7936613341db42c1936613441db4153930211342298199058104ce109818d02a604ca2b3cd551aae14942cf45638422159c2b145d7935a21642eb40898422023404445b1899a15722afc0010bc5149e4d386710b610b2e00082cf077e0b2a279c2130316055409943c98002149a185c21109e50026004855e85870b0c4d342c986060c2c16489aa86f726cc1bd83c888b70a6422d4711936625244608934884b10944d943858716277c1c24709850e27f4145453d8a7a26aa05bc215016d199633289a88cd719ac4d444a9895226ca251c4a3136512ae25589b28ccf199c4d446558caa269a382c0010e8d088611089108dff1f2c4d544f7844a13da37bc83113591bae41689ac82bb056c0ae46e580020b2a363c82f1359156e001855a843b087445f46b98faa26aa35ac7cf13551ab644589ae8d57220c4d7468d910a26ba1f7c3ef13611a261098132877308741dc461b842e186a342c211011119fe10780328cf722244d743f787ee26c21f9c3f313610fc61f889b087eb0fd44d84079800601e22f6c2130bd90afe00382be8cd322044d7434b869626aa331c8df1361194632889a68c97192c4d346538ca6269a326c64d134d198647089b08cbf08944c4435386a626aa1a4c3491355197649b89b28cb724cc4d9465991b226c2327c93d1365192649c89b28a7f24d44d944a5894a26ca280c2110ac50c9e0048500862714fc4d34281864e0c4c5b4822716d62d345a88b3d05022c840668b2286272d34189464783d2191615882908c8726bc44b85a505e51906186830f040518fe4d7888114ca06d231ecbeb0cea2fb227cc4f9136118ee1e382028c73002427485008c6f216c43189be8c1b1834563431386262d5225cc4b91bf518d625c8df884e309c457945eb8bd62c0a319c663135118c611e89f1048118be3ad88328c5b342c1af8d0c8c4730f43728c3e8c33355442b8d568c2f30f43758c3e8c2b26bc44e802711061e04104461384e6220a308cc79056e31da307cc4b187a283c61f45af9a161f7c686459f90ba26fa2aec2ed082114ae1e7834f88fe0c5218cc4390b3e083218ac4511436112217cc5310f450a7e103820504050a5e2ae89b284cb0d3c4d5424d890a13f2119c20f0a55052e0a589a6845f20244028208826303e44ef80fe81cf) (q (ReplayFast.packedGroup 6 0x27a605c80bb040523de4d18d9e8e2f1c5c47b865e8a4326bc01386ab0f0214824f2c57104191f2e24187ca93c711fc203440f88fe103a4f0c5ab0b5208224efc6a50a9f259449f40598ad61d4c1044049935626a402c8483069a01242a749dd935a05ac2b149db926e000c10549d98d36253449f49d380060e5410549d180ae03f24e7c155080d05fe4d6889302fd273609f8238939704fc344840107e9272646087e6938f26bc2d289c5913a1aaa4e1c13f07dd1f9e3bf87e686d70dac4de4167936208243738166857f0adc36c4107820e0afa245c53909150f263af83c8809f03e402780f4806b16ac01a49c1935616bc68a49bb8f5605240e5820c9373228c4d649b78206025c07d49b5813e0e024a7c9af0ef6227434640818472020411e4109820e04244de4137826e05360a68688926b02bc105492b89de13ac29f487b842e08323f0c073080d1dc64d6894d12691bae4d6892b0dd5178e2f1887a8e771f843b8438d8bc60e322c6c7e10b19181e4a7873a85ef22cc3034271929e22cc13882f71a010cce45983328b5b253c13885ad18b90cfe459833e8e8f22cc3a34281929e0a0213cc94f04f10cc64a788b304e20cc2396c271129e22cc3964611929e09c4308433d929e09c419e437384e2253c45983731a4d17864a782710bc1255e138894f0b5a315a18fc94f04e20c7a118c94f04e208c2113c94f04e2089a197c94f04e20cbc619473d80161cf2302c5e30c0912e62f184b88e73178c39c45eb8bc617aa3bac9570ee91dce4ab877286eb1f841ba43878fc235bc1c349a592ae364a4d1c9571b291d763ae89ac9343055c344499f8562116a0c7c2eb0701062e0c5818f0405266e4d6820913261d3c0f24999832e06641014997889e27fc229498d934e149c2998671131926563758a5b0d8d264e406880f0411264623f81550545263e4d38655131b293c26f4933912e24ca4c5cc3d04b630fa1cbc38f072e26f24c4c9b30d4a259432d470985321c22120c14b0bfa09024a5c6e7129608224c3c191055e0a324c2cdbb1b4e36a24bdc7230c9925c66d989371b6925be15880bd051525b6138894f0462131418f863d17b125ae2258a2908990d661ac835b137925a61d082e306a5024604881e492cf1e044b0c8930d55257667b89ab1a32346c4adc62d19fe3384674468b97d61a2c4d3477d9a2a345c3168ce10e551de63bc877d0411252e4d889470ea606ea005c94f1782252c00549579b1e0f446c8494f9706052c5c248b3916626b24a5c28104f1251623e8454927b0bb449dc47d080d24e64d6857310ce14ea029c053004a19fa49bc8ef11da08322fdc5fb1361059e3a881ba826b059c09a8208818b031435548b1916226b249ac9ad0eba24ce2ba81e49257290428248fb83220acc2ab446391f6118a48ec9a711f217f4284446388c626c20e2c7a5038a1e8a488c2e90dc9143628689a88337066c319490f87b2138a486c9a90cda1804335490b935219b430082c6914b10e44524909887208343ab87aa913f227c3d5436586ca082a161c9a70cda17dc1618a3b0ca9241e22b89bc910f0abc44349058cda083247fc54b1b7123c66d48db683ab2fac0ea8bec8727053c20d84e2853b30f43778c3e846b18f45ec85ee844f08d4113829c84e30e4c189827091c333a467f468797d61a1c5f648df8bee237639182f091b736cc4778db491b335541cd8d568817102c50a840e91af36746d446f38de6083246ac2f5066d1a0e5f5868317d9233e60a8c1c919312dc25648c585660a220d5cc3d0de630fa0becd550356355a0b5c17102d61b1a0bac17d02ea1b1a45fc6d703361b4245ec50502ee07920ffc74f0e0907f60fe81ff040522ee0f881f3040522e604a80b6916f22dc4d346b593561ad453083b2916f14dc47f87a68fc335c43f08d72916732843ae8ca290eb105c43a46e38b02083236ec6dd0dc522c63aa87ab03961412452c20d06321d5444fca3b0f5122662f682088ec30834201876110991b8e37189be911b35346ae488b9aba35a2444c2b3110f0644142488588fa114a265c2b10995220e4d58439041a1d8435c41478c9a051c32948819b3e21f66d58db890f718142f582230e6e0bd42c5833690ef17f43254875882a26f2439c6e1041921c630e8621041121b660e8c308f4f1e9452d87a690d711fc41948698ae620d22e8c5350f4a20ac0b18a3f0ba121962b48500834706ec0d1866090c7180436f86d890af1d6c0a4c7a302921eaa285c9ad080a100c2b9850a909326b43ad895903c9211e29c88f90f45211645185390aea1c8c2e5483383221122418c19109061122417c9ad041a100c2b986f689831c64376449b8982126a416c9ad0ae61fba415c16302921732414c1610c9517ee2fd88ef0cb11bb630f870e8a1f10e4376850e903314bc11948038c5618a4104474d8e9a1d7c38247fb8c4e189410447f78a6208ca3f9c3c1077e080a2b6c9ad0ada25643f7c9ad0eb61f32331c663039206ea3f3c7510e091f961e883bb079626c44a4853e8c770f1431d47e385d61b921eac3d507a6080a0cac03f032a19fa3f0c8a513591f5644989ac8dcf230446182088a1f143c37384388fa723043b187048fa3357c6a487cf9a6634e23e6c9ad11260792392c45f07760b52220c41709921042112c89b044a1c9422047cb88be) (ReplayFast.packedGroup 6 0xac451a828a906b225c41a471d8e3a0bda09dc67b0276172a561c5a30f0a27ea560c4630899204610488110e0904ce09f8132957f1dec139883113552ad655a8abd964203345914abb8d02340a55cc26904712ade1e1874284a30e841288358956b2d341134ab3935a224c2824059935a1bac02c82628df3012437c828c95630f5417689ce955f1d74499487b872a218443d49b589ae26d2556c5a310312aae17f8c4718b52aa62ad820c8943128424c8286808f011c07b4933926626b2552c9ad0aea2a9217fc8b305fd0bde45982f6864722cc191474591661d1215ec8b305790cc645983308e5b22cc396437391660dca553c9650d32196a552c9ad129a079243dc87b04152a8e16f86e4880f0bb42d8807f080d2a860fa82990519167e301859e953f202c4d6441382b2104a034c38b00d20e0254ec463038a2a6e29c89a6953329bc33d4881914614e42e5476793662534400865c8bcf33a468285e70e9234b43b38d3d0ed635345118d5d0eee0dd444085e28bcf34142f344679366201c2334a9783f60de404d8088952b26c40a2841b07e92a4e30c8d44919f312c3078623119d2a460308130857f0a242ce82be951f23640be800307b1209621c83190a6e1e9a410c177104a20844dd4a8d885610b41054a3f9352150c51f49db8e621a8410486030db51a3e5f5868f17d916de21689da8b6b16dc2da898e89ef12d427b4827904e209432c4a3b935e224c3bd81a081cf342c68680e706c9282e15b8a0a8ca7195451d8652951729141454a89935e224c07f46658a8619c433249e593ca26b2210c66f0ce61082543c0050419276e21589da941f023c072443d887a0d4a49dc93b08fa01fc20849e593ca1012122c08f0489278e4d68851141d226606f80e30c3a17cc30188988b3305644f140ff935e22ac2cc4095812a03fa132c9ab06a6275c13243119a160c446864a858bee1b7c336861a950726ac242806106912a0615b873108c1121e4d482af0322121a459cc690092319a13cc8b304f2280c5f0427984f22fe2501cbeb17da2f645018bd694ff348c69084af135922663738898944b0584106488583d60f3c4d0450187962212204c56b0a010936126848505da2894204459d8b3a0a224f6c9af045e27b253ec74f045e1c1253dc58d1ab2356c30c8d450f1d29e614c80c3050d29664d3866d0bf2194a520c9ad146f201c4d74a0f8eb21baa4e4c8071391279e61e8257187d0a3614389e7051927664d889c9928e193a3a1c9b3096e285239fc7430e7e30f461f8c35141e30a24d1c4eb07ae128a4cec285138917364d88949037505ce2e681730b95265614c81f50521193e4d9853f14ae193a3fac4ef12fe0a1a3bac13f09e51dce68587f51a191cee39d8774870f0e1c3ba4333870e1dca17fc2ff066522ce13c8bfa8eeb268c3ba43439346368219fc33f11660d0c6794729867e33ba340c33f19d919f64d6817d0d0219f42b34049934e1ca201bc049006d264600a8a40847f0f6c1ef823e8a432964290494b853222ec1454817929626c23f0c80713b1110e4008a3680eb01d422187e0831b06344c847d3902e1f4a0cac3090329244618689108853206c4e444239b6636d421184288e0726544d6468b83ee064c381828485a71d744ce82d28bff1a2c5f645838c0e17fa185c56b0b060c2a53bc4ef0c9129d604a80fa94e71d4c41a40f781fa279c07b4a6b92fe271a534c94d0c9129964b2864894c70f341e7820294c31a6c29f4a5f90061c3a52ec3cf07a20f341dd83cb040626c44d9820f128e146c32e49d992fe276252dc5350f5129564a389b294a71b9c32e4a4f8b4a1cc435284c0949b26bc13988930cf5292e1ff8a4988be112a488c3cd12210dd66b48374948b0a6c14989bc8beb180c34a85f494830f5448845f58bea17b251fc6710ccd28e602e80fc946f25342a7c6990a9d0e8e4d78897074528d606380cb040528ce3ad884693ab03ec4ea80fc94471cec3b9436986d2288c4de4a31912e06d207fc0fb13ae03fa026c04d00ce08f24d2cd590b1b26946b3858c920b224c30941d797d6075c5f6406d80da01bc11e46a38ce22412350c6a30d420822122c021003e00640d88244945f2d840888b5e930b26142f54a2d935e286c17988931359254e4a9865e94533534445c88b06e9288e6858a231a190da66868d0b06d2289e2d789aa943f342c50f8d0c86db0da41b689bc94471f7c1b689aa9437202c4d64a17935e271c015c781005528564d984a5144212a236bc6d714a21b522d3c5a716462d341134a11856203ea504c5a10ad21a5c5044125935e26b44058642823f21d408f812507b108fe1ec806b847201ac11f497b9852188c6188c4692bb269c29c897a9103268c44045e78bce2572334c669135d27164d785a7138919a63568a490cd124ce4a68932917324cc4d6424587fa22e20d8c245036128364d885f90375282e2c186a908d5204640888150411282640a85830a01281e61e8c3f0c2e1bd44df49fd83320034184803f13f9241e22e89068c1f31343078c29186128164d583030589259e4d78893100e259c013820894031c8c4f94961935e201c4b049fd8406030c33f49fb8a8a08ce310852d046527e61d782a093ef0a740d5820c885310a44de49f3913a14e42e649ef935e201c4f6c8970d5527ae063809b0d09)))) (q (q (ReplayFast.packedGroup 6 0x1b6214ec29d0bd1287e3948d0292f7287c18848838c021b7c4bd44f787ae13da434c85510d11ad64d584391106150c35a4a47948e1b6a558c49b128e285205cc0b915612cbe34983730d750cde0ad824285eb0bd419b4645946a1912596c56b03c928ae2668ad9076d25ee36d8a4710c519e64bd86848cef19dc33c89be894b28ac2524b2b844e17ba594cd03164b346456f44c3964a34e2258c4c309612b4e56989ae964f338437b4a178ad6285a53dc79d14f52c7e05782e10705167e2d489e11006167a569c8ab14752ac604d80fc90fb305460e860910f9290e6a78d5c8def182c5868ae30b5e33dc39542f7982a0cf438e8add05ed0d6652186f684a309441278358955304ac09089e494fb30f461f825d15a529d61d0849290b736cc2db8db483bb004c0078ab083b721640ed885b03ba2aa24fec77f01d629f2454c0dd1151226607586a711311dd61e081f10ee91d16008800f13f90cfe3a2833e857b0af419f47478e8a1d1a194c2bd0e8d088e111832885eb088c17a476994ea1da2570ca751a7d2b7e53a8d3c84f309e4570432398c20c8a56dcbf715bd2b5e3bd89c49347268c4d94aad963e26b24f6c9ed1359278e4f189ac9387270c4d34a9d95b626b2263c4c71365173e06685ce952f117c54e4991802226424e4c9c913650e7e05d839e909321244d646f983ee1be24abc78115591b9605c8a96831b06344d4404380de010a2f3cc5f18b60c8c2f341fb83f60b76046823881270b74372408b8126022a17bc95705ed10d621a8db28e1f1cc4349870e9117311c1d445ad9a9e222a17fc5ad05fd2af62d085a3041125b62628608871b17ac1c6896c8acf2af456b856695c7345c5714b2599d22c6a591c623188d18d61118634964301bc1c1411796c2045c5af438187560e024f6c75510c22aca454c0e313d9223e4d7888f11521ab258fc57310ce1c0a3c9c79311792c762a1855a8f531d543eb87a882372d7c08cc1190235287e10b80e68e5b17a439645cb868636aa0a1c1430b9527065718a1f13812c6e67f8b0c96330aa445d829090fb21f41248c46962f35546ab839187220e644de49f193e226ca091c123023d2c5662f8322951b0e5c1c1487b9b662a346da439b873621ea0c7c4cd04060ed40c74b1397ea2b7a341c68313ed0c061808b0e87030de41c04b11812e0e6c1c14b0f876a26441014b0d9a2a2b8a585c08f046d2c2615c82da8ac715fc2b14b07935e224c4f082f2960b17bc2624b0383f207ec10145e78d020bfc2f3427384e626ba4f6c9af0b4227b2580cd391a91267e05e899e8703026c1c0431991460c6221ac4351b692bfe2628c1e8fe3131430647739a1634343b987f1137d23566aa8d5711b221ea31ac8d50b170e3431a858a95fb33ac67f487b90ce21ea57dc57110ce098a57ccd4915ef34545718d388efb1df457149e3928e278a56ac25b000a27da43ecc1f10f924d600285e890fb30a44bd8c3115a91a1662d82fe8bc7131460f8c308117022c342438b871601a449a411b823626f22f0c5e105ed10de3bb88f710fa178a21ac435086e082a18cc43906312bd64d4873112152b6e3ad8947117927566d98adb1b69270e33685f90ca1199633289a88abf025c4ea419580b602ec0ca44f78abe080a1cfc03f00650a96152839f09ed191e05e82990c8d1cce4d884b713851cb639683310e662bce3168ce0898f131c258c4b1095106fe3958732837306fc0dc850495e31a5434b820895df21543814a61936625345304aed812e043c1c780b68bdb180c2f643f387e626c232ac9a70cda17dc32a453b8eb614ea575c9a70ce214cc26f45cf8b4a132a0a1c1430b9d0a7e14f84a2909315d4424498783d2261a4b6c4b90c6a25b2574c8d904160e566aa83951aad1df667b89ab19d633fc3be4ae7917a10e24e9cd551aae23644e9817c93c71d6c0f247d393c6279229ac7530fa5096e61e825b187d0c663d385350631069610a820c833706940cd4ae5838e05d410640519146266a012c02500a12b263968732957b35541c88d568a5f168c29785ca9087210c36348b98ea622e253fc9af0ffa22ac33d496d8446162c46a455f876a157a39bc7370b1522ce24d894707dd179e53f8ac90bcd1fb63f68abd12d9178e56485e28e6729fc39942718fda2af445982708b5b2af43f685ac8ed329fc3b4458f94fe163a396cabd0fda1cb2308cabd0fda184219ecabd0fda0cf22f0cabd0fda17824abcabd0fda255a18fcabd0fda0c7a118cabd0461089e55e8226898b1fb4262432f8fda2af4197473d8fda1cf2005c7ed0016304461342239592088a2c5cac90b152b8e53f8d2a95c31fb46064adf8fda302a53aca7f1a5921ce24d84b70a7d2126451884880a3014433f43738dbe21ca155c2ab021a29d2198c7ed14fe2af4198873315960dca56ec24918512b6e5468215126d2b664d9829703f20ed256bc00713792b566248c150c19166626b859895a7094c4de469d8c8215521d4c69d05fd06f64d9894914c1010e0578087041500be017804303790c9e1d4832695a314dc1064acf8eb62aca566c9b3100e29a2565ccf5143e33da564cdfd09b237fa307cc370c1d096e12d8257041527c60fa87428d8f26b43fe88970d8d1fb660081f718050fde68587ed1a190fce1fb89f107e52b1e47b8daa8f0b1e0c3c28208958b) (q (ReplayFast.packedGroup 6 0x12964d984a5094d2e86451853911f22d1a5cfc9b3078613ac4f84b9d8eaa1eb25cdc9a70ff619325ccc3cf08912e5e17687b096af2ad458247ed8fda269a509c2ed10c9154e4d88a951426154a58cc03b056203d24a9c27905022f02237c46308dd00e601c89a68ae315c44d342ff92a60bfa4f2c9ad114627921acc35913590cbe1498b18863f0c7c19744c5898a26ba515cb57135d1ba651589b283db07b437446558caa269a5cac9af12fe25821abc3571355139627289aa8aa7154c4d844b1896226ca099c3c702652bbe57789ac862f0c5c4d64aa9825a2aa2567cacf1359291e52386d8914323f4450495192a226b24fec0e113f908d611a89a69727007400c81d09723008c00f81d090cb135c1c1481d903a21925c7c3df09c500c61a9803106912e3622f899685f71d7417d89ac971717e414a49f594e2196a393c9990891197e393865e82470c941a9411f882227d4206411d823e048c08e83d888d71a9c15b82b3056211ac30189a89713269c2f8895c903300ec40c4b87856207f414242cb85d60b2a3f4c9ab090a01843f48a8296c72d8c4d34989934e1c6430f898c8cc726c42fe89490cc525d64d9897f102625d45388988970b1b9c4d94b71928e296a506c9af12fe2dc2281ca0d0a0619825c1c46308952e060c9844a960b2f5c4d489a7178218f45824b7f8c82152232ac7230ca90a76308829d0e3919fe33f820a96fb0bb449d44899362082c1688488937726b444989b1128e23e45678a9d13752dee37389b096b7082c1ec8b5a96f3077451d89aa8b1b356c2c64b7793d2080c02d81308573056415c824296eb09cc3464b73874e26f22e6c5fd0b992dc64d788070c8524ce4d68807126528664a486e7127d03f608180fc904b01fc1c547e994320d2a15dc77b1049094612887e905752cce60e8c37119d2c8e2758a7695bb0bb4034432f956a181c5f08b13183e0cbc59182fe8b330bac1e685989533201c4d74a5b936625fc403853e943b269c30f82c2869b0d344d74399873235524b7c7dd14b5254e19e8b328abf040c2af494f935e25fc583487588fe13ea374c6e90a1d1c261dd847f08a1159e670856686a326ac1a58a1d06a112ae50d8807099a12aa2b6c2730ef614044d541d5935a20242b641d197d62fb44d3863d135207540e842ad83e61c22089c9af1532253a07cc3d910ea0154156811301f1225614c81e912dd131617986ad0f0627821d4c89512a50bfe55a860717c22c4c2f784c510fa305419e82ff15ba0ea250bc9990c8d1fae29b898e84a31b743f582ba83bb09441398b73142e25844d983cb04a20c3c5b98273142e25844d9848309d60772569c8f91691285e4d785a49067026c320467f87b20b8c2084625914614e42e44553828a106c1f844e587560b12217c9b3128e10ba218c56b11010d8653e836104a510be373853e86df26bc3138625045e13921b2c36f06c9067e0cf820c821310bc2188108869b1ff45694257828a095c11b40a7869a029c1a444e5935e285c2454367817619fa128cb7306ce26cc03089af112e169440382f30aa60b12120c25104810d9e275836686af0d5c5b8404f946a013a1b3c3cb06cd0dae2c7876a86cf120c41942a5935e1ff4321425d89ca0a92128c35706ba0942129cc3d187e097412d825306ce0daa027c04f006d228638d88a096e726bc4bf89b307962dca128c25504a12cbe2b98b2e96e726bc4bf898309062dcc18781dc96e7260c241883296e30b841a941dd9366077451549518ffa25444298ace95d72bac2014b6f935e09cc44981a0904719c4328481f903e208c44f4187830e19424ddc75b128e2d244dd85310dce28322b8c8810a7227cc2b8819f09be28960e28a248073214c01c4a33914628ca5b6c46308a513e647c85fd09f12dae4d9869b12fe119a59cc8a30a7214a2532c9b3128e2ce22f9c9b111f217cc46184f892eb26cc3528a64847705e411d82691101103e0ac840e83a3074410548a1914225d201cc84f080614dc01c4553875e154a0d3c1a7136129a64d9869b14d1195e2c68af91ab1069e2fc8659034e195a4bac9751286197a17cc78105f1179e3a385e68107020c11b48698ffa21a2478cda70a9623c25b4c57509152d9e01589ba96cb118c22943598a16100c1ac425988c6113a12ac25904aa082a258c3cb09612d8e11a8bc0880f13342034b5d9b8217aa5adc14f081d00e601c84de908f0d241aa877b0fbe1eaa369c02b108d06a60ce81a90da52d66266893c96af224c015867a854b119415242358b062c4c11a8ada88e313ac05e847083bb13340ee409582060252238c1910566265216cc2d908e1260e4c189ae96ab311c1914b538dc21622594c68116510f9e1f38d9a8ee72ad43b94b3b9a9233ac59d4b519a321da25a7cd330f1d2d2e38e862305ed184617b86110c461c723b9c5831625001e3b9800706d128de2758a3713652d263ad87a2968f1d6c3d64b45919a1e8a5a0c3c31495159e4d58cf50b5e06fa1cccd570732159a10ac0e7042a0c424f2cb4113c92d0e4d58cf70c5a2c6a5a0c7550dd52cfe2d186e6967b22ec53c4b3b99fe2bda59cc6e70c9d2cd64fb800304b50c5e4518aa48447088c18b40fd812e03f2268c4d1076a12b2441c7310d26220a08dc11b16c12cce31183a895df15cc5774b31917a26ec282419b8336) (ReplayFast.packedGroup 6 0xcf45a546538ca6269a294c463153614a2584c893135d23b60308b0886f7201c1bd4095817a0ac404a453b92b214ea1f7c4df0296118c1f744fd899a13f214fc29f13651bfe05e88fa8283050437f41738a7205ca215cdb31b6a23b421581a5134d27065a189c116192b8e0d18b30954726ac1b18352930f03342d28284930325fc4c08986953f08242f885ec8e4f13ac3934a8989d60f2c2564a1789d6285a395cb0d15c62b2c3954a8597261a3c56a4a698332152252fc9ad10021dc20aac9a9056605542ab496f914625ba528c279156a181a520c15b147f0f2c5ac4a2594c624f2332c66514a228fa507c0490e260a2a4f9c2f509de088a234c60308d121de231845f1362269c391887690bb355442e8d5689ab168459f43b1856211f41d884d50c7127164d9880114d123ae67b89ab0e861d94579868090fb0b4410540899176022217dc2cf05f626c243cc103141d0d26109864085cf26ac1738348904f26ac1d5806105ce120c1a4c30d06911d2e4d48bd70c7a1cba3a4cb331629179651b8642829b26640a6457b838e05d435144858ffa26b21e9c47308f626f2141c89d0bc909fe5ab860c808f011c1aa427b944a09ec37e870b017a15ec13f8283019a26bc43c847d01a2118c4d68897062a15c200bc017002226cc1e983b686af0c0c1ab41559352055451a427b84fe09ec14180cd144a1d244d984cd135a26bc2518a1b09091d263a48273148227123a4c47d144a09fc141844887170e2c20842e385c6106408f47438e921d2c5658d028bdf22742d2897f004e179452f40a985be2a8c05483848ab32ad42f7450f876a0e2a0f6c7db0fb207b42ac850e8203040c04b81008e5f2f8458946ed845e28ea346c7310dd9179e13482fc8b63187c4d345a7935a1ff42824587860605322c2c89714fd142661a8c4a88031cbc1dcc8e711d626fa13ac11715a908b63008a84823326ac67a85af163500b64d983cb09d600b40cb819904ea0eda067c32d19c100b64d983cb09d600b42258585019e07d44d940cf935a26bc449847d13561dec066847b08e626cc1e584eb0b0e28541bb8a9f093602fc33d8a35017a0ebc067828d19c21d0c2588293148a012419c832d1362269c56789f3072204641dc4229935e03343fe8a88805b26cc2c2847d13560f2c0168205045208144d780cd087609cc4d684eb11260c6c05e89a70a720a34399804911f22e8428481730d1908a64d984eb04e626b43a185b0805b00b44d983cb09d61ba2067c9af0b4e03346b2847d135634cc4d68a7f1a8a26cc27583cb040a285414680cf175a002c23f8b6318461cfc23d84731b82369c6f58c530e8608b411482931b3230543448b05162e2ccc200887d1b66179a346c5f9087116c634689b08b0b26cc0fa89b309d60f2c18a8449135e26b444980cd08a2118c01682730b0e28541db8a9f042616c405e828d0092269c440853913f615ac2c245b1893626b444989b3135616c41ed89b10eb6215c3f78acf117a2cc449b88270bf2269a536c9af146325fc4f74a258196031c53141a58d1e06922bdc57b0196031c531495d874a26f2405c9af100e28c235cc587136515ee141827b0d7226ac2bd89b3099a202a2bdc6b9135615ea35cc28304fe033435c847d135e112444e897f16e91ae64d689af04f60a0c4d986b9153e161a35cc28304fe1ae44d949459366161c25786b8901726bc25189ad101628ea49ac56b0055214e3fe89ac8ff72ac43e946b996de152207fc9af113a03fa166c2cd134d05060a086b8890b24142a4434b80ae0d2a151c9a902ab01844d48155090a0a8a355c9a70a72192a346ca33134d13ce1e68a34891b1a3453686aa891726cc4bf88130fc9058e1dd816286df228c2464267934e1fec0cfc8f90bfa25720b1c0bd135e031c1338273050609fc13d80cd02c626ac3a18a0d1359058e44e872501a21a742318a97134e0dbc38c853913e626a40b987a502c6187c0cf436f89e61c2423f8155171d053622f8944827304e40a641c5945e1a1c49a81d0805326bc44e89a70a721c4c4f9848b02e615a41b7877f005207142e8870b033d0dbe44e89a70a721c4c5cd87fb0bee17c426f802b1449099e4d6828304fe09ec0668267017a2ee44d78b83134e1c645b488810a7209a425b823902960dbc385864c8a23214c363436f934e1c641b78511059b14e43264093859a024a5dcc27f050626cc506855513552ede09f89a0976b23e432c4bb3832611222f6c8710bd90c1622f83048b230f442c84bb188e6105408f406b827e005c58184b700d5217e45e850510be08325d7c47d079616c2213c4cd084d0e86010802313560c0c1d082e308fa09922c3c4cd0b0d05be36c816f0da11586139844f08fa15844d745318a622b4a42ac9a70a722472313c0dd0056189a426c58110aa21325d6c279156a181a5d5c6410891069634381a503a12d6e15b87310511277e231848108a112ce25989de885f226410441bd8b5616a4373859f103606f21c9c9b3101a10ba032c3bb08fe0e4c0328b5b07fa2ea602a8130974f23e42e64ba5875a18e25d1c9b3100e10ba33ac675058d2d260d882b8950726ac1d582ed150525a64498b48921f0eec487477992d2082a0ffc77903fd127e0fb849e8b9b17344d847f7853222ec147449f893e196a313c6270fed129e44a89ff133d))) (q (q (ReplayFast.packedGroup 6 0x280e30c8d451a9110f64d58303065a10f24e3c47f121d12ee4d5847d097524165b78c151665183e674860e91cb24144d748c5976a26c21c4c38314420e222e4c2b3152105b62e4816d0dad22062ec856f0b911ec63d889a6901f187c57a47b18e2628723a1cceb0c1514661da8426895f0adc1c744a3895e201c251408787a211fc18a4083810e020a209c0bd1189022e06381f301150e3e14789ff05150dbe23f841285c7239410642ab9146278a150c4cd15b9039e0738a2684972d4408f8684848b14ec3a58bc2847718f459587f083fb2f5c3a141a5834a1fc20accb250e2e047e5658cfe821b26b44078b2c813b01243898286812b00ac1b78208808f0bb423e83bb023e02541ec809d0756015c04f804680a70664029409d87760bb404a847d023e0f645cb830d0c8202741d582b1146a0a8204cc3bb08fa0c0c5c64095935e026426b8159135211f417683bb08822e5c5d883ab012a0c3418782b104f628d40fe82ab14221ec408789bd09ce269c2348a8a812b0ec423e82ed0776110404a810d071e241c4cb410d88fa0eec4cb809907560bb404a801908fa0eec220811f05c6241c0878245134e0f7c1ed8a11019a26b40d881e9108a08fc024823a812b0eac04c801905da0eec08f847d0556043412580cd11020eac15580cd05da0eec08f847d132e26b44d38519012a211228cc3df07b607a428c4881816e09a44d68997134e023c4228881009207a411f499f875e1ab21d2c3a506a51ec64d983cb09d61ec416049819636286c35c4955820a2ea24a9c9b107760fca29dc53b16262b6c501855891db1c740e887f091c725b4555860d119f09243bc48959782089a08fc47d023d22464d586411505217e56c8ab087031334176838089770bb41d584ba90ab2c5447546378c6e1a8a25dc9ab0c8212ec10147ed8e4621523f0c5590fe11eae117864285af018416b478d8eb6224c3d544098b4210223bccc290fe11dce39886d08ed314e444e87a480a301444d6474996060932113c22716262b6c5018b2a8e872d645f08adb0e962f0c5954729934e2f0431e877280831cf402045ef8bde26ba38bcd1b15bd1bb668d8ae08d0b346c3b446819a322b82332c7290e8519363948d048c4f1a043a1460f8d023412191cc490645183662486848c13254c610460792a6308a005c953001509e613c8c208bcb09e461145cd84f2002a2c2c7ed0c11160e3f6860c8af31fb460f453b956a160a294cab50c0d089e1138582898b118c2408452893f1de44d541bd837a26ca1eac01507a912365788a9e88f31bb44d7431f90be26b20ffc0eb03fd0bfe18f82fe88d325fc527445b88be14a21e3c53b13590ef630e84688727260c2f242bd8cca26a209cc3c7032e04e2157c585135d0a0e14189ae85132dc44d941eb83d62eda13dc2b51749099e4aa8716849b2adc4d94235974e26c2112c0e90725059e06f8626829b032c1848199004904ce24689ae80d70f4424f4035801e01aa013c035026626a40c88027079a0f3c061814d055e116a0a6cc5312a630a459f82bd162a233c55a8b628267009c1e589af004e0f445b589ac804f26bc01a89a9049a04cc4d8814d134e1c4c2fe88f9004e09cc3c8878d0ef619342e689ab0326164403083ab019e15e2013c14d026626c44d7897f0b4a2274141802704cd053601a89a903220532099c035135211fc22f89af006a254c4d48191132e0c541398309060e13bc55a8b6316ae059c4a98ab516c6308c4d4819116de0abc0fe81330532030c14788ed138d059e19f8b1518a6169451889ac829b314c4a98b4d1686089c15e8b63162a308c4cf8b6e80831cfc13d4035806a269c2778041006a27fc55a860704f2314c5a182bd162a129c61488cf046a2f02020ca4f135d00d64d7803500820f440c8847f062901064d38bc105021d2c020897f149d00d64d3814d0c1e00d40208167017a06441598289009221520b3c74b156a181a020ca5118a62d5c61182bd162a22545b74035934e26bc112814d11f225242fe861f0d361c4c4bf873111321c3c2d585a9006a06f44f0816714320f0c26687e70ea2258c4af82ef11c60ef420e815b175e010420889ab058e11e42a687c111221312307c9af029a252430788071359183e27584ef0c9d09ee3a482bc829b09ec4d7814d09d62dac4d6414d84f626bc0a6827b135e25fc4d68a990c8505364d889ad135625fc34d8a9914c21f8443983c303ea136425683770dca0c0c0a6427b956a09ec4cf8c2918a6181c13c8b43057a2c544678235178109ee4d38c53094e06446148bc114a20a0459f874b057a233c58a424d934e093413c8ab50c0d093613d8747160a09ec1948c53049a1d1c307819108e226bc14c89b31302191c2f289ac960b30a458288ce96b3089c3034b05956a08d45e048ed953226b2307c60f135e26a44bf8a4e8c1f26cc5a688ed044e308c5828c1f0c1d09ee5ab827a91db11c43a58bc1050109ee55a8235178109365ac89ab04f62f041408279169a089c11a8b5718461d1c30788cf183e30a44768b0482b305641264b6f9852188c2844b5997820a0413c8c530652129c59f4b578016308c39f48cf984630d44674b4b87fa03925a1c0bd167e0ac422d4b3f9852002c3a0873f0c46305461042e387760b8a58dc807135d2a6e240847f01a90f561ea87e2867b) (ReplayFast.packedGroup 6 0x30744d4863d18a62f5c5e0855911c614a413c8b33162a0104582858f1aca18e469c8ce119d204c467a8a1f166e15644d8854b1b36314c60a8da71772369c6b28b370ab226c42a58d9b18a626ac60a861909c21db452184ef06660dd45438777158e12dc0fa8db9084e18d41bb83790f3a26645cd4bb99a8a184408f8d4906660dd43bb8ac71b7217ac25c89f30e6e162c25b81f509d623c42138d9d06ee0de42c6899917361e3a5cecb4d166e16344d2878f0ace19f633e833c9737159c2658c290fe20a7231acd9b1362359427089a509de18d2533c439173a08324f2c40313c926166ce889b1752181417a89850e6d202e066880b135e299c4f74219856207a410c44d585e613544e44129853a04a45cd4bb78c3a02525dac30b134e22645d8c42f0f0a14d259cc75b11f22ce25d6c54d058d2c0658089a48ea31dec44e88f90a721d442174ab799ea270459b855913561fc438e8ab5035622743bd88f90a7210e45a687ad0eae0a7210cc28d0aae28d444281570432090a355c9a9134e18f45e08bd7166e2adc2f485f90cda23e43554b0193822c0256fc34315bd2ade67a8ab713552ea66d38788885f2b0c2174b458bd2160a469c8d316892e9e44c8ba68de31bc436b4b29934a1e1a333cd9b1362367444d88ff0bd61cdc59489f2830f26a433681870ccd2e9e2788208974b1db44d28a2310912e6e60a871d04ea0cf215fc1ed057d091629482448f0f0dd41c383430b9618146dc878713e5206e561848c8e2326cc40d8710954f26cc4098aa6972f26cc409896514ed2e3e4d98965171d1d9e4d989650ecd2e3e4008648971b34cc56d4b838e6e27ca5bac9c10c710a8e15982a296e3180415f4ae199c235144d5863919d21a04125811f0ede2b82597cb2716012b463b689a5144636743c48da91b762cba4fec0bd092106e621c889313fa1d3c0dc8ad10f592dae5e0853a96c723544464433856610cc0c884eb1112081c5bf46818b5e1a025abc5af16a10a7e107829e96871db45218ae186662b8256fc60515bd2cfe3b68a43150d293e4c18dc1149d2cbe3d58a4e965b352454f8af6886f1dac4468a23086d293e59682f491ef1e2452748499b3a0d0c42488ff0c0a23da596c5eb0bd92ca625c8b138a96217a587cd9d10912c1667a89ab0b5e1d9257fcce102312bd63b78d4914461d04570c77706ea18145638adf844636e43c34a8794460dd43bb8ac7149f18146dc88f785ea1e1e2f5873686870d0c3c3489b868636b242fc8f70f0d212647b8dac903b353c6af476f9a9a1dba3a0cd4d1abd17362e687408017002c3a0473d8e7a1d0239fc5cd0e7d203e005873e8c0b37a430247399bd21ce239bcde90e6d1eae6f586048bdb37ac39b412d92fe26ca090c1210259161e3d589ae8b0b251c42f436f88f60dba0e2c22703890f562d0881c85570aac4d640eb86ee0f52071c0e301d617b22bcc3bb0b0d07fe07481fe8813203c4d44053861e014a1e0c809081108962bc858483d70f040f540e181c208920b3c5ab02cd20ce52781308af314ec2bc46358bd6367425c88f10c6920a62c7876c8c73338444d42d7964e34e2096c12d165d046667481191a7106f64d38537105100a601483cb13661a6c4d7897f07a2119c4d64029909226bc419802912fe269c31c81bd032202f415982d7150e26b2424c4710c7120ce31c8471136518e64d785a5134e21144d64477935a201c42441bd8e2626cc34d81bd0d19115e22b847708a117be4d5816311210b5e4d58a83054620cc16b436f89a618e2080c3ab00c20402014c0291359058e04d82d682231cc42f74029935e044434d89b102c625fc403836f159a136423f8029056601942af83af16f100a62d2802914da09cc4cb4add88be118c15d436f822213ac55f85a514d904465cf89b08053117c231802881f7025c08880fa85cb0eec26b82e508320dba56dcce1135633d42d78b2895b31d7450e438b84160b941c542bb91260aea548c8f5007906960d2871c913733a408c485d84222c3a133c97704cd1f463dc889e8d1f286c42446878d0e1a3c44d46779782156208fcd450fa2047c6a646119a8a1dbc6a68d3312d9047e340811f0dd91496292885d0ced177e5b085df16bd0fde614877d161a0fdc308812b15211d463a887ac8cfb2d845af81170bbe235233bc6770cf92b266aa8d5715322a7c1cd48e7936212dc54a8488826333d44d58a1f11cd00be02a802f026127066758cff13812a564d884b715292ade2d78ac8956b30fc3778c3c8047008c01080e6953f04840938310825f04b409783109533006400d80e691cf16bc59242e38442239c1714a87936626bc4bf869b100e0a2438888c3129d226e54381d08c173384593860b0dd9099e44d8266952328bc4bd443786ea37ac21b4a8b90e6109a539ccff146115fe2bf820894c322744d745898e5634e226fc8f509bd0dce1b9858894a3188c5aa45898b120832518cb0d0dd90fde586877d07ee28c2527ca1f0e2d25b66748158838b2bfc0e28578822b2bfc4b640f987b2045407c4a318bd218420acc64d02b1289e1d786689443118c3b4434f87960d3a3f4c9ab05da0eac3f447498e9226ca406c80d128e29ca50ec9b107b2254a4adcb1b127d0c7e18f854c8e2f2c944ad8716943309245554a1193822c9a3f5c9a711f2296435187eb0419)) (q (ReplayFast.packedGroup 6 0x25ec33e81be8953046c39289b088f714e4451877b11562b0c3d280950f66070c4268adc886f086c38e443194860cca1d6c3370ae1086660a8b37037e0864097821713ce1cb21c9c60d04350cde29c8621176d0cc62d0843085ff04bc2f442a58a9a137c4df422b9282144210ccc15037e008c54c80e704b6086210fcb250e2e008c54c825b1555086e5eb859313510866517833082a30544289415782ae26b20f7cc1511b20e540ab88ec8253305459b85590fe204a20dccb6116be28bc2ec897a82af2ad44f389d2823706e44d984eb043226b44d787fd112e37040dc89b3023607d44d58157135212c41e58cf50a52305413c82451666314c58a8c1d17ae2f042ac89a70c7a238c50f8041160a2d5c59c8619173e1ae42668017156228546cc8d6506f234cc55484b5133204c40f7828d062a1db46148293043608ac51187f107a630f4576871d10b6270469c8a4306ea217c3d582f50bda17ac6dc8da7158d08664d489ab135a06e44d9811b03ea055c67a8529182a09e41228b3318a62c5460e8bd7178215644d3863d11c6287c0208b0516ae2ce46b28b9f1b3235146e084cd002e1ae41e58379142a34cc4cc84b5026207bc146831518520a4c10d847308f61fc461e8b170e3a22344e083751a7235244d28d9d1136369c56841ef813e08620abc1b9136607d412689b0823726ac4d6861b02362ce44d3411b935a26ac08d82a51352269c08d89ab081226b430d8989037226cc1e589b3099a26bc0fa84a3112e1fea092cc15048a3074618852904f22ccc191827e823726ac4d689a9023618a4315870b0b0d046e4d689ab0726186c0dc89b3135a26ac60a8b37048a3074294827916661cfc5eb89a9079613346b28297024a0ddc1bc8d331b4e055c6148c3103ea093425884a91b3212d44cc831508e611ec08d89a71782262431e84090ab205f42ef833f160a163c5a68dc11a8a33d417f8a1f02621aac21b85e1035625c20abc1b913660f2c266829706f20ddc0f7809f09520cdc0ab8999110a087c1588242866f06e44d984cd079607bc25484b5013e131c333829706f20ddc1ff872713320ac432283ad04360cdc54d46ab9a8a1dbc5118dc119d6270408f8d3906ea35245638ba915a21eac0be8a4f11b636e2333c73113510eb64cc809f07fe28d4322844b16320a4c22c83ad16e518d6117856289831ffc26042a593060a9230dc9b1173e06e64d689ab141a06e22efcb55119e0c8a2c9c9a7178218f43f044c18ec607fa200c5a512fe13021cdcb751a710e366a2811f0ede2a1a14ec19312d506e64d6838d135e201c0dc856b055506e631a829d125a248c49881f5135a26a44d5838d135e269c5da89471586201c44b889900b225e44b984ef0f0a082400087530e0a1d3445e81e505de1a8c1cd8897100e251c44c8ac304121d4c45e87850e9a1a8c47c875103721f640f686010bf2186c20086d8853b26b41c689af100e0a742b582aa853b26b41c68947135626a44d789a71586201c44b889900b22ed431a84ef0dce1e1410480010ea61c143a688bd03ca0bbc351829d185207a41cd429d935a26bc44b8807071a251c4d489a7113226ac56182090ea622f46d386e70f0a1d345eb8c1519ea314c6998b39176a35145e08b370a5209e41228b33162a30742ac863d11c604c447f8b4d00822c142c7876f0c6a37044b98d6509de1fc455b829d1a7233ac6a486670d56201c4a389a9134e22644d58ac304121d442c987dd0e42177a355c65d11f214e43a881b913861f740c986f90bbd199e55a898b13ce216c4e98b28873726bc44b82b1013e135c10c8193032e16d45628a350cf601241d789f9131a0e6c43245df912e34cc3a98da7117a25c42ef4635935a0e344d589a9135e201c44b82f30b42168c37389a7113210bc3c287530cd21c143d78ba08c23065c5cc41eb832e07aa2efcd390a5209e41228b33162a30746188aab026233d450f8041160a163c6a2811f0ede35243c3858d134a1e3c6aa8d5710c21aaa268c19909a1162e2c586191749162e6a286110f1e288c2c6884889730ddc1bc899884eb177c13a433386ea366c3b689a50666199a1c6cd330a52305413c82451666314c58a8c1d1352269c31e8bd7178215644718131135e26b44038041160a163c1c68d651362117c6e08b4d0a960eec6cd8d3319ea305459b8da70b1637044d8854b1b3634cc30c876d14461ddc31a8d3914860dd45638db90bd612e44f9887d09d61cda43ec9b108be37042a583bb1b3623c459f458b9a8a1dbc511877711fe0dd42c58ac711b236e42f584b913e61cdc25b81f509d6239c213814d06ee0de4101899910f923fe5a68b37111a1d046a48d390cfa2702478c4b703ea109c1bb837913322d0443ec9cb062918d65a689b1077633d460a8b3713820cf42ef8635042e154c24d89e48b1726c422f854b0776366c60a8da7158e36e42f584b913e61cdc2c58a9511e218d46ce833d160118d64d8845f145e045c43e8a1c871b370467a8529182a09e41228b3318a62c5460e89a9134e18f45eb8bc10ab2238c50f89ab135e26c42a589ad112e201c6cd8041160a34cc2c78ce10c721dec6748d390c6a033456b8a7f1aca13bc6a28611023e35241998375173a217c6ce889b11fe23c41c64635969a37044d589ad135e1dec44b89a70a721ea46998c15048a) (ReplayFast.packedGroup 6 0x5564d4818b02a908964d38117135a2ce44d58a3304e608941e5847d0c2229a4374418790e2282c0c34225822e269c11289af135a17cc09f4225844a045c4d783c309d6269c55f8a331359089608b89a7135222644d7813f935a0bf449a8a32824b27944d6411780922e7c4d8410f946a23ea064c13f03e21a22024c2f7009228344d64049935a0bdc0248113032211fc4d8845f077626bc403877b0eea0acc228844f09de202c27484e707fe0c6c4f78a2703e603244a9838f01f2043c191411382262e7c4d84113935a044c17b8a0c822726c45cf82f7009226bc3bd89ad100e044c2778669114608a46d384eb1aca14a460a812519c2314c19489b10eea152c6cd8279134e2f0408b85390a7633a45998b150c4e193408f8dc115c1047e0c8847f02c6047a08bcbc118a62d3402489b1166e0b5c1128c29022e135c04f81e905ca2d2208fc6410f7213ec3d3411380920bdc4d688a3045235144d788070ef635940c889b1077614a460a812519c2314c19482b30eea16bc47d80cd018e28d456b81131b8221ac384869d08ae0bac4b98979075e269c5e080a508ba33d44da836f0a72147c13a8765157630a41cc8b5105ae33a431c8681023e34cc69c8d49066612dc0fa84cd151108a64d7877b09c208a427788fa8647105420b8a4485ef01244d589b10eea058c44842319362117c50e4225982a2f0429d8c1d134e089411882f685ff055c55542f79556262c60a88e3155606ac34342db9a922a6457b4275982a2d341138c1d185230c459b852904f22ccc5aa832304ea160a16bcc15169a089c60e8c31166e0b5c555860d000a096c08b858285af089c60e8b3718622aac3068ab51689058e15980c702c5092e1778810824b09e439f40df96c60dd2024c9a70092046c02389b08093369c61481250a52305413c824516661cfc19f8049135e13ac4d989a908d2314c0e186650c7a26c408d84ef0a96366c5eb8dc101323384674864d049626b45e08ce1169a359409486f70c160b5c4d7889d13663594283861919ee037c5a142d79a8a1f3c57a40df9a762d3416d40dd935e037c06e85a30c2908664cc86410ba5070e60a8245183a30a46188392837318f4471846918a5061e30f81930aad03d61f78652809326c45cf89ad01ea26c425b89a9134e046c0dc89af08d20c2c0fa81c30a72225c1dd847d084e0ddc1bc89990e4e2eac068828d04e6084c2318049030d070e08d80f503ea26c425b8579032e066428c41b9896e0eec1c089af112e11a40fa842706ee26642bc828d009214e41988b7f0aaa0344109827308c6061e04a85a3075903d65eb811b1a6626a44d3863d1aca26b44d7846918a62d342548ce10a52305413c824500822ccc58a86270b1e061c30c8dc1178230742ac88e312da06e410c81c302360c344d881eb0c8228d407a41c38952338460a8b37048a30744d389a9135e11a4629863d17ae26b40c3830b178215644718ce9037233dc67f82d7066e14a413c8b33162a34cc4b68dc10082189c2c78539169a3594272803b12ae02540e182f71a722c9c58682ff06790bde4d686191362152c6cd8da7167d08666748cf719fe2cdc61483f70252086469c879d08610b6e0948218837326a44d689a7135e12a40c3830b05ae26c408d83bb12ca2f046e08539112e201c2a5847d1b3608a4561847b091e08244cb82130372190216bc9a7135e34cc2548ce11362046c4d683bb030e2f046e086191aca152c23e8d9b08c62d94068830d032e266451a81b901eb305459b8245183a26a42348c530c7a2f5c2ac88e319d233dc67f8b4d02360eac04d82d71a722c341fb8d0b056203d216bc529182a09e41228b33135211a46298b15183a18f45eb855911c625b402086270b1e26c42a58d9b1b4e2cfa07ac34101e906e65a689af1aca046c1a2834705ae14a460a8279048a2ccc4d4846918a62c546998ce1183a18f45eb855911c625b467489ad0c320104313858f056230a46d3812903710b5e04d80f483730b5c59f41879a6614a460a8279048a269c4d489af08d2314c0208b33162a12a467086270b1e14e45a689ad112e046c4d88d650776152c31e8c1d17ae35146e08bc10ab2238c0dc8cf70ef6061c0c980d108c61e9419b87b909e9061e5eb8c15023626a44d3863d1362152c6b289af08d2314c2948279048a2ccc58a8b4d095234cc0208ce10c4e163c6a28dc1178230742ac88e3037233dc0c384a919c2305459b8245183a269c4d489af08d2314c31e8bd71362046c1dd8bc10ab2238c6748dc11a8a34cc294827900822ccc58a86270b1e2d346b2854b08fa118c5b280d1061a065c51a82db023626c44d384a90776118c06889a908fa2d9418689990136065c51a8c15048a30744d7846918a618f45eb8bc10ab2238c294827916662c546708ce90c9a34cc4b68dc107560104313858f169a35942a58d9b068e03d41588c2902522c9c6d3838c85b733dc67f84c71a9234e458683f705b6342a0dccce119d234cc59b8cff098e352469c8b27161a06e419e4187966e14a460a8279048a2ccc58a8d3319c230744d4863d17ae2f042ac88e312da33a402086270b1e14e44d6889702361dec3d487a50fba1ef43dd81870bd205f417b888d165e0cca16dc2b106820b6a263cd3312da26b46cd89b1166e1d0419983751aaa355c46c858b10ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3e60aa84eb02aa015413684ef135a013c4d38845019a1c8c2ba862503ee0eac07d89af0662168c2338acd17460f4426c84e709d226c423e82ed02c210444d480f90b91058e23e84fa82ab05540fa805482ab26b402789a702aa2da44d74155935a013c4d989a7108a03344d7811f11f626a209fc6c71086210436b41138fce1232027c04f1356045c4d68b39134d013e4d7804f00aa07d409f89a6809f26a42418061075626b408b8055134e2ce451982e704e607c41598191009d032e4d9817b0cb5031e4d9881312ca13bc4fa8b9680ab015406589b3135e25fc2d280c702aa044c38a870f0b61055602a89af0196169444e89b3135a0bf45ca81550ad6230c01541559366201c2908288818f26a402a8029022e032c4d98055135e25fc0b6405580aa055402a80cb134e26bc09f80c682ab269c08b89ab167226b209fc9b3022e226409f40c7818e015408b89a7135e26a403083ab090627fc47c82ed0546058c320889102ca0d52063c9a7018e015408b89af019626cc44c813e818f015408b89a7018e26ac59c89ac818f26a424188fb018e0acc0c88155061a184414284f3089105ee538864882e726b44a3862e82db26b417e856b01ff26cc40380dd14c903d6176803081a30dd41c385cb11ee13bc56f409f8be2149a02ac0cb136626bc04f89ab00aa03444d4811e81a326cc40980ff113a26cc066888909de141a04fc09f019626cc08f89ae813f032c06889af00aa027c06589af00aa26a415989b3113a03340c8888909de141c15185ee813f26a4241819105660a8c1dd809f09de0a140638baa813f269c50489b31026227455386130c2a21d40c28b8880ab034407a80cb1366015427789af013e047c4d4409f8776135c0c88599110e103c3848a3507be268202ac9af00aa032c0b0405581ea135c04f80d113520ae424382e500aa06c207ac0cb136626bc07a811f913a269c391853906361a644d689330aea25343aa874f0a5e266c438848d03020b0c08f4161913a269c3918539063626cc34c89ad126615d44a684670eaa1d3c297899b10e215440c0811f8a4e0dca07ac9a90196314c06889af166e14a45ec8b6b0bca2dbc58a811f178215640c889a71356338461486230b9a0ca43138cf515762d340e28d650cf237044d68845167203d46cd84ef02c1047e4d389a9056601844d7818d135a064429c80cb1366201c422816301ea2244277877b023e19a20b2c77b0fbe1da20b0cda70a962b8207ac2b3130d034606589b3136211dc4d740cb81a2032c4d780f512fe13b412640f59362034406589af12fe062c276817a81a3032c276818b01a203d44d3853902c2269c4d785cf108a26b207ac0d1019608ac497891b09da062c4d38165135e25cc4bc816d019a173c443819301ea26a20b6c845135903d60cf889d134e26b418b80f50aea1d54339866f0c6e1c0a0b2c18b134e1c8c06880cb045624b427689b1046a0c8c47c85fd0eae26a444380cd135e22745008173037a0832068c18b01a21b7c065822b1262269c39185f705e226b20b0c193032219544d440d181a205844d5877b135d05860b080d104e6032c27683c3134e14e40c58723045624b441889a9077a29844d7831b005503460b080cb09da03440cb8199096e1462068c18b135e22744d385390e460c6c06889ab02c20f0c065822b124624b449884ed02ca062c06584ed1112033442289ac82cb26a40b6881b087213fc44f87a50a8606bc4ef83b281a3062c4d385390e460584065822b124624c4497891b14c226bc0b280cb09da29841e1818b0322222417b80d1019a118c54b833282cb26a41918a4102da09440c9833714c2059219bc6a301e90946065897912e6062c39183c3124624c427680d108c62a5c3b4820d04a220ac19b86d881eb269c29c872307861dc425b80f4866f0adc4c343338ba208320b2c9ad0aea071a0b0c0cb045624b4498891b031626c40b289a70e4614e447c85fd0cc626bc325837310fe058450041659362032c115892d1262246c0c589a70e4614e447c85fd0cc626bc325837302ca1da2115c0cb09da09344d8818b019613b44d7817b8d1e1ae2065c18b045626ac06589af0ef605ec38a869b005204444d4417b845626ac4d7877b01962274141818b134e1c8c29c83cb02f613ac4d7877b056606444ce8807135905ee4d48323136226b449985751636253431287a90eba1d3c25b870302f61a8c43880f48197032c11589ab135e169451684eb0d71032e5cf822b1356062c4d889af0646067c0c989a9056613ac44489870196031c51684cd134508ae4d6818b0456269c5b489ae8457062c19b89ad1636228c2ba89a70e46211426d80cd067a110c1e88333135e0c2c297843308fa13ac4d4834104e619a44518575134e1c8c29789b10a72253452f822b1336108425b861d01e90cf64d6818b134e1c8c19b894d114615d419e89b1135e0cc429784eb07860e0423e899b06920d0219ecb1b13c50cde19b833d13610d064d3853917662d945c48094867b13ac1264337935a062c19b8845134d0cde4d7818b019a1694275888913520c8a199c949135e204c504854f01ba1b9a0b6c56f0dc205b2191c7ed134d0c6e2b4851685ef14e43918173110203342e4419f833e269a16bc54b1b3109d637786f284532ac459842258a9226aa0c5c4eb0449) (q (ReplayFast.packedGroup 6 0x1832151c0231532096a14ec801109a1d8214dc375111a1d040f7826c852b33d44d58afd04a10a4e3a1858882f70554549817a850b33d41cd427192b216541f2426d8e8616246a442518b5e28c209dc5af027509362d78af68497269c3518b8b041908ae11589ac838b0dd41c38777033e07144f94243822a177a11acafb135908ae3ac88610dd5071656381b10bd9070e1bb82ca837b36ec5ae41b99b721ce20d8cdb916b906be675864c833f37043d5418d9b8218120c5cb510edd05ee342876e82cb163c3b7416196a21daa0accb510ed90556342876c82a31cac37641438e5634ea09dcb0d1a7504a615289a6823729ac4d741178d3e0f52075c01101d503fe19f8b0481f70104582408b86ee2662019c617054e2b52017c033009e26ac17683ab005e133407d83cb140a0e8423e8303147e24ec16a805d0a260c54132832500e60c041da808a81f713ac017403381f600bc1e589ad135e225c08b802f134e03fc4d489af158607d407d83cb135a013c55889810252046c51f83030a9229a40198073021e1ba2019c0fb135e26b401781f51302225c4d380ff1352013c1c083030066000400b8377132210bc2b582fa822f26c425b84ab009e26c422f802f096e045c0fa83cb049a109c3b8837706f21ccc4cc8b40825326b444b89a70aea1c8c2fe80d115e21aec36f8ae50a66263418d887081ff03ec027802f03220d3a07dc4eb005d03563e380d481a326b44ac8805117100be01789af01f6045c4ba80d081f7034401789b301f613bc4d68575129a27144d785a5074620e436340fb935e26cc068897f005e013c2d282c90d36122c43589a908d2269a068c0d109de03fc07d811b009e064423f8315079a055207dc9a70e4600bc4d989af102603fc4d588ab135a15d444b8129129a0344277804f0d321d9c08f8a0901f626c407c89a9126610140d98143157a027e438809e825326bc2d1813a823f1a6436f88de81ff013c08f80ff135d047e04c89b081ff26b44d98947005e2004027889706160c0c23e89a701fe2264087875b11f22acc29c802b0f5a0d7c08f802b100228ac41b83af0852124c43888190411047e2d182650dce092a087c89906162ec207fc04f01a213bc4d4830310620f3408740fb9366259434c8a0902c1034601789ad01a226ac02c8111022d034601789af135a013c04c89b113660c2c07f40599366253434c8b8e80931e0c29a402f80b226cc4d78049136600bc08f4059934e26cc01789ad135e01644d5811109de251c5068897100e013c068830702aa2a9434c85fd02f61d4c21f88dd10361b141ea40d182ca046c0aa83cd10d501664d689af009e0bb423e8303013226c402c84ef13fe27240888591065a099202cc04f013226c4181847d07560bb44d6802f135e225c4d988070c22269c0b28469182a314c068802f1366013c04c89b10606269c44c89ad128e11f44d78897100e03ec0c88193033201645b683d114c6084421787850ea61d340f288bd0e0a1a8c3e185b50cf501664d989b1134e22644038947112e2b0c02c812911821d4c3c188bd0a061c143e282bc8253269c56189b3128e225c403842f0a362e9c2b5810d0782071c35182950bf22344106843f0a861b24366866a81f726b401789b3009e02644d88303134e22645a689af100e251c44b8ac300b22cdc29487290bca059460a8b3308d2314c58a80410c7a2f0423e86111b320eac1768d651b8234cc6d3896b08922b0422c846507a20f340198a35021e0034108809b0aae2f5c5c3832f085e205c3c282b51852070c1c8874d0bf204a433283830bd233ac2c783fb0c9a05646d980fa81a31fa426e818b087a0b541e68a630136034423e830305da137445d826506b60eac01883a109ae0ac41d88ac5142606c4149829b072e054412140d19852086c699802f009e0c0c39485290bca01045998b1511d6163c6a28cf7134e26b44d78c1d13662f043f48bd70ab20eac23e82ed00620e8412d81b910661dbc50f863d013236646b28dc11b4e1c74675877d11fe34e4068838c831711f4176830304ca0cb44b5417b9186230455e8947112e201c2ba8aa50d321c8c2fe88c711ba050c1168ae482cb251c4d3804f0aea1a6439185fd038e2d4c46e86a30dbe2b94299852710ee0a72019c30308fa0eac4cc8611089a28d4101805d00660cac0db4155809e043c08d414f803e006c0a789c6805f26cc02789a9005e1fa450689ac805f00bc4d4804f0fd2045c4d6847f03220444277810f079a0c52088c9af112e26cc40384d4821f0644295810e81f735143b78a87071a223450888d9072a055c0e8827081f311fc0c883bb062900be4d4847f009e00bc2778191062a0f34295810e81a30554068405599d229ca017c9a7135206444d9804f0e4626bc3f482b30ef626b423b89330aea2114312880713621d740668a2708be00bc07d8a1c805f00bc4d4404f80aa07d44d980f91356013c0b2802913521c5402a81f7135e1dec088416d936625fc388416580aa07d402780f9135626cc0b289ad129a15d445184ef00aa07dc51b89af16461dec4b1888f134e14e4391862509b6147c36e851d11ba17542ed85f7114905960b289b3135e047c0274165809e26b44d489a7108a033447d40d186ea0e1c068416193662524373843e81a3261416b80d082ab352443d88d91349) (ReplayFast.packedGroup 6 0x26c204ec09d0d2e1a545cf8113135a26bc3fe889300561ab44d8895910762b3a0c1cb2b054d02764d38113135a0b0c4d58183008e02720c1c113135a0b0c4d5847d079600a44d489a709b62e7c4d384eb135a26bc3fe8893136225643ad85fd11f206ec32c818302e22cc2138c2b1166102764d689af0ffa080427584cf04e22bbc4498029135226c45678851005a1a8c04e85370562142a0c1c9ad0eb6224c4ac85a7109e21444d388f90bfa1ff43f7834903aa09cc0158bb303061fac175871f0d6220bc523873507710bae1ad89a6844b09cc3bd8224858726bc455877b11261ff4356429f80ae02e2136c375040b26c46cd854b010d04ae67089ab19ea16bc09541a9805226a44318299095d044e08989a682e317ec5d741498ef626b43ad889312b22cc40a4878d143624242cd89390ae60f1c0b884cd070a286c36d8603045e0f2c175829e833b288c4468375010e06f421589a50fe209b2095c8e1066d044e08989af025625fc253412b822600a44d482050cda0b0c47c85fd09de26cc4d689590eb604ac2fd8659175e06744d580bd03521c0438582c6835326cc100842506f2005c4cc82990b3904ae27789b3078627c2089c2c3022626bc23b411988fa1572089c029135208141618da7024e04ac116893717ae2ad4614800b11b623e431e84ef19c235944d789b30722220c629802d06522f04140874b0592156448285e314a22aac31389ad1a6607544ac88930eb61ff430c896d0b4e0be43f788290226180436f883f107a06a436a82b70d5e0e4a089c113119636640e28a43175e04621c9c68b14b10e4601489a9040a0b0c4d983cb1b4e049c095822d126e2f5c55a8c290016236c31e84ef19c235946a28baf135633d42d7840918a60ca43b28d33048a0b244828b1515762b6c0c589f11b3207143a08d4915ee238455586770bc50e3623e8baa870f0754197435b8a6e208a102c20506b626bc53782c3129220b21adc029135e08144d482c31132252453788f9068f26b40ea8acf11261d6c5b3420788fa0bb41324205858623e42fe89af005226a41a389ad03aa2564449875b0ffa0d641a085370ce221c4328409d91f217f448e8651032602720e6c207040a0d6a0e0c20d0eae070432c8937039a2ebc29e435b84ee2eaa1a4c95911261d6c4344347935a2e7c4d982c311f217f427789af12b2224c3ad865903760f44266834503ea128c5984345899a09cc3bd84e51356017402b89d7175e11f4176842d0663184428742b1805226a43d880bd05610b0e4d889af058625fc5cf42c3894e0cc2158c2b10402132c50781930585037e0bd8d45066e021c54c80de8687369c023854b066e33d4470434191261dfc3a78b30867b00c433f43379a8a28c40c5808706ea1d046998af8866300a44d789ad066229bc19b813e811707d455086e50116232219bc9b10776369c670802917ae188c614800b17820a044d489a70c7a1cbc2f289050e8e26bc198897f18a62c5431389ad129a29bc69984ef1126351419b8559017a178c555896d02ca0cf46aa81a7155a26c408f877115ba0fca19ec9b10a96366c6b289af077613bc4468375010e133414c81f5119212e43fa43379a8a26c42a58da719c200a45eb86231852002c5e082811352269c31e872f0bca24143a38c53162a189c4a68d331b3635944d58cf7062e059419b8d5511b22ab44bd81a7175e021c1ba87411a922bdc4708aab0ab2178a19bcd45145233840148bd70c4630a40058bc1050226a44d3863d0e5e1794482874718a62c543138d4506d626c41dd8da7066d0c5e5e0828117ae26a44d3863d0e5e17944828b150c4630a4670896d15562d3407c413f8d3225344d489a70aea047c18b8a090e46049409f874f10e21acc23643379b3626c42a58087099a07d455088c90332065c1da4331973e26c20d3c41d045a2a3a09ecbd71352269c5e0863d0ab21fc207cc1fd17ae26a44d38bc10c7a2cac2f14087944606e2014c9a7010e11fc1988299032200a41828309060e02f445d8490810f11c44d98331135e0cdc34c89ad100e021c277894d1256230c4d789b30d321c444d68807129a224c3ad82fd03aa20b44b388f90d6e2e8c015813d026a069c3d684390fd1021e23889b3135a0cdc0c88331010e03e427c89a6866f0cc4014833393620a640c8847f060a0c2418380bd11761242198c9ad135e224c23889b3100e1a644a6833112560ccc0ea88c30dce00ac29889a6866711c44d98699135a25344d7880706622c8c26c84ef0fca139c274847f13620b944d582ed0822047405e85c8866300a437f432f935a201c2f9802b13750cae5218a0310390b964d78893100e02f415982e486472c3c2a5832285072af41418614864b1a8c29b855a85cb1dec032c6ad00ca0ebc4db42a387862922136c71d04d90a6e69982e5135906e6563885f037107be67a84c2834b07bc0118656825f25b40b28a230eee063417a873703620a6c5634023804604bc15181a486470d0c0dcc1b103722e0a16bc1b10e6d06f62e58789031a0bd439b81b1037a0b5c46b430195562a14153412393560eac1c082ed02460c0218dc6a10c6a082217bc13105ed0bee11a822b04190bde0b2888d03890bc61ba82e7958e06c2172c88d0e8207bc59d42cb8c12203a164cb6b0c0d0ae644a8606854f0454152ca190ef2))) (q (ReplayFast.packedGroup 6 0x187c5d641df982a2d6413c81fd16662f5c4d489a7178218f4595824283ab01341e883bb13b1063e46a89d5031d06c62e6873f0c46305413c406d99c233d46a28d3315b605945118777031a05b439b81b1158e0dd444682ff027d013602689ab00da1dec4d741cd856e1cc41c7406d809a26ac4918917124e24a4017896312be295c26c802903ea0a6427589ad00da26b449189171252258401789af0fde16e2036c9b1134e21cc54589af12c2223c1728377112626a40e0861f0e6216a437d85ab1142153416386530c06052c0ea404d934e07344d888f9135e013448b892712522ebc4d6889300d907360e68379135e248c48b8929175e26b41bb8893133211f424e8495093200bc014829903ea15242288219044a23941ef8213018a08e425082690b5616a44cd41d59572266a036c06d1361073626c8927122e26bc4d681f5009a24a42758baf079623244d888f9112601b63ad8a9d00d906ce03e840a80db16dc330404d805e0a64017802912ca0bb426c81f5009a0eac034404d892a01b402683ab071106a62a581b082a32bf40a841a790662b2c592415194622bcc0a8414797ae051c4d4418f911a1ddc1ba818d158e0b5c0b6c2f509de088a09fc8e11a8a04fa083c2a9020d048e4db809705522a32090cafd05262bcc57b4117822e265a04fcc531556048c07c4029824226bc01489a9004e269c389869b12fe002c0b681a7013226c44a4868d031e226404f85ab118212ca0d3c121004e26ac4d68a0c82db04844d780291352009c4d3869b0016069c04c89b102da063a0d3c027024226b44d58a0c831f1c4c34d897f0b3e1a3209fc13f024e070a091c4a71851047e2e385b90cf5045e24082bc81d734cc59289ad02f62bdc19b80870c3216b2054c3d105a9009e0138121135e26b42ba82fc804f002c01380991361027e52084eb075605c418180bd08fa140417683cb070213343088bb30e4e048c0c783b50152011404b893b0415009e4d384a7005226a44d68027135604844d78699013e26b4013812100521a644d78807129a259459189a9017a2a840fa81930332065c0d4811701d5027e3b389ad100e253449987231586225c2ba830b023e06cc202809f0411045e2fe89ad11f2224c3ad82eb06b103ae0fa8699135a201c4a68965164626c425b8518804f129c01340d19b4e0812013c9a702421a644d589af135a201c4a68029135203ac01385fd126604440688723112e15d4217811f11ba1d644b9897906e6098c08b857b0a8614cc36086bd03b6192c28681df0db9009e07580291352002c090802718a62d3415c8b6f162a2c143118c291a8a26bc4d688071a6635944d88d9b0a960eec22f8da7155e0fcc0d3836b010e0dd44468131155603e2075c121001626bc0e0830701d61d7449941c189d62a84372899882e301743a24147934e2f0411d412193660f2c275817103aa002c0148b9f02420c0c23e8a690c2207341db4121934e1c4c4d689590bfa04844d489ab081207044d983cb09d626a44d3861f057a051c26289df0612065c13b83b68383269c2fe89ad12b21c4c30f89b3135e08343ac877b11f2099c32988c5038219cc33788e9007907565cf89b080f326bc55e82ae808b26a4022835d00ae041403c85970ce9070e6a28d33135a22343a082db11a905c64d984eb005226a4016817103ea26ca0b8c6b9002e0de44cc8299050d052618381c2822714dc5a340d5840213ac1dd84b703d61344323400b934e002c01480d5135e26a4398869b0801037e4d487311482022a06ac9b3135e13ac06a820101be09cc3bd89ab022626bc06f877b1356011c06a4113936207540158213079629a416040df936603545cf89a7135a26c43ad8959040213ac4d7889311f20f2c1bd827081ab26cc275800b135e00a44d48b9f1362075406a82730efe1dec01588031356084c2fa83d108fa29a40e683b681ab26cc5cf80d5135a26bc449800b134e26c43ad89590e262b4c2fe88c5024214dc49b8bae81ab26bc5cf89b10052002c4d689ab069a269c4d487310d2626cc275861f121623e40a4408b8f920352005c4a70016022c4d789b3136211da02cc0df153e0cda005c9ad0116044c4d789b30d32201c4a6864f07a2016456684d902e226ac08c841d05da24ec67b8da719c2314c01486231852002c1948d45112634cc6b289a9134e069c11682150eca0dac18b888d06ea081454e88cd11860d1a0b8c9af0226022c4d98699135a201c4a6864f0ef6224c17981711b36338462980290c4630a4005832905922dbc58a8627169a152c6d38acd09b20f4402c8d451a6635944d489a701f22aac4b6860f02ca04ac102811906ea069c44641c5856e165c4db81bb80ae19fa0b8c9b3135a224c17e8711118604d4469413f9a6625b4470809d9a6626b44468741165a05f2045c9a7135e02740dd84cd079613ac045409d98a600a402c8b9f099a0f2c6d38ce117ae188c614800b0652269c5e082810e96181c4828b150c4e26a431e84eb1a8a26bc4d68d331aca26c44ac875b11f215642f18aab12da059409f809d14360a5a09fcd991362351446d8171038a26ac3a085af03de352204ec9ad136225642fe875b118a23e42758893068a2cc202cc113135a016409f8113135a0b0c4d5809d135e269c02381ba827f027401489ad135e1ff409f41bb870e) (q (ReplayFast.packedGroup 6 0x8e2028c5c10ab5009e4d7804b004a26ac13980511242244c1818065004a26ac4d7805109b22594277830d12fe00bc18788bb00de04645be8075053211f4489892105da011c2208419004e065c14640279356009c14c830f061a22ec4d7864101860234156828b0c620574051815f04c20eac04d80670706082c12f89ed000609d2032c9b100ca0382038c22713522f5c31e818280cb23e44d34051805e00a414c80af014a26c413989af0096259401289ab05da295c26c847d06060c3c186804707762df449e811902b61064021820300ca01c44d489ad100e23944498873019a01444cf8179039a0ff433f800300ae269c1a880f706ca028444f85150eaa09d2021c025135613644b283bb023210645be802f00520a6417683ab07fa023404d80b90c620e0c02b8042815f07cc0f880250c8226aa052c04b135e01344e489ac80df00bc1e7806e80eb0c3418788bb005e289449e8013088a01be2238a7880d32c2c033c0671641014605e83ab00520a64047806901fa025c052805d070622ec03786308097012c48a892507a2259401289ab05da00bc26c847d16fa04640148299135e0eac05e827b00ea00bc26c8965004a012c4d789ab07a22df448a8925123e0bb44d688e507560ff406e85a10b72014438182131622190414f820a80eb0d4c01880b30416023c4db80971622048c1548383159e035c06c84e7008626c4483863104d61152025c3d1004a26ac26c811901f2259401289ab05da00bc26c8419015e02b44d888c3118211f41d58265070a0d4458f830f061a03c4079804b135e080c03a87f713c22e544d640f987a200944d582ed09b209cc23e8119015a0992012c025134d03864d6889303dd009601289ac818b13bc4bf86fe80cb11fc1e789ce807f2ad40d58ad5087214dc3388b1c804b009459c802519c214a40178029182a09e439f803f0e962ccc3a389a9135e201c3bd8893017a16bc0628d65009a369c4b1895f12ca13644d88d9b0a96019427784e909ce1ab444780e1135e201c012877b1126019427786ad007e14a43a5802f005230544af8a0d18a6129c614886d155614e455a81ab0c2e147c18c88fd007903860708cf50eca04ac55d8b1518a6102439881eb0402180c3a7894e81c30ebc1dd89a9005e0bb423e893d02322df43e387c902b6105408e850d024606ec2cb4065807e2d34294802f005230543a589a90c7a2f5c0328a0d18a60a9c5958bc080cb25940268025007e26c46cd8ce10a5200bc0148c1504f21cfc3a58b330e8e2f5c2d78d6500ca314c5064065969a152c670802f005235146d38b150c4e183c1a18c291a662f04595812e80b32ad40d588a4807f06444d78807005e00943bd8893017a031414c804d14ae1364159803f135e224c403802f14b625fc5ca80650b5216ac5bd403f882613bc1798065136217cc56980e1026a0bf2012c115030a00940c8802f0532013420984ef022100960c28c53005e00a460a84a7185200945a6814701f21832012c025005e26bc0c284a71852314c0148c1514ae2d340a3871d187e1b141e0811f03a900960e784ef005e00a460a8609030a314c6b28299009a369c4b28b4d017a07f40ef8041035e19940128115135e201c08f856b055500960e38199061205c401f80250aae25ac67a82a9056a117c2328afd1b32016443d8423073a21e20e3c02f039e13bc0c28115135222644d78897123e0314403829903b6073c27789a9135e225c062880714ae08441e0856b09e2298c36486cd038e14343518481058e064c18a41db8f0a10bc00087530e9a22ec0f288bd0d460a342e185c50326263a08fc02f022a26a444c89af112e073c48f80c5100e1e1421787530e0a1f0408f81e483ab00bc4af8963135e201c08a89a9039e25cc55a8c3f0d861b1435f8617035609240628a570a1a24040f1841f007a15f40ea89a910b21a8c10681db0a65075610e85dd13ee1d642df883480b3094402c411391f21f7408941cf822a013408841c9969e16320e2c90111e60b8a0c2c9af100e25fc08a804d14ae0a2446188c1160d0456506802f0666091401789af066626a431e818509de25cc629802f005230541998bd7136202645e08559054e045401780bd18a600a460a8609166603ec58a89a91aca0a6402689651a8a369c4b18d33026205941028375038a223461485250d9e1b2c2ce8193058d07166998bd7178215642d78c150c122ccc07d8b1519ea359409e860d0262059414d826c830b00bc4d78807018a013452b853f11261dec17988a901ba16e42de80510f9a06140c0879b059903160178029182a26bc4038a0d128e071419986091362117c48981d50936031467a8c530a96366c4a189151aca01344b28da70a52224c3bd874b05e6223c3568b33094e2c5407d8c2910da34cc10a896312be26a42a68553187e2ad44c581ab140e1b0c35f81ed0912240447a82c70c66000c110861d0f8227dc53381c903fe073c09a8546842b2aac0988a1f00b22bf438e813c838b03145068c53128e26c42a58d9b122635940178029182a01344b28da709b214a41728279048a2ccc2538b1501f630a4436806c818b251c4d889af100e244c0ea802f09b211f45be893d0232056c20c88930ef60b94062899f0d5a26a43e387c907fa0714286420195ce227a0f7c9b10eb62b8a0f5c9a91142) (ReplayFast.packedGroup 6 0xb7410140b7817a2552059c2b70e621fda057c9ab0b5e33d46708d4515762e340c54037806e26a431e89a6814b126c3f78177159d00de017803708e226ca01bc037014a25fc4d740a5805e00dc27786fe81471fd44d9408f818a26ca01bc037135218f44d3405f9b360c8c4d8403d83ea26cc0fb8027019500de4d6802f135e028c27484e717d6269c02f84711366286c14c819117da1a4431e85ff056602f4052849103ee07c40f980271646250c4a0808f004200dc01e80d0806f26ac0308641075600da047cbeb17da074c0eb8b91172607441fe808f0abe0e5c04b83a7016e09544de40a580be11c450d80a5014609f423889b30166033a052c0a51365028e5f589a708e226cc14c819117da1a442ff82b3017a1bfc057829080bf028c061847100bd030e4d984eb03ea129202fc0c300be033a068c8930ef61ab2067c80703222de404f40c380be201c0c880b3014a027a04dc027013502ce14c819117d62fb44d386910bfe250c4a0803d135607744fe405f8bfe2fac5f689a70d22201c0fb80270c92250c4a080cb136201ac05981f303e2190424189970322224c0618bab09d2139c067805f035a22ec174891107ba1032067c64109062fb45f581d303ae0bb4162844112b9030e01e877b0d5902ce4d385ff17d62fb434881f7100e009c3248941128626ac01e877b11261ab2057c1f7100e009c3248941128607744d5803d1475028e24d80af03ee07d44d98807014502be05980af08e226ca059c191013d02be23888070936029635280a3804e192204fc29913f9026e28d8648812323e415d407f8326187c1434023982a008a03bc1ed16e1018e00680151679009601781f509d626b41e58ab1135e260403b89a708e226a44d5806312fe009444c86a5127e2304583406388e226ac4d38077081207d427589ad07962ac44d789811352187c35c8017096228544cc84b5013e0af403f8897135e13ac4d681f513020f2c55880a30ea626ac3c180bd0532027c4ca82a9034222f42828091075e0834002875f03960ecc18a803b07a61d1407e839d076a04dc031407f935a2c2427581f5002e285c23889ab134e01dc20480bd13522a044d683cb156226bc4c08da7013626b40148471135610244d4861f057a05f46148b9f1b3213ac0fa83cb017a2a0455889af130234cc60a860905963594386897712fa1c1c052860300fe26b41e58ab11302277418d878513f501fe10689710eb2175c03f85050806072c6a281c5169a281c0fe850910da2d5413f80ff11160bda052c9a90c3e0b1c286854500fe08344ee817502d6276a04dc2f313c2084c30182030a1a00ec3a2877b0135028e4d688f90681027e4d6848100d2277c18a827312d20aec3c687d50f25026e3ad820080ff26b43ac85d7063d01de14c81f5017a13ac1438999002e269c23880bd09d6118415b89ab053207d41438193121626b44d7807703ea13ac14c80bd050e26641bb89ab134e06641eb819707fe1f8c4d6894708e226a44d780010eba225c086842e80ef1dec47c889305fa208458d817280472bdc011812080eb2e0408b406f935603b40818a7480d31204224406793560d941a5820a809b11f45cc404b9366251c4c98a52808f0f4423e8314808701f403b8236804f009c4d7804b004a26ac0268a57008e26b414489b1008609dc13e85548087012c4d78a57009a011c4d68a5b09360a244d8802f00520a640138965004a26ac17684d900860efc1d5847d023200c41ec8065811e019c11e4043805e00a414c8069009a011c52b89af009626b414489b114b6126c26c8025004e26ac03783ab00ea010c0324075936200bc4d582ed011e02343f9847d067901be01780810836051404681790fe606ca034c025001a003c00884ba80cb22ec4e68202808f009c0128a83008d01461b0836304a5011e4d38bc118a6009c6b289af00960094026896509b2014402389b1139226b2023c02f0052305430482810e9601045998b1511d626ac23e829905da33dc6d3854b008e0eec04c8c2916fa04644cb8ce110da10641ed83e107be2aec6cd806511c20cdc07383ab00d101964d58aab04b60eac0184051804a00bc0148c1518a61824140874b00822ccc58a88eb135611f40138d65135e25941768cf7009a35146d3896312be1364277897300a207cc0f48c2910da019403a854b0aaa1c941dd844108ba09ac6708119064e2aec1f08d33000e366c10f8165066e0344470806f06e901d60138025135611f402881f309de184426c8075136201440f989131242009401389af12ca13644d5847d05da0eac13284dd006202b4512807f04162c44567407582320f3425d406f9556055c446406589de114c1e6815280a3009c01289ab08fa13bc0178029182a314c5eb860905021d2c0208b33162a23ac14c8d6512ca0bb467b804d1a8a369c26c8051079a2df408c899700de26c46cc83ab04ca129c01880ad019e30a4574825b169a34cc04f8b2b10660dac0ce4051804e00944d5847d09de184401780290532136453c8999011a01441dd811900ca265a028c02f09de009c01289ab08fa184453c89990422064c4d48299018607344898921135e259417684d9136226b419783ab04ca139404d835f00760e0c486822b112e08d417d86a3131a14cc028406f935611f4176823f075600c2032c3db07be)))) (q (q (ReplayFast.packedGroup 6 0x2b3c131849b04d208e40a580f0803326bc00b80250062006431f88ab135626b444988e5026600ac1e5821309d629a40af4019935a00ec4d3816b11f2187c37d8a59135611f4018816b0eb626bc44984eb03ea0f2c00c82288077005c1a689ac806326bc2428016804b26bc00b88150b5218fc45589ab012e26b200cc4eb079626bc13982250c2206640af4017934e00bc372816b004a26bc01786e5099a005c27783cb175e28fc08d815b14360ddc4d681c10c3e077400c84bb0e62022c51d4019899a26bc27783cb023626b41bb8a1b02d623e423e800f03f201cc5cc81790b0a048c18a817504e621bc42b88b10eb602940b6820c802f00bc0b589af003207d401884eb02e6005c4d68a1b06f226640128a7911ca0132018c01903ea0334017829909d60a1c0cb8199076a05ca00cc9a70396006418181f508fa0f2c2758a690c22044200cc031039611f417683cb005e1b941d589ad007626bc449816b0eb623e400c801b003a015c42382730c821e3410981a900cd00ee0d2803a806326bc0e5847d05da07d44d680ad006213ac4c040ad8796072c0d2803a806326bc44988e505e60eac0184097842226bc23e84cd101223942758a690c2204d201dc9af135a224c0b5875b03960eac01786e50c3e11f452084cd0796025c010803b015a2eba01dc03b0ef607141c58a1b0d5900ee01081dd07560bb40dd83510c8200ec1098166812f26bc4d6816b0eb60eac01782ed099a0f2c1fe820b031a025c5888a1b06ee02ec5598b0309d62ac20e5c02f02d61b940124135876a04d20e4cb25030d071e2d7829a834b13345be4167800a26bc44987311356187c0b3850d0cd608bc24081e10ce21a8c0d2877f0d5a079c0e389ab06ca07642b287f906e222d20e3c357113d02ee05d8a38838b1cc40ee8a41011506ee10389aa82d705ac4d841b3865626b20d4c9af112616ac3bd89e108f21d3c3e8407180e2269a0cecc2917ae26a448285090d061cba005cd9b13622c3c58981a9001503166a2802311c2352453d80c5134a2b240df4023982a0a9c011419b97822cac6148c150e3a00dc3f8418d87560a820c3cd4515d2223209dca3102f502766a2809c818305945498828816f35144d58567027635240e4405599ea287c6b289ab19c216bc161805481132234031c3750e76366c4d88da70a96022202ac05500c502be15980b6810701040ce85af0ec9010e021808309c5018e67a8ce1015e04fc511806281131ddc04440638eee018a044c2e70015018e178800a802b030400a80888027004c031400b8016061c0c640ef804e066a037c0ef00dd06b64d782831365030e01480c2834b278418d40d181a226ba09ac1f50269041e14c8106827307c409c41a183e627aa0a8c151052904860908284833f00a460a852904f10676599804110a905b62fc88ef118901c65e080708017002c0b64029805200ba005c737001617b204dc09b1365009e01389b283370a744d941878016067a087c10f136506160c389b2821b04344d9418388d226ca0bcc00b0e9105de2f389b2802f002c00b402d801600b20bac00b128901ae03589b282e7002c35c416b80162e7a0afc00b0dd1057645989b282af2a744d94149913226ca09ac00b134504ae18589b28247002c50a411f92c226ca08ec9671365046e0058296822f141c4d94009801226ca08ac51b1365044600583b681fb23044d940f9928226ca07bc919136503d64a189b281bf1a9c4d940d98d5226ca06ac8071365033e46189b2816325e44d940ab92e626ca03fc9e916950196001867e808b26a4300819a8017002c4d64035805200ba005c00b006a26bc3bd89aa8017269c23e803504e626bc0fa83cb09d6002c2668045065e15b41088a690c220ed427b84ad096a2ebc05880ab08de0b64169404589d600d423e800b04e626bc2b6877f0f0217cc19a8a690c222174104400b808a00d425b847d03ea13ac2138377096e09cc4d783cb0ada117c1f48727009e002c14c81fa808b00d427589b104e612dc23e81f514d2184428c4035935e07d41e58b1b09d603644d4802f053200a405e88930dca019423e83ab05da269c03f8035008a269c5194035936212dc06a842706ee29040e081a1019e037c5d780a10976106407080350f3d019601786e503ea2c6c2758025136212dc21383770382046a022c045005e02f427586e5004a26c40a48999038203d44ca404589d6011439289b0808b13ac017829901b226a40fa80bd134e01fc0b8830308fa0f2c02280f714da03dc06c89a9134e226401780bd09d623e44a3829903ea01fc23e825d135e2c6c1468461056a225c185809900ca08cc296854113861f4a032c30305321b9c104881700021d4c382804913320bbc132808d0481011626683ab05da13f42038baf00ca056c022833081ef03644d489a7113213ac47c802f053207d405e807f135e225c55e85bb0b7216f44e18aeb10190366275819108e20d3c027406593560c0c06b84cd05da11f4014829903ea0f2c06c8b7d092a019424f40f581ea26ac50640f5860626bc137897f09d60a8c4d88947004e1a94023895a81e7007c00d89b1059e08c2078c9a70e320b32011c8e10045038608289d081b326ac5d78a3f01ae1334176882481af26ac23e80f4819f1a940138772818b30540d240c385320fac1f682cf1176) (q (ReplayFast.packedGroup 6 0xff403480050206039c0858105135a2d345ac81fd033a2c54022802f135a01241fe810301ce26bc0148c15059601a4670803518a60ca40028609033202f45a68b59033a2c543138c2903fa21b414c828703ee26a45ad8105041e150c56a8aab0c1e01dc1878cf511c2055c518803518a630a40148c1503fa21b44d4854315aa2aac6708cf511c21dec44989a7027a1c742b381430366002444f875d0eb62874510404580ee00bc6b28029182a0b2c670803518a60ca43138c2910da066414c80bd050e07dc4d48b5b0ef6224c107830f19ea2aec0518abb1aca00a460a82cb006a314c1948627112626a404580270fba2b5455588e102ae28c4041813f019626a404580270c02011436c89030f6a07b401c80d081970834065808b004e00ec01c806303da012c36b81690ac5032e06580628147028c0178199006a0a6405e828703ee2d6c3bd8893004e05bc0ad89a7113e1d743ad8a1d136210ec48740a3934e00fc44f832515561d6c3a78da7041a23844d88d9b0c02242c21a812b02650226014820f00a626c46cd8d650586338460a8c29027a028a041c7dd004e033c01d803903da1b6436b86010dc5002651e8d650116009c3db80d10012293401c81ed0dae018c0b4804a80ef00bc024819906ce034a034c02f03321d140768069006a26ba034c02f017a0a640b58557071e05b427784e71362042422f82d102e5012601789ad009201a44d38077032a057c0a68d331a8a2ba40148c150c1226bc01a8c5319ea14a43a5808306d6241458a8c2910da359400e8ae9006a314c12d8aab1066022203bc07719c226bc01a8c5318522f0414081b1065200a460a8279135a066402480691362269c6cd816b1aca1d2c4368905162a189c07485af027a183430780a281d30044007800d0975031e277896a81470664007800d1b4e152c09988e10e8633d438e830f00ba0eac34e81b709ce014203bc02f0022003c00682b316ed01a601789af0332083c05e829900a6028c0fb804b00ce26e43ad810c80a7019c045811701d2026a024c02f009205c418789a7033201741b38313001e083c00689ad0116009c4d7806900a611f452e8077018e2eaa03bc30f00ba0664007800d1362139416184ef0d39014e449874f0efe014a034c893014a025c066802b0e9e014e0b187a28097022c0138067009601cc0264049805e26ac02989a9135a02f44d780ef0b02212c0c282c3005e00344d58049033202f414c84ef014600e401d806903ee01da077c9ad001a26ac0298101135e012408e8141135626b407784ef058503be01789ab020204744d788ab006a0adc0cc8011001e083c4d6802714f201a40fb88bf01ee08243c2876301dd01de01789ab115600d414c80270ef61ad403b853c830b00bc4d589af115600d40cc8299004e09cc29e82c3087213bc0518039007618040fb82be8093022c0138a5d077601244d84141805e26bc4d588ab1352066405e808b0532009c1398a4d0586028c01c803b03ee1b5c0f6853d0ec62af2077c14101dd040601789ad033202f44d780350aae13bc1614053935a0614017805b056602f41d5830f00a6120c080820b0306029a0c2c9ab030700bc4d7808f058505ee017829903e2065c1434179935611d45514177985200a460a803705021cbc43689af006a314c4b68559060105d61408279135e00d46298627162a14ec59940938c76080c320809282e7022c013803d00d60fca0b6c02f01160a64147855709de00f20b5c02f017a13a415a855682cf07dc051408b935e022c4d64127875e1ab204ec1c3024e0272091c9b111f226b403388930346044c088820c806b00d44d489a7024505960658062815f02bc0174035806a26b404581dd1356190a010ccf513563514699883302ca071c031401d804200744d882d10461057e0178199073d057612681af034e06ca0abca310049017e00b805e8097005c025409b802e026a013c017004d054e00b818e80db005c036408f802e023a075c01701d5012600b80491365021e00b8086825f005c0974149802e06f209ac017037104ce00b8336825b005c0d640ef802e03ba087c017021d032e00b80ca818f005c063412b802e061206ec01701ba26ca086c0170219048e00b8182823f005c0bb406b802e01aa08ec01708d626ca08dc017079226ca08bc01714c9045600b815c8223005c0ab40fd802e052207cc01714ed03de00b812a81eb005c4e440a3802e028a078c017023d037e00b811c81b3005c5c240d5802e148a067c017022d002600b8008819b005c08a40bb802e03f2058c01701f102b600b80f68157005c07a40a5802e037a04bc01701b1022e00b80d480e7005c0674067802e2952027c01702a626ca026c0170cb900ee00b80b08073005c0554035802e04b2018c0170c9100b64d58051074a29f200bc017135211c4017402582f626b200bc017004a00bc0cc8011001e07d42758a78804b00bc27583cb002e0a640fa8025050e065c0884025805a005e00b89ac80330cb41324017802e00641a689ab060600942778501065a06ea012c9af002e269c0b588f90c3e254444987fd0032009401889af0b4900c609981b50f2210844c78718804b05ac4d7871b0751006600c870b0dfa013c14c801703ea26bc4be897702d600d44d388f914b200944d78853002d00964d688930072) (ReplayFast.packedGroup 6 0x359401b8c290016269c5e082810e9621b44828b150c4e34cc00189ab19ee2aec10f80c100c606cc2ac8022800700bc004800d000613bc4d780351a6600a405e817b040602340d08005135a002c4d38c5319c230545eb82cb065218245e082810e96241458a8627185221b409e855902ee1834670860f1a6603044d8854b077616bc4d7877b1b3600d462988931aca00a46148da700c603ac09781b30e86351457f871d06fa11f44c5806500b100364d7803518a633840148c15000a0b2c1948609001626c44d38bc105021d2c4828b150c4e30a44368d9b1aca003418689ab19ea16bc09e8abb0c1a23846d3854b01d5003600589b1135e00d46298ce10052305400282cb065218244d68003134e2f04140874b120a2c543138c2910da366c277800f027a1834307800c801f26bc01a8c5319c200a460a800517ae0b2c1948609135a002c4d38bc105021d2c4828b150c4e30a44368d65006e26ac67b8abb1a66087c060806303661564011400d8b5e0f144d7803518a635946708da70a9603ac470874319ea1c7423e8ab503562d9415d400b935e00144d6875b00ce26a444989a701fa04343694003935e26b4449800300a61e0429889a6800700a460a8005135e00d46298003169a01c2001c9af006a314c6708029182a001416583290c1209144828b150c4e183c00188d9001600346b28063005233844d7803518a630540028609048a241458a800f1a6625b2007cb4d0006262c00289af006a314c6708029182a30a40d98d3305261c740a3400d82b2055456588e080173384699896c800700bc00189a70326039c67089af006a314c0148c15000a2f5c30489ad048a241458a860f1b360b2c19486271352224c6b280bd011630a45a68147002a1dec16180d1024e003c008871d020a1d0c1288157013a288c1ba800b016e00343e487c700ae274c2cb8188802b2f045a68b2b134e33844d7803518a600a460a8609120a2c543078d9b05960ca43138d65011600dc0138c29135633dc4708d3302ae28c457b8a2303660dd40058a7b018a06fc38e80f7187a30fc30b86f5002a02940b24015805e269c29c80dd135e224c01580df012a1ab42de88fd115a229c094400f987a30fc55a81ab0c2e1bd415d88fd1521000e01780e719c226bc01a8c53005230540028609135a09144828b150c1e366c4d882cb0652189c4d48d65001202f414c816b001e041400a89af006a314c0148c15000a18244d68245120a2c5400789a701ce2d34001802d000a02944d6808b135e224c3bd803518a600a460a8609048a241458a8033011603444d78ce11b3626c401a8c530052305416583290c4e1ee46d3854b00a900ce44f874f025900b64d7808b01a21dec1618ce1006a314c0148c1517ae18241228905162a183c6cd89b105960ca431388931aca269c02c802d0f72369c2a58054805b009c04580311a8a00d46298ce10052207c6ab8d3302c2066c59281650e86027200ac9ab19ee0eac02b88e11a6602e40ab8a3115ee18ec51181b3002a0dd40fb800b050e29ec27381bf005a2d340148c151852051a016c71d00a20bb41a84015805e041405e802713560eac02b80e10b2e0284368815b01ae0324320400f935a004455a81ab15aa00540088ce10c1e26bc01a8c530052305416583290c4e082c0b589ad001226ac67b83ab11c2003c4d582e1136209cc0bc83bb08fa158422e802c802b26bc3bd8439116e26bc3bd8ad912dd0046670860f135e00d46298029182a001416583290c4e039c6cd89ad1aca30a400889ad135e3384307803518a600a460a82cb0652189c57480e71aca0b0c6a2816100c634cc0e4401199ee23840ab8a31144609fc38e81bf028606cc1ba8d3314f6002a007c0f1011626bc44986ad136210d410580e71b3635946d383d907760464099802f0b72022c1be883b06fe0054049821302fe2af2006cd45134a35246998af6800b00bc4d7803518a626b44498ce1001202f40458029182a009c61481910566023c37f809f02d61fdc0b6806b09ce07dc59180b10156003c0c185290ef6034417985af1a8a06c413c81270abe22bc0578329134e2ba4105800505be2f0429d817510da241458a800d1576183c67a8aab061a0184241805106a900360b08011007e00bc01a8c530052305401b82a5155615640d58ad500662f642d9800c807f238467a830d09061ee412c8768802335946cd8a2315d23514518818706ea017c4d28d491a662bda007c02f001206444d78035017a0acc41387f6801b150c1924009805e26b40148c15185201241fe806919c2002402d89af006a314c5e0828103620ca40ba800d005e00a460a8199135e00d405e82b302da2f0414082791362040c08284351b36314c0348d651852060c29d886d120a2c54007830f1b4e01b2007c02f0332016c1b380d2801b26ac18784830756029a004c011001e003425d802f0052305430482cb135201241fe806919c2001408180e7021604140cc89ad017a30a44d7803518a605ac194800900ba03b467a8557169a1d9429484ef03fa06744d3886d162a00fc55d8aab011100260178029182a0b2c02483fd00d233844d7803518a60ca40cc816b0c1226a408180e7021604144d68c29001213bc122886d120a269c58a803f0c4e2aac3078088801300bc4d7803518a600a460a86090092))) (q (q (ReplayFast.packedGroup 6 0x9c00b802f135a00d400080bd00120f440118013005e26b401a8c53005200044f38c29182a000c3048509162a1cf419f80bd0012269c1e8801d00a613bc0238b05001a34cc5e082810e9621b45558131018212f46cc80db1aca0062009c02108ca139c225801307fd008601780bd135a00241e88035000626a44d38021005e02f401a816d055205ac1b489a708fa00ac0178001017a26b400483d1004600d403980bb000626a44d38ac300a608242778211149500ae6cc8cf5006a314c014800113ce30a460a80030c12142458a8bc105021d2c4368aab143e1cf419f8b051352006c00f887b135a369c6b2810f0266003c57e4021862a13bc0298ac2802f26c4118813907761d7400b84ef01f2029404b87850f9a03c42dc4017802e00ba00cc03518a600a400089e7185230540018bc105021d2c4368aab0036007c43d8da7010e0dd421b8018803b26a4561401983660064142400f827a1c72006c02f000200344d680bd001e0f441dd8a63004226c2007c9a7006a314c014800113ce30a460a800f1362000c5e082810e9621b4555803518a600a400089e71852305400789b1000618242848b150e7a0cfc332801b003e21ec6cc8da7135a3594699801d08fa04c4060808706ea06cc142821b0e390076000800f1362047c00e402383e2065c09b400f805e000400689ad028a053c20d81391352008c007845f07fe0fe4061820f0332031c029400f805e26b4033800f0002085c04580290532009c449877b023e020412b81f70dae01344d380bb00e60244298857e8047000420d8145001e26b41f883f50eba224c22d400f800200344d6801f003626ac23e82ed001e00bc000800d135a02f401183d10042298a011c9ab08fa047c00e400f936205144878099083604e41dd89a700f6104432083f107ea1104007889309a606ec3ae846308ba0db43d0853880430664004401d805e0a640148042801b00bc014829903e6003200cc02f06060bb423e8b7d132e091c26484d3092e041c042807b09c500566d380991b3204d2008c47d009e0f344cb400f805e093c083400d811a0202005c0670eb62cc2004c02f00ce022c14c8027009a059c07a4003805e02f40c882b302d9000600189ad00160004004800d0f2a1e2c3cb87d7134e26c403389af13522b0c007810d01b1003e0458122801b26ac1af83030375002601789af006a314c0148c15001618244d6800d09de09144828b15185221b4045800300021e2c3cb86ad09ce27fc27489a71aca1e644d48009017a0a6404c89ab19ea03ec2d787dd0fb61f5c16188af0f6a1edc4fb8d451556287c00789af006a314c6148029182a26b4005800d09de09144368001000602644d587d70fba27dc55582c317ae182407d8905162a2d344d38d6513521884029802116562f02007c00f060e0c1469984730262062c008888d073202ac32f401186ea0044088803d039a15da007c02f013226ac3eb89af006a314c6b2879717ae26a405e808b016615dc5e0855902220052006c02f000626bc01a80bd02f60eec0068193002d003600189a7135e00d46298d6500021e643cb8029182a002c5eb8609135226b401b8c29001a003c2d785290fba1f5c39789f7033a21b40208b551556199409e87250e3a33d40d78afd027633d457e808b1a6605741ba80110222092a00bc013149500466d380170409003e000800313560d7c0dd400d805e02f44d7803502f6000c0008797001626a4004808b05320c1c181831d06420ffc45d89ab011a07343ee87d700fe242c1068111003900060178029182a002c5eb8609059626a40018009135a02f40458299006e009c4d78d65006a314c00685290ef61cbc4828b15001e117c4d380110002269c4d7800d0ef626b45d0800f0016003400189a900222f5c4d68029003a26bc01a89a718a6305430480370a521cbc4828b15008230a44368d6515862d3406684c102362cd455580990cca00545958bc08003013406a849b00ce13bc0bd8ac3169a0eec16a8bc100e203fc2ac8019004e035427783bb08be26bc16a808b009a019c4d3803518a6359400082cf022a052c00a80e300f1006645d82030422023411c814b01c6082426080148023269c4d68003001600340078011135e00d46298029182a2f5c30480370a521cbc4828b15008226a45a68bc100e21564332802f0a7226bc3bd803518a6224c6b2808b0132005415780cf115603dc2de80ad0a7a1d8c55e8871030215442938124802b00a46148020802326bc3bd88930eb623343d689a70a71003e4d7800d0ef626b44d889a7174100364d7800d000626ac4d6800f013226c2007c0a5012e00ac5d089a6801b00bc006800313560c0c4d789ad017a022c14c8027001e000c04c89aa801f26c4033811f16460134054806f06720cec072400d805e000c4d589af006a00244d680bd05320e3c0fb88bb001a27fc00789b10132000a007c9ab0606022c0138067009a02a423e82e90031003601789af006a02f400189ab02da02644d8400b805e000c05e808b0532009c0c882b3135e00d4047838f02da01ac4d8800b005e0acc05e8299000626bc01a838f03ee06440b689b108be023c4d6808b01a202bc1d789b70116009c035803109361222005c7cb135500166d38148800726bc01a8c5319c200a460a800517ae0b2c1948609135a) (ReplayFast.packedGroup 5 0xad4154800d003e006c4d88d9b086a12f425f83691b4e03aa002c02f00020034045849b004e07dc0018ce1185200a460a89e70e7a00d462983290062023c5eb86090a122c543138007135616bc67a8abb1aca00dc294872f10da2aac4708a3102ae2c8c4d68d3315fe06cc1ba873b000a29ec2b3871d0279001e017803518a600a400089e718523054013808b001a126c0fb8031011e18242848b15009a0f4459181f303e2000c6708641134e2f04140874b10da2aac3078011071a09ac4cc8d3312da3594004802f001a003c045849b004e01341e88d3300020ba449d80b5017e369c0018ce1185200a460a89e70e7a00d462983290062023c3048509162a189c4d480390076007c00d802507560dbc43d808706ea06cc04e8af712f6001c2c086f0801f0f9c6cc4009985200a460a89a717820a043a5886d1556003c3a14003801226ac00180991361000e4d6803500060004629802913ce305461480130e3a2d340a34013800200244d580350c5a30a40148c1513ce1cf400186090a12314c58a833f11d633dc4d38bc105021d2c4368aab143e2bf409d81510036007c43d8d33024206cc6b283750e760052004c00d093600d462980290002279c00d8217011630546148da7135a00240c889a71782182414085090e962c5443680411556199400b801d0e3a06bc00c83bb1b3234cc00981a70182359451181531a8a100c5674019806a314c00089e7003a1c7469980191b32000400d8017006a314c01489e71852305400481910c12142458a89a717820a043a5804110da2aac33289a9135a369c0d781a70182004c6b28a2302a63514087401d801206440148c151852086a009c03518a600a400089e71852305400481910c12142458a89a717820a043a5886d1556006c00f801710f601043328193135a369c54f82bd00261efc4498112802706bc67a8afd002500660178017006a314c014800113ce30a460a80090322269c5e082810e9621b4555819713fe064c006829907c6117c04c8d33003200a40048191182a30a410d40198e3a0a1400c82bd00ea12041ff81f3011a18c403e84e2803300d462980290002279c6148c150012269c0c88bc105021d2c4368aab0c12142458a8d33013204c40d989ad0082199406089a9002e27fc6d3821702fa35941ba873b029226946a48d45021d005e017803518a600a400089e71852305400481910c12142458a89a717820a043a5804110da2aac332819913fe369c006801f003602f44d88d9b01e610d425e84bf12960aa415a8369002e086c38e4017813233d450f8afd002735940754009805e26b4006849b006a000400f801b0116)) (q (ReplayFast.packedGroup 3 0xa460a800113ce1cf401a8c53065202f4002819f0a122c543138299071e0acc15a82a9001a007c00d80070ef633dc55d8009001600bc014800113ce00d4629800319c202f414c8005071e0acc045800d0936001c3c0877f019a0024614819f0a122c543bd8cf71576026c4d58273135a224c60a873d0652189c00f801b042e21ec088804b062208446d38011001e03aa005c9b11b3610d425e84bf06d2369c0754007800626b44498001042e022c4d3800711f2002a003c02f017a0a640028035071e0acc0018ce1185200a460a800113ce1cf46298329033e142458a8627006e2f5c5e082810e5e21b4555860f0012) (ReplayFast.packedGroup 0 0x26bc000802f006a129a000c9af1aca00bc0018ce11852))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000008000006000000000000880049000000820100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000008000006000000000000880049000000820100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000008000006000000000000880049000000820100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 59, 84, 87, 90, 103, 107, 157, 158, 183, 205, 230, 234] 0x44000002000008000006000000000000880049000000820100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
