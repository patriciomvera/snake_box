import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4586)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xaa14c22815) (leaf 0x420740c815))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43b869) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17aeee2a4)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xba16c2984b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2744d81d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16e2cc53897)) (.fork (leaf 0xe61ac33863) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea394718a5)) (.fork (leaf 0x16626c49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20238460881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16fed829e)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61cc3585b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1021842f859) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4780f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d636c6584b)) (.fork (leaf 0xee1d439853) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f821) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1887092ac)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be36c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b43584d) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822e45b8b5)) (.fork (leaf 0xda1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1942a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e86c)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1aa1d42c855) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x181efc2a8)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043c841) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x202304588a1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee2dc53837)) (.fork (leaf 0xda19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1518f2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b21e42c855) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0x123816))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x11219b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xe619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x10e1a1) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b5)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1722dc54839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15222414809)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x1762bc558a3)) (.fork (leaf 0x1aa1742c855) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62d459893)) (.fork (leaf 0xc217c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xbe16c2984b) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f841) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee2dc59837)) (.fork (leaf 0xe619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x172ede2a0)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21842c855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a433829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x202384688a1)) (.fork (leaf 0x16224447889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742d84d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1d436865) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc39837) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x14620c11803)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16ced229c)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e62ec59893)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be35c6785f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x108a0f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4c821) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1857032aa)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be3746d85b)) (.fork (leaf 0x14622c41803) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19631c61883)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744681d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xca18c22825) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c234467851)) (.fork (leaf 0xf21d42a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1776e75cc)) (leaf 0x17e2c45782f)) (.fork (leaf 0x104159) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc53837)) (.fork (leaf 0xd619431843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x12e25449883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc78881)) (.fork (leaf 0x1c629c51883) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bd)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19623c45883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b635c69893)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x103153) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1686c929a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1aa1d42a853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2444688b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1538f6)) (leaf 0x1de2bc5388f)) (.fork (leaf 0x1b61742d853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61bc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744a88d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619c31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ca38c62865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x150870)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642a849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1021842f821) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1a432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e2644b893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16bed029c)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa15422815) (leaf 0xda19416825))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d636c678cb)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1558fa)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b616c2984b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x20220430841) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x18e31461883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea19431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214426849) (leaf 0x6b056)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x176ee65ca)) (leaf 0x1622bc5382f)) (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x17a2ec1e83b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d86d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2e45b897)) (.fork (leaf 0xce19431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b9)) (leaf 0x1822c456891)) (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x13623c45883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10216d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f22e45b839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb29a)) (leaf 0x1762bc5588b)) (.fork (leaf 0x1aa1642a845) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xce18c23827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1762dc59893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1548f8)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23646b859)) (.fork (leaf 0x2022043e841) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ec35863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xd219431845) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x12c828))) (.fork (.fork (leaf 0xc214427849) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x173ee02a0)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21642a849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1722dc598a7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61ec39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844e821) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x10f1c5)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f89b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1d432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 55 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14f8ee)) (leaf 0x17a2b45282d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b62744d88b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x10415f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c437851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1c22844f891) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15687c)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63746d85b)) (.fork (leaf 0x14624c41803) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e234467851)) (.fork (leaf 0xfa1d432835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc53827) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1528f4)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf617c2e85b) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13a26c4681d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc59897)) (.fork (leaf 0xe619431843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239471865)) (.fork (leaf 0x13625c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x63e)) (leaf 0x16e2d459893)) (.fork (leaf 0xfa1742a84d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19626c45883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1101c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e635c698c3)) (.fork (leaf 0x10c177) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(finish h)⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d86a)) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa15429845) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762d459893)) (.fork (leaf 0xfa1742a81d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x153876)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xf61742d853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43582b) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xd619c31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1706d929e)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17a2d44a835)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846e8d9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c658c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844f821) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x1622bc56891)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13224444809) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xda1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x111195) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e8ec)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x1aa1742a815) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x16e2cc51833)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15587a)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1b235464859)) (.fork (leaf 0x20220438841) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa25449815) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x1ca2b452825) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x176ee62a2)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b21642a819) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x104a07) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d81d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc59837)) (.fork (leaf 0xce19431843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b7)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19623445883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x19222424809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca592)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xb215422815) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee19c31847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762dc598a3)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x102139) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x154878)) (leaf 0x1de2fc5788f)) (.fork (leaf 0xf617c2d853) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043e879) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1422744681d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1736df2a0)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642a849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21c434867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x10218428821) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a224447889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc39833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1822844e821) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742d81d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ca1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f86e)) (leaf 0x1da2c45682d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822844f891) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x185703604)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x152874)) (leaf 0x1de2c45788f)) (.fork (leaf 0x108159) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2dc598a7)) (.fork (leaf 0xd619431823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d2394718a5)) (.fork (leaf 0x16625449883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1662ac51883) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2bf)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15626c45883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10d1c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10113f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b635c69853)) (.fork (leaf 0x104177) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda1341680d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c9590)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa15429815) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e434859) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17def42a6)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f879) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422744a81d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x16e2cc4b837)) (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2644a893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 52 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 58 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1508f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642a819) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f61ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842c851) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1cc31853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1622bc56831)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x19224444809) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1a432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e2644b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x1622a452889) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16c6d129c)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b633c6588b)) (.fork (leaf 0x10116f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x184f022aa)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b23544c859)) (.fork (leaf 0x12622c41803) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c631461883)) (.fork (leaf 0xe21b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1d432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c234467891)) (.fork (leaf 0xf21d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe214426849) (leaf 0x79072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1776e72a2)) (leaf 0x1de2fc588af)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xe61ac32863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bb)) (leaf 0x1e22c456891)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb594)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xea1642a815) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1816fb2a8)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xf617c2d84b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043c861) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2844e81d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x16e29c4b837)) (.fork (leaf 0xea1b432863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2744a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x151872)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf21642a819) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768b1)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1722dc59897)) (.fork (leaf 0xd619c32863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x110a1f)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1622bc48831)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f636c4d85b)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x19e324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16f6d729e)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ea2e45a895)) (.fork (leaf 0x10aa13) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c48821) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1568fc)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea1b434865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a6ed2a4)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3785f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2dc59837)) (.fork (leaf 0xe619431823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da39471865)) (.fork (leaf 0x16625c49883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023c460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1962ac45883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd219c31847) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b875) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107e5ce8bb68837225444881f487ff201458243ef93fa07d21f0c92d040a0aba1efc4f7187e13e21eecbd703fe0f721a4c34917a50f762e785be87af281444a87190d890f5650181f4879f2f441de8c4107710ef61de8bd0879b223c5eb43b3845e182a1d8c6f917a90ebe17582b6815b2f5437c80ac875b0d741ab81f0874b13cc27d80b30a4207da1d1ca29038628ba1d0cb8d11a50e7e11288870f8a1ef21cecb7116a90e1e161820505650dee0fc82b686f30adc61882b086ef2f2c04a82c301bd0dd65ea8a2f172212c42e143618ec62f2a1a9c4c106a317c42db434f950a2a3c5f1434794720d1a1a6c47308ba0d2e1f883f303e10d260e48a1b068f28f410b43458ece2f2a1a1c109021607da18fcb8d17a907265e98a170392286a18ec3e907ca07c218cc3ef07da07c218bc3c3079207da18ad06d20f90a261448ebe86270a2475e431185123aea186c2891d710c2e1448eb6846b08d46ec4309846a375a183c2351ba90c1611a8dd2860308d46e8424f849e372a17fc24f1b910bf61278dc685f7093c6e242f9849e370a128c2511b590b8e1288daa85b309446d442cf84a2369a163c2511b490ad60058d9c84c309846a542a984c23522153c2611a8d0a961308d4482eb05d4695425384a6346a150c2531a31095e12b8d0c8477095c685423799fa08dc11d8cee853b08dc675429b978a1b820b5cbc702d502b65e380ac85332dc436d88a8852f27945ea428f8e522e9c488428d90be1f2c416428b8f361e745f142899d66000475a4277956a2adc0fa4275979e0e34023839484cf20b4632882a84b3348c692809b8dba026c5e942519b4208946d1424f9b7e1f746e0424b9b5e305c6d842399bb61ff46ee42359b9a08a46e742339b1a362c6b08c0f1ac5002e6a7800b049a09846c382331a76352c6ad800b04c205d46c382331b1235bc6b88d611ac6355c6a482671a7108ce6bc8d31181a34ca005c27504ee09846a6824d1a7e096469782531a42094411a82390496093c119800b20f641e4658400b801632fa119c2331999093e1278cd68497092c6724239847233d211ac2351a0909461288d1284ef353c6af427584c209340ba8d731aea35846b18d4f1ab6352c69e82679a56348c6038d24846f08dc66c821f19b508de11b8cdc84c335041138d42849b05d412c8d2c82eb0984133824d047608dc67f8d0119f233b46778ce919ba05d466d426784ae343a130c2531a39096612c825704a2344212cc2531a3d095e68380031a11094e68a82231a2d094611a824d1a0508d611c823519e508e6125823919c5092e127824b19a9093e127825120f241dc6574251801632f2127c2331995093611a823b19e108d611c823519c108e6125823919a5092e125824d20ee41d4656424d801632ea125c233199108ee11a823719bd08d611c823519a108e611c823b20ea41cc655423b801632e211cc233198d08de11a8ccf046e08e4838906f194d08e60058cb4846f08cc6614235846a08dc8399071195108de0058cb6846b3314119cbc71981002e5e18cb280130024631800a84630024630800a845f002462f800a845b002462e800a8457002462a800a800f002461c800a800b00145f98006845300145f88006844f00145f78006800700145f68006800300045f58002844b00045f48002844700045f38002843f00045f28002842f2f245e28bde83ef2f1c5e18bdc83eb2f145e48bda83e32f0c5e38bd883df002c5e0800883cf002c5df800883af002c5de800883a3002c5dd8008839f2ca400541c99312001a0e1c983000d07064bf8006837f257400141b992ae000a0dac7f1000d06c63f28006835f1bfc00341ad8df6001a0cfc6c10005066635f8002832b1af4001418f8d72000a0c0c6b1000d05fe356800682fb1a9c003417b8cfe000a0bcc675000505de339800282eb19bc0014173800e19b40024171800e19ac0024163800e19a4002415b800e199c0024141800e1994002413f800e198c002413d80061984000413b8006197c00041398006197400041378006196c00041358006196400041338006195c00041318012194c005412f80121944005412d80121934005412b8012192c00541258012192400541198012191c00541178c7a002207bc635001103d6302800881e7180c00440f186a20012076c34f000903a61a4800481cf0d1400240cf86860012066c3190001031618a800081870c4c00040c18622000205fc30d001102f6183800881770c1400440b98302001205bc17f000902d60be8004816705ec00240b182f20012055c177000902a60ba8004813f05cc002409d82e2001204cc13d0001020e09d800080ff04e4000407d826e000203dc0c5000901e6061800480ef03040024073817e0012038c0bd000901be05d800480db02e4002406b816e0012034c0b50009019e059800480cb01fc000406380fa0002030c07b0001017e03b800080af01cc002404d80e20012023c06f0009011603480048087019c002403980ca0012016c063000900ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x188475042cf8be63aba152c311054a188474f42a58be63ab2150c30d0542188474e42a18be63aaa14ec29d060e095c6db82fc853b08e46f1425984b20c1417d82cf1b69096611c8de084770a942de8259054208ec14e85fe8d171a2c0208bca88eb3e8c23a8fa0893312645e843bb8b9e17942f083ba8a9b088c053854c8d2b0b040ab82448d23088c36586c48d03088c36986c48c1b2dbc5ba8b710c1a13ea0a1c225096a05340a145a790c6169a040c223014e02022cdc21f0b350f7e29183de8637000419284b30635107e112819702ca050a004c009083d19fe111843e87af088c1eb45bf85860dea1a9c35317ad0d165e5876118da0d122ddc2af18420aca24ecbd70b7e314c2dd43a3893a040a113c3a317a9031e11380c68cfb16fc5eb45b78b6e2f5a003c00712a5106620c8bd28c6f00044b04231846218da06fc0df179519ee3af8bca8cf31d845e54677943a2f4a33aca2b17a919ce5198bd48ce328645e9416b8fba05aa337c001063519b650d8bd28cd7000c35b44ad844a050a20bc41717a5107620e8bd2884310845e9422b845612b2334c2230101036e06d8bca81bb03745e540e181c22f2a1c6c38d179d167e10f802e87170e2c5e74355800a0d520c1c229030508b6116859e80eb000c03a4667844a1ef2187c007061d0ede1db8bd0872b0e545e7439387262f3a1c7c38f179d19961188bb4877f0efc5e843b5876a2f42331ca2f17a919865148bd48cbf2d5c5eb465d96b62f5a32dc009176d19665a98bd68caf2d745eb464596b22f5a2dccb5517ad14b62dc8bd68a4f088c36242d980121912153c5270a5a2f82020c041179d095e16c82a71b2a36346c58657054e36541198d8b1b1a365c3c98d791afa359c6a782568caf2f2c08842a7854e195c32c82a71a9e095c6b48d51054a16f412c82a1047617fc14e8ce717f233a232cc2a71ac6359c6a782568caf35846b38d4f04ad195617382b88ca73de426b8f7a8ca338344338e0e897712ec0f8464f809a07da2ffc5ff19f510d621a90408c9b10d481f42a7854e360a12cc2591a4d16f62de8d348c970d645e845ad840616b2324d01b0b224072323c2431832091a321c58b0af62f82320cf2707963ca22d6c22307d216b231fce5d11d2397a31ecf79147e3dea31dcbcf071a03a41c74639863a11bc2314635927e1a4c42d41f390de07cc10b862b800a07da310ce9905e23a5a30ece6b1cba30cc72f439187222f3a30acbcf072a2fdc1c8460d865e2f4a305c625057118262308c4508b5181e5e88359091e161a302c32f0bc213ca301ca3b146e2f8a1a8c35117ad1806195852109ed038e5e580e317ee037a1ddcb5913ca2f4a15ac6f707410946400880703e9086e10d821903e1093e2168a3f17a509361dd8bd08497087c34042359022202c0fa417593de27ac0fa400b8496180411a824f04a636f4128800b1a9e05d46ab82b5046635aa005c2b5046609346b78d850016367a300c2391bcd092e6fc8df70c02092c6f4460184a636e417f830905c708e46f2425385c618041538d8504a609346b846019b360a9c6c08d791b3236346088d8a854f094c6b68d4f04af08dc6a94253846e05d46ac4237854e1804301825304ae17fc11b460384b234a2300c5bd1a6d17fe67b805d19f117ce75280071d4d17be76f80051dc1177e5e78eed06ce3bba24acfad092a3eba2e8d01109fa404a21ac435207a174481d4435886a2f5a154d05d0462417a130d0650012419a126c1751aba09842de824d1a7505d615485df04b205d22efc5bd1a71096669182591796025c69245d997a23b4c1a08ed0850f39741438e5e8b832f5c20d83d516a516f669883b11a6516be6c58d8d0f521e9410b45ad811a02022d5cbd716b62d74501841a8b4f1a2441745a380020d7c192831a8b3b1b54454459b8e221a1c340452b8e1e1c440fa43e39fe614ac7fa43d987c60f640fb459797ae2d4c64c8b5a8b2b01ec03982408b272bfc6418b068b1b16f45eb458797a20c5c0fb804f079d15fe5568aaf03e915f62398bce8adf1e3410b4561891e117a13ac1fb03fa07c2078cbcf072a09d427d84f301e202cc0fb45598c52117a2a9c5590ac22f822a8c7651795153e48e80de8a9b07f40404547896613d42a2c5210a4607da29fcbd31436323c50e409f813e02e428b4537862e0e3a299ca1717a509be13781f68a4b2c54197838c8a27025406d450f8482300c12244fd8ade2f3a1efc15307bd13a6291815309f10de6175818706f1017602e8bd089c33d345048f4e89bb1eac3d68be287ab28141ea44db97a2123c1e74435a07640f421a8b7317a5135e5278a49042d13562f08418806300c45e744d3945a2f521dcc3b917a113367098e2884e739741398e5e898b28cc6378a2c896f287c5e944ab946631c451844a98bae0912253c2eb0209129641d88411051128e812822d204d128661782ae893f0bcc08243e1923a0f8224ecc0b01fd126e5ab8c8d16b9124622f8c4f08b5120e7a58f5e88f73ee41158fba88a3411c228446585d603fa117c22f20a11146117904e87bb12c41ee4449856230ac156444197a2160c1dd443f8e1e1b121eecbd70be20f7221ecb03194a2c0221dc86110ca2f8a21bc22d086d10e67f985251fe910de2ab851d0aee167a21ad03b0bc640f2117d04b045e41321f7c9ff07dd) (ReplayFast.packedGroup 6 0x167a3ffc7270d32092a088cd8d0222362a3f9c7230e4e07d2019c05500651fc65d18aab16bd1fbe5eb89f70fd900ce019859e8fdb2f5c5c6865e8fd72f4c19886db0a651fa663684b6809300c4024859e8b0b16142aa467f8de219fa3f3c19d0fcb0bac22447e389fa094421e47e1864e1f7e19e866e89031f7c2408bce8fbf2a0c5e94797806e167a3cac7970f2a2f8a3eac85f0fb2216a3e9c5f10b851f0e42f82168f83218442a47bf97aa2e3437b86608f7b10e47fd47bb8bba08c23dccfe71ff11ede72e88f11cbd09662b482588f6b1cc42ea83b284b3176c11842379eae3db47c14233846e08cc12c47b386ca0d7c3bf47b18552010411d47af9e621eb67828f1a85331f2c493829883c338340f08e0e8f571d9c41444c5898a2f523d2c5f70be2197a3d1c515188214623d0cfd71fcd0cce1988bc306651e7e047827b0c8d1d963b2882a8f3b0b8c184479b9c6a38f23ccc157047d1e3e2e785c28ee709443b947879cba23cc72f478585be0bbc398478386e20dac0f84781841e08440f8477f8402080c0f8477d800207c23bdcec106623b0a398c51f0e611dde16682bf17c11dce3df86668cbf1914652865e8edf199c0fa476d85d603f23b5cf5b0ed33dc47c3418980b2062219fc33f0cdd1d9e5868b1317c51d9663b88288ec73f6c3b0cfeb1ff51d7e12781f68ebb1be42de822f0d620b8c22883088e6314745f0437985920de2181c3030e611d6e472821685db0bb45f0446188c2312422e47578fea1fe40fa47519c7a39423a7c6cd0a4d1d361568c1f05651d2e3ec88e311b51d2637985268e8f15e42aa4745857e0b6c1594743923a1cf23a0c2e701f91ade10986b68e7f246439ec7f712211cee40187ff03e91cce25a84b303e1132e55c84cb17ad1c460a5816509591c3e1c78c3d07251c365e586d70f160d82385c9190e13201448845e38bc6173432244bb81362f2a25cc4b90975144e5e582d10a251c1e0ab856d065e181462b84f0831300cc0c4859e8e0b2f2c168808901b51c0e5e780370dc51c06193866e8dff132426381f08dfb07740ef81f68df7025420c46e3979e0cbc2b6838c8d6f0b94164818705711ab65eb8b6d155616e20d0c0350342167a355c7210a4d1aa65588ab303e9082e105814b047d1a9e5e78a7b09022f4a198c331179d0f2e1e58bce8d4b3f547f4430d9f923e9418646a39ea63dba350cf531ed11a7e7968f428d3b3c0478b45f39e023c722efc5f30bbd1a6e7318e768d2f398c73e463386023932318ce391c99188671c8e5285f30be471441f383e638122fdcded1c0917be0f98dfe8bb337b46ff430b85f61ab47c942fb85421aac7c042a185421aa47b542a185421a9c7aa42a185421a947a242a18542188479742a1854217bc78c42a18bb20a8417d830b1d9117662ec8f028543174415086a31d1d17462cc86a11cf116662ba869f1cc915d6180869d1c9d0c06180869b1c750c0617c86971c550be611c83011c2908e60f982f91c0107ce16382391bdd00be007800d043e01541d6802e83db21b40f681f2887f27fc366822311121bcc21f430397261b8a0b7c30302dd0cd62cc8334894718cc2fd416d8c6605b218ac6310ae908de11b86b684b308dc6be82590ba2364a163c237058e0c546bf4435894610d2357c6af08691ace25186b28df31abc35946ed9fde4002375cff11ffd1ba67f78ffe8dcb3f3c7f046e19f9e3f7a36fcf9d06251b767bb8f8c8db33dd47c646d59eee3e2a369cf751f151b2e7a58f608d933c8c79c46c79e4a3cea362c3071e190a2674182888d873a1414446c19cb639ba35fce591cdd1af672d8e708d7738c4722400b8016388235cc00b1c3d1ade6be82c6846f1adc11b8d548d6f35446b44261a0aa0982184d05304c10bfe82a905885c7414c82c425384a6382214ec2531c0d002e129800b1c15095e14e8df084a71adc171830905fe095c1298dba8d6f0a746fa46b5853a37ca130d05704c108be824822e886b40e421a46b3a06e10d2326d0350c991ac6819864c8947403c25146afa01a128a2ffd00b0bfd16f680485fe892b40142de43139f560c4a188cfa9062111ee7d3847b092a3eca23dc47b1f7d1ab67be86ab9ece1aa67a886a79e821a9679586219e2a17be2ec8efe860f3b3c18343059d9a0c1217ececb05f9177e76382fa8bb30c2c2ef85ef1d8a176476a45ef8bde3b8a2efc5df1de10a2674a8288859f3a4c16742a59d220a922f9ce8d05410c2e351830b0be63a2c3108e9a8be717cc75446a39cea1a86730869f9c961a7671b869b9c4e1a5e70883019bfa0be611c8dea858f364412c42398ba208e418082f91b66363c16342398472377a2e8cd7b062b35446b2423b99d208ea154cce70475098618a82610552418a130c26120d50c5618a85d1055241822e8c26120d1128e25190230ba24062251c4a3205917fe2ff90210ba2405a2ffc4a3205516f62de901f0ba240522dec4a320510c4e18984951f6d0c4e23d8fc286230c4424a8fb4862311ec7e0430d861a12547d8430d88f63ef2183c307061a176476e430d8bde3baa183c5df1df10c1618283070bb23b6a183c5ef1dd10c162ef8ef685fb0bf418285d91db10c162f78ee685fb177c77a42fb85f60bf42ec8ed685fb17bc77242fb8bbe3bca144c28905f6188475142fb8be63ac2167c313059e))) (q (ReplayFast.packedGroup 6 0xff4014898300fe0a4a2d6c6ff0fbd113e4be8bd6852711743d98bce80ff081c5ea8c310c5e0a4c14f8bd712fa08f44f28b8d12ea01fc32c86730dea1bdc2d684cb04ee0d04080821f089e1c040f8498397a20ff403c806d00f601cc2198411081200a45ea897f07fa10cc2088bd50dee25d44b9498195562db432b497f80da01e42478461020218941488bd712ae25f64f28b7112f321fc3f6497597aa27945c6866292db27944be47c98d160e3232fc9e517ad168e3e4866686eb208c1ca41958cbe2f5a014c96d12fe25b4014896d0c4a0dd44bc8bd513c2065438e8376832b168c0ca8b8d0cc5168e5d18bd513c209dc4bb4375840a25d2014cbcb0e321c5438e820517aa2784312837518e219cc5ea83410b461894014848f17a125fe5eb8bd513c22e3433181950dee2604103887f0cd209041bb871d083600045e8848f029e25fc0f8498197ae2e345d1859704ee1c741bb497f80aa040a4bec27712ed168e33489e10c4a25f425e8ba304ee25dc120814f03e2168c5e7497d8a5a19a425e497b89ea13ec0ac84fd104d25e6102897892ef2dc44bb49798586090a4bbc87f11f125d62968c5b0b1925b64b68a7910d62f3a4b6cbd513c229c45d18bd70c5e08144b644bd897a12fc0f8497392da18945eb44a780a6129a014c1030052119a4b7c48f08cd25b65eb852d18b616324b5c2e7091e04024b1c57f0b2511d623a86e0929f253c5ea863d17a525860808bfd0209257e033806b048525765e5808f01c5256e7c1895991763e5423d446580b611924abc07300f6090a4aac0c303e101de03780770485254e5e5836118ca15423e1c8630f852546446888b03e9253e7bc84331ef525366c68d8b0229252e037894a8ccb2dec332494b80ee09024a4ca7914e1251e45787e4928311b45e9493d91b231ec46b49378a4605843d149358e321b3443e891686cf06340c881f082530d9c5e741238e62048c094854481db03b40fb49338a8a01c611f8071048924be724863f1ca2399a124c5e1012a09223d8cbcb1ac61ec23b1c5bd0c361d8a494c03901b9077e0ef81c48013252c004426f84da09ba2e1c3e70ba6170a42cc85f0fb22162301cb1d1646180a491cbd70be207fc24e492193ea27e40fa491793f21bd429343ed87da244e19183570fbd243e0d2800d06d200d448742a7821a043c15383428c3b39b430e8e491ca1243e2cf81f08ff31fe4486c6870495242e3db8787042d14c62988be0920f1fe42cd48f591ea0eca29bcbcf0aba14da20ecb710839241630d8fda9207059c3d149018dae085a47fc72d0e5607d247ec3b10cc123ee44788f9971a2d7a47bc6cf12ce07d220ecbd308fe025420e44bb809e0e8a04bc097097523d651f8bd48a6f2f3c1ad853691e7013c08148ef80760382476c14f047d23ae5e7832f01e123a6168823e87a70f4c5f0438f80760e3a473c03b03ed01a607f806901f9238623783eb08c1234639187488bef2f5c2fb8bd513ee19123e0c0db00de03723a3c9370f81155e2ab87468adf1e2c2b748cf979e0cbc2ae838c816308fc0588242919b2f3c1948394919704340878be09193051c461c15d095920563e88b11104d1fa649f873e8fa701dc037823c86830d045e847b1858e04423aec5cf0fa51b7e5e98b710fd519c65e987e90ce117be3248dfb17961ec46b185ef0ca21332154c2a90eb91abe15486ae88eb11d436f430d902a11d418644958552125223dc47508f51ad632486b48bbf1dec2ef42fd8ef60bf22ccc6490476166473e43058ef60c12362c77b0d890a76324829c84af192412b41f3847619240f942538c92094a319c649047618ca2bac649047615d2150c23b0ef6192415048c1847619242f745d18c9208ec2e848bd847619242cc8e7685f3192411d82f88473192411d8238858f192411d82c68467192411d82328603192411d83011ca51aee00586ba8df30aa437c4435855210d2359c2a90d6517fe15485fe8b7b0aa42de46e5902a1b92370c8150dc10c4623a8310862711d47cf8312917720547e5461b902a3f322c0c7170e3607d217ac5f50b02124c17a861b05b122e638b871b04ed22de0b384ac916b0b9c2df48b38a8613f421e48939236224a457c197033607c2455c1f70a8a0cac27a48a3834606940f848738b4e1a2443188729137208c1158be0912724fc407891090ef27c44f981f490eb20bc439cc79105121c65e58473006a036a437cbcf006a1c3a436ce5d050a397a435cbcb0586038a434c3410ce521765e783c900760e4a429c35f06ca07c2426cbd3012a178420b484b97ae223c5c68658908f0b0c2dd47939b1a1e4c6c548458d5207d44b38ad690831a1c4938826907b0b9c15948378476192411c86510999208e1e283c717c1105618b833b077d026e1988415013614ca346c095012e14ca070cbcb01ba300c07046858d1a1a141254513979600fc23f851290373c4c5e88f351e6e20663208f1b1df63c1240bcf311e66190477d869c901708bc35884511015202646a8c8511a51ae616186250b75002e32486b9102e37ec0f088090015205e14e800a83c307846f448159f8a132c7e346499b5e05646d842a98c922f4211dc23b0d160aa223ac475179d20362408bca9017416c130480984ae094a403c7230de2149a401c191006520060c9804b8b061552018c04b0062) (q (ReplayFast.packedGroup 6 0x28847174a53944238b2528ca231e91293e2f285cf0b712936247845a86eb26641ba475b91c61d6a01bc037005d292e0a684ac9493055c2e784f2948f2ea438f891090172894359880a948b09cc7244a439cd238d43184a419622201457f4a3b84fa2f8251bc04104951a5e34b82a4946b225c55b870c946713f457f4a3198860e2a517cb1d160128b60a789d0945724ec43c870a81db01e402680ec94530c5c2fd415d816a091a0a2c15d028a12b2513cbcf0ada0e2a512d04311a24112511cf3d14463cf45ea89e91e7d288e5e983eb1e7d187672b861c850b0a1414081f68cdb2f4c4f08a790cd9288671182071c49287e5eb85cd07ce14b222ec47308b913de27d8c1909ed1ec61378646858f353c50e87b11ac20b1a50ec473140d286e04786468ec73e1c3b14a19920a3faa1cbc47f072d1a6e34d85de8a6f2f3c0fb803b0a6d0b2e1658258942f0d6c4118be10af20efa1cbc03b072d2856173874c941f065c0cd834a9413123c22f4a07891e118a11ccd4f1af2044411c467597aa134c64d8674924307d4490863694070fd422d4941933627dc4f2894108c528066a782c70f61220e45d8f1e8ec71c043b148819102220c0fa427b862e09ec411479382aa0902163c2c704661e4c6bc48f7960a3254581467197a619c447b853e93fb18944cb49fb8dfe107a4fac48708d6117a4f8c32b0c02306427d4115821204544a9499988d226624f5c1f7065a0e921eccf2707b23ca24f1c2a51cce39ea3bdc2050c4a0aba324c9591fad0dee160837a88f7278c32c42fb83f20ada0b3c14d09e501ce20c80730841050e0b3814284771b9423d86490ef608ec17d8f96854b1b9415243078dca0c1a2efc6e50bbd0b3e37282ce8d871b9436142898dca0a224f1cc870cad277e23f8bd2897312e42ae855493bb014c2cf48f993ee23e21cecbd713da0e723b6c05b0ed9276e0ab82c10efe023411f49d997ae2e9c4fb865893af1c4c48d891093ab055429184f893a718f47b2479b9cd6187431f879a93a3178411f49cf8e6e1cd443a49cd8b9608c20d6cbd5147a06b4331491f922a247c5f1490192022f4a4e5c86110ca0d3a4e4cba70fd322143f449c7811e03924e2c0a90a35270e05984fa920324041a4496997a628e44b449c190be20aa354c13502721fd43e387db0d5126fe138826b17c126f600b801106950296052896091132f441df8bfd0499221e443888903e926ee5e8858f00b60ed24dccbcb058626de5e5810912b926d62c8853d16091c365eb899b0cb115465e5855118ca1c324c9cbd715562e8c4c940cb891e01542cf80cb01fd1b9674482d71d0d094e37282530ede380a129c2531c351dbe7068e0f184e37ea354c6a90edd26ce11f89b1985208f219cc3390cdd26be48c8814935b1c8439281f492bf2f4402d848f0769149e367852692af2f543308c970ce901de03b895712be031a4d5cb0719022bf24d4c629033a0ae24d3c21b097a12b2250c4a105611c265d2893b0e261c224d2c7131221268e7c18f850c7a3d9435049a190be1f34416499b94022f524b4c9690ce126662388be0932f0b0c157478b82aa13c22a8cbcb0dae1e2c2a84995848a3024123499393da1b024c8ce5d0502397a4c7c99d133e106a360cb6d12591af636086bd1cba397c72a8c331c9126364cf8afe930f0b0c4c2c205057125de109883c926717945b68922925b2f5c2dc8c8b0cad1b86390872504ed186e0a7841e86270c4c30d42fd86261b82152c2a505f90a7614e8e1a8dcb094c70e461b8c361b92186c61b1fb90c2e23d8f7f1f2d0c1e186877b047619241854305860a1dec1838f0e920f0c1478548bb860a3c2223dc47b11750c467cd831091a32e445ea45918b222f4216bc2d7125a2f2a422cb6d1089168e2bf85a28b5b00542d6489389be138c49947e385861dfc15947e18e26224a388c55d0fc51c3e1b583e50fc11bee4f289768d6f2f4c2f086fa80132c8c004441d8bca10722fbc5f10bed0da631286b6830b061438841a186d20682261cbcb08de0dda1b6c36d09850fb626383ec8a631a64483447d93f223421f1cff31fea0f8c298425988fa09622fdc70f179d0a6e04b829a88231ad42fd43d78d9e1bd41eb4409814a0402014c3fd00f201b42048bd5005212644c38411053e04045488bd108c60dac1b8877e8823261c0148bd508121044039807b00da01e41fe84990cd22634121829102022a445e88463130a1e0a4c6c625089d261e20483fd130d262e44488871313267c4ce81f4930f2f444b78359179d26160a78240930715a42b28be092ff2e3432245fd910a16e20b7c16f0bf925f65b68bd692e71c7c3d9c939111e1d0a255c4ab17a9130e26187de8e033e64188440d83360cfe02c859e80ff0b1415d8be0805300a45ea840d08121044219807300f601b403c83fd0f6627844cf899d12e62f444ce899f13422f544f0807f0e0231c437a867303ea0894334897d00aa07c4258833e92fb01fc5ea8bd10e021bdc247810292e72f5c5c6897508361bd414947b387fa01e4036807b00e610cc2088409005201fc09487b30c4a11723d9cbd517ae25d437b897f17a11c064ba89728b4707d411a87db10f6168a03fcbd5040e08145eb89e5171a25d437a8293025201fc22e429397ae32544cf82770cb100a62048411086601cc03d806d00f2) (ReplayFast.packedGroup 6 0x1edc2d74b53920e3c7a3b5cf350ed523767c283108e971f64471874a8daf31c446e46778dae19da26ecd8d09ba362a454c8790eb622a232ac2c10ca90c262f28b6d0a590b8e17183088e972374638874a925f24bc5664b5198b614b25a7c35912dd2c7e1648187163d2d3611985d896973c7c5a4cf3514a52d1e1f883f316290d461a58350966f029c33440db807e11cc06d4a438ba60254121469f8bce1a7a4ebc87913ad14ee0c3853a8c4338d471e862114852c867b98f86924712c42e789228bbf38d42ba869b148a177a563c5e70b8e127213dc27b04f2208a550c0970a7d2a060b1813f1201149e38b85269477397472f82871475294602a89fd862e0f3a3b0c4b10ec107b60f68e0c8fe32e343f848f99746263c47c49a78d2621523efc3f10fbd032e1b880ca8cff005c00989a6827704ec099867e93f7086400989fa93b7005400689da8e132474384490f840a27f2354c13d11221aa230dc4b50402186a361c011001e243a182c6c306090a2614483048d8b1b0c36242ff85121b12117c22f05fd0b8e11782e28d9729443654a5594a23d72529ca511eb50a7614e8a5484a7094c52a42cf9d020b3a51ace1914a5285e50b8bd092f72c844bd454f85ae153a4f7cb3717ad27265508bca8da328d45eb45ad8e5227222c2c0110b59062e257818b0abe16122b8c9ef0da10b4e2b882d2936b13f44da470f89661c3a01bc191006d1d8e7b887628203232c08044bb821612ea45ec089047d020604480808cdf3e1c7b18f70866f0cdc337454d811a1532050c0a1158d199654086648bbf22f42ef4b4586b211cc50e8c53141114e629c8ff2968724e443c89109683399c34b4b3f87ce2ca22cccf631ed90a962cc82a485f70b0417d4a3d8e321c740fa4a1597a20c5c0fb833707791e660fc8a148757173c3cc43a987520eac07e4677947a19da59ec4cd0c412ce61ac8560966f2e645b4865684271894109479d8b7a12543ce4a7394f21c5453942138426285259ac1291312118a3b5ca510ed61c0252bcf3314ad17f65eb82770bf92cce2a287a29663132c25885fc965f0d9c32a4b2d8e56262254ac80f15292cae31f8e66965311b42314b2780ba092a56ccf6d0f5f1ebc56c411b9b1a046c6c54b25933e26742d14b2189f6305427a4b1f85d60ae258dc3b106860402562cd8b023a2b122fecbd7174a17f258bc62f0c4a16e45b88bd6962b0d9c15742f385e603f211bc23712b12c4e1868fea857b0af415c467b9dfa2f3c5e88f130c82070a0bfc17f0cf50de650083791ac12c3e78d86e686f70b9c1bd4b0d85be1dfc15c4b0789fa10f2581c5d70a3e13d2521ca4304e6399a019ca0100663582093c12702452bee1b8880295ef13f427b4af39cfe0b3a307c627040a0aba169c60f08e20b4a578ce1714a52b9e5808ca115f929ae0c68142919b0f0c46645098efe29aa280c5090a0213da360cbd715561b02403c4571f1d07b60f68e0e8da31b444034ae583d2208a373cf3114ad1a46373869095c71764266420d841208340f8480790fa201a1aac3c306a914e629c8ff495a3133471f4acf95a22b3c2994ae183f21a5256ec4cd0c61193624a84518c9a114256dcf3115b3295c7ab4817902e295a56bc285000a242a521ce3f1485202e48290311015290e724892f1ca2290a56acb6d16bd2b3673d82a4959707dc18b83549593133471f8e50958f0214334480b9fd63fec2de880a958b047c5f04a4994922f3a561c5dd17c12afe0fc85d704e21a523ddcbcf06ea26643dd4375979e0d641ba42d385a62732546c7af14ad29261ca8bfb072512f62e781570ada12f427945d18ba2177a3b0c56d14910aa637489050ec20aa229dc2c1040a2a3229cc5390a7607da3bdc2c10ef5068602981a0957b00d40174abb8c823bea55cc47704611a7e2e3867c83871a7434f41c18386070425b4ab390f621f40fa4ab1979e11cc1c6439d97460e722fecbd716e217f205dc2ad01760aba554cc7b10a92a9e13b85968fd3169427947ab974a1fa233fc41b0cfd10ee21d87aa895b053c2564aa585ce0ab2551cb6303292a86344878d06891c2644787088ccf1f6c3334a9f8ff62c444d04a9d88da23aa54cc85f0f9620ba54bc58317a1149e4468526952b2ea449c891094fb218c344882886c337ec53e417f82fe0d82549c207111e0b041574489891211a422f47af9e262f445e78efd0c821eba2dbc21b0b6d149e37a8526951b0bac3054a7d918229f2545c3470dae14fa543c48114f2117a541c2db057129fe2ff880a8f3b10d4326879c94fb194426648179e262f447838f1b102d29ee367867e94ef25a44804a7592ce14ca142ce5d050a397a539c989152229c2535c14b095928960b081829447055c41b479d845e11443ce46b18d6211422f4cbd70b8a17a433e4a218b8a17245f048378bca2db4279423b944628846a7823a860f288c6a78a21060d17be6a78a210bdd1b965108d4f106d0aa651282a88d3f288c34f45999a9e28842cc46cb94461b2a241ca23090507ce6a781f28c67353c51086328aeb353c51085748543288c5108d4f0dca0a82460cd4f118117466a78a210ba122f66a78a2111790be66a78a2105f108ce6a78232899b288426643019442353c18046bb94421aea005ca21001638c4723422f944a08ba228ca2508a1295e5118f4694ab)))) (q (q (ReplayFast.packedGroup 6 0x1ae2166c7c10c9e17ea118c2cd046116e655585b88ecb1fec3e187649487194c001875e85630bc449c82b08433086452548f1842e1d6c478820514852d1e04a8bf2961b0ec440445b996de16e20c5c62903160d8c5e74ad58bca17344bf445d84ee2f5a0cec363033907161b1845c82a707740a981c4958f17c42588936882b10540fb45b3840e16ca540c2c30efe0ada2d9c5b30cb129ce34b8c23116926165c689848b1b2f5c5a8858c930b27945558ad48e771cec41348cf8582261229acbcf06c6233a1d9c2710a6a0eca024c04903e115be5e58a790d9e15ba502c9d5187a184a4f4c5910b0626aa1ddc5cf07762f5a14ec29d1c1a094c12b8de9184a383a0d3c7fd034d17e65ea8bd7171a17e21fbcbd317aa27a41fb457389fa15ca4f3cb5705490f4e1ac83d28cab07e432a477393c229ca3aec2bb161907fe0ff875c860304e43b942f985f20c0219fc011067d23f617c88fc8f9f05cc3e749d798a62d1a3f8c9f70fe11f8644287e085ab1c4c16a420984122f5a06dc0db179524ee38f89b68d3f1a7c5eb46778cee2f4a3efc8790fbd248e49d89d68daf2b1c5eb417182e22a0233fc00f0cfd08562648215116d16e65eb865d193a16e224dc49b17ad0c6e1ab831a8ccb1b5c46d418986e206220fec92b0cc902060fe8080898f248c5eb436b898e0daa293c9e70a4d27ee00789fa8ebf1d7c7bc4703979e11b438143bf940a1d3a022c3bf008a0ed2606c1570ada18125e2c91d1341049e0938bd293472f145eb431193460c425ffc2290ca52f8e3e6826696f72ddc5bd8be2877b2f441de8bff077d302e16b891d05651f865d287e096cf123c5b34a7f9ff240bc53f4c098a36307428b475f9ef6253c3af47c9923a1f24413440f97a60cbc35b440b8122151427b412786461062091c40b081e13ea090c123024e04842a24815924e2052603c89105e20b9c3ed83a08faf123c02d80688abf12bc314836f0abd1dce3eb8772980b0b9c3c082ac93530b0c4d44327864e13d22e9cbd30ba60f9c20c4c0388de281a5fccbf917ad2f965e8858f00b62f944dd4c0190e207c25fecaab14812fee48e87f710e526863fb89a097f325fc651884a86370cf418d4bf79ee61b7423a86e90df208bc35885bd1ff63fac48287010b323e225fac5e50ba61972571c65115e127166fd8de90ca22b8a288c9c50a212fce10285d30161240e2f889028f6f2d6c3db869a97e32f442c1833d07691d0e3a181f697df07dc19583a497db2f2c01d810b01b923f61808acc820b23f40824beb9f0a25625f4c1f7062e0cec44440f180e603c203bc2d104de01dc0a8850e97cf052c13d824497cb310c1db4bdf83e20eb419fc8af067d2f7671e8e570f352f6e197842296cf07c402a806896571514512c1f704de2892032c06508b501be06d806f16cd0c0650086b51c062bc471f830116560a925ecc46f12dd2f365888afe8a5b2f5c2e784b10a592f26247876c8ed73fec45d876b1fd52d5e2ba8b5685e7029c1794bc7811223a2406cd790222230223cc4791019198e5ea8a910cc5233e5e7846d119d2f1644786589787080c4234a458c2e187c5f0480187ce1c3234bc2c303f220f2310cd63179635e408885de854b280435a8e0315e2176426686211c6a15d41528a450d2d158e2b188008abf157c4004bc18032006c00e8606977f0d04288458986de16223a1c5450676146a309c1550a4613d22c4cbcf0aba1624257819c8ab72de403b42d5927e1d0a130c55b0c260b5413048e982ae23a25dec15504792eee2f28b789387053c0f8409d815213d4055809d03b502de4e184f2815302dc05481da81cf0ee407383b496fb0d2c5be4bb98e5228aa5dbcbd7171a195a4d2c93b111e26922b7c56f12a52ed64cd89ed140d2c6624186d28ccb2c643324bb3878e18521e9c473069625ba13dc3c3079209ea1e8c2f705b10f0619d83c3078109f672e8e5f050e0a1413e83d107a520b648c87d110590bb616e82ec84f709fc13d4bb1850a1a6a5cbc159172d2ebe54f8a76975b0cec0fb46499f0619243dc407784de01dc0fb4ba18e62145a4d2c91d134925fe5eb888f12fd06760ce86290aa92e7602883b8930319ec7ac433593022f5a123c089048d0cce059823c815f0ccc19a80ae972f20b443381da8f733f8c21c87b884ff0a0c13f81f68413130434f4185841206125cac10f0455235e0af81da83031a241a2818110e9235646a8c8911ad2e4e2f685e70aa52e465d4898914e101de0478076971f078c0c141b58d0a07d20d8c1b1036a2352379c6f30cc12e2e208865115e12e1e1a08660814b04240524b8182be148c3d14b7984da2de2067c0cf01d222225bec48f08b52de60aa850e96eb27945ea46278c4e2e945eb4b739cce0b3a5a5c4cb15f922a645d8b4a8ed7241478f876a8f9f05043e788a88f0f28043c34b67807e11cc06e4b618dee23624d4c77f135108e65e58d6304712d7e79a86ca96bb1a6c31f85de96b7177c319863f0d351e1e2088af083db1e1c43681ec961f123c304446b88d61cc2547c2f10e99198e37b8662928b2f447898641161d1f7e49c880f16b5196e5478b8f128a196a1b5c36b0fbd2ae6001828484c3177455c422f845e09825adc91b148d2c7e10d8b1e96b324e443c874a958b2b146c64b578c7e1a5a5aacf8306210bee17282fa8f6f) (q (ReplayFast.packedGroup 6 0x64c0c78bd1175228046b182331af20b5423986250e062f545e9888b111a1dca1bcc37905c1063e3fd81930b362f5c6098bd1027628046b182331af200cc1ce87ab1ce622d417f818f10fe0a746fd82eb15022f54000847d03de07d21cece350d761c245e880331ce622d417f8e49031e1afc14e886d132237ec18b82eb0b1e222419e8a8085c339cc0c782fe83272f441198c27168a2f5c317848f027628046b18d7900661fec4d28e73116a0bfc61d829d1bf60bac6088a80831f30ec17385be827737a401987fd0326061c0c68dfb053a002c09d8de9031a1ff41198a011ac635e449f891d055611cc1e9896f184e0c745eb8a4717522f4c44c8897185104ee73982ff18761af41738e411c6a0b841638a011ac608cc6bc8c13175613543be8bd70b360e7460b813b031e1d3a163c2c7168a0c745ea844f17a50e765eb8de9007e09dc1ce875717a6267423f85250b25166e5008d63046635e434c899f0b351d5e13b87568efb28046b182331af237a41a5808103e22f540f3893516222a5a26aca011ac608cc6bc887b10fe21f44c48bd70a620d2c55980810ef900ce1ae84d504ae1ad46f481910065135657d800d06ba30fc17f833f1ce61b1451584d508e6271458a87f7046628047218bdd1af2358c71a89230c5e2ce22fec7f70c4a2f5c2fe8277073e21da61fc4d500160d7400686bd1c8630fc19f8b14987f004400682570d6a37a41b3803289ab094c14e825709aa37ea515ca2b06ba271401b4a2b86ba200c1198d7918260d740068de904ae094c515825300160d7400686bd1c860cfc58a4a2b85fe1b147398ba9067e2c547218bdd145638d261dce4900161afc35e863f1c6a39024e2c6b504a6002c0068de91716390c35e86c50c3a0cfc4e28e3e987312bc60d4b5d849207da24dc5e50b9e126a584c98916112cfe4f28bd48aeb15d45ae45498b22152421e454d87d21532179c48f05e519a61ac8b3e8c570c5c1c080b683a324c40e8410588e60d8c22f40ff81fe126408242f380b60bca108c94d023618ac2d740a38172143a043c08701460fa4108866885b317d416c4c3780420064161826f011e07e43234c3585ce0292619c041007e209a53dc6f7152219822dbc5b717ad09260aa826f0491295e5eb820509390e765eb82770739277e10387ec93a302544e847c593362f5a3abc1f50f8a1d5a34eca571e261a7248fc47312dd20ae24b86df8b160b62207cbd308fe103a093c9df024d13ce19284f289ab06246f444bd97a6279436f41ef92861f6c15a41e7802a0c9425e41d7912a29ea0e8c1ef03ce075c0e88861123e001a046cbd3011a1352412c8251055135e26b8bd482871e040a181f0986318a44cb4c2f971a106c32c4b3785ae24641594703891e0f9c233462d85c618b41174397865e157425780b7074a0c5c1cb439f8fb60e7a078c56d17a60cbc0b3846d0e060c7407841dd8f022cda054c58f062e09ec0a881dd02be02a40c14c2d9622099a55dcf1317a21b1c3648abb117530ae19581f68fff205c7ab466797461ffc13b8aff0cce2622123c27b048d30362658c0c98531dcc5ea4b61971a2d824d4c2eb1351309e239835914112e160c383ae95472e145514c258c521f9a610cbd1091e30424e3c109138d1ffe408899f0ffd2c566fd8651182918c65ee8af2873b0e745eb417b85822c520bbc17702f620aa15ec2df05790d861b086309103220439f4405880e101411f4bff97fe1d7a2f7cd79179604442f74c1f8d0e21d260dc33b0a42302260bc9f717a9061626481848f9f173c258867c8d8f1b1c7898f1e8bb328042ec471792361b6c5bf87ce8b471c6c38b85a2929327844a44c159c062bc2609c233140235e45fec7151ac52df63118b7c8e7b17845bc4149896a052231dc9390e790b363c18c0281bb037431d82cc964b064c54942db85b60ba45f0446b88ee11aa170c1f905860aca080c2e1020125965eb8ba51345258e592896291870d6c461492192e22594490466b90c619aa54bcb250a62258a404c9430dee20224acce551cd5206e08d8ad68cbb15fc5e64495974a2ff21c7c38f04dd1146447865c87ff2c441ff44359e26241c78f86c71036120c5298f710dba11d43748f870e0224147f58ffb0b7a10d41718451092a3fe47f38fd712b23e0c54b8f6c98232f4419e89ba981f24744fc4b9d974a2f5a519c6f71522089a4fcc805148d1bce4fc86f292270c74489435186a22f5a214cf7908523dea2a0c4cb0a8228ca5c1cbd1062e163c5ce841496cb0c5c19d824c96af1794038473b96221a1c39d439387860e4a585cb1d161623da54bcf05152d16e62dc8bd6952f25147ab49ff96ca2e0c0ca48c38aba012a0a4c1491185236e27e855d16091d264ff87488bab2f3c23f803f0dc510be5e985d5085e105a366c9bd0e1911f6366847c916f157454b8554866f0c8419b41df91a22e3433e403d807a077a125c99f049514be0a788b6854f0a9c294852f11951d5e3ab866687270ca41c9482598fe20922bbc5770a3a3022106c14f002e08342e7807091a700840118bd106b60c5c19d8583111106be46d81af11a52d46258873109f1152e257854b1811292e10f877e91c30c74236896e90af218c34788568afb29f42be8bca8d7327944708bd286f3094c14e82570d6a37ec1bc8de8867f00d419f464f840a) (ReplayFast.packedGroup 6 0x2f4c23f808b0b9925c61a08674911b3c1444646499eda1922489cad11679223635a888c9153190445445cd97a60cbc2e6841881b316442c1891281ab035406c8646903b151440e481987ce11b45a7463590c618d2372cb4910321b9249fc27313c524c671a879a924717b42f38be0924325145e7491f8b0630e236ecf071e26205c78d8f570dc23dcc36e82fd1f0e3e2431e8f651ed924564ea89ea852b178404a873d02aa09b414a4913901e2bf20c7c18f1c6a2f723abc05d0ead098e131826901f9244631282ac8d6f1adc5e9447988f211b429945f39e0e17ca1c9c2ed089106b65ea813f035a0d22199c393179d02e605c8332920f080c05048d9856e308c15943c18b1e016c24783c0867307c418e833891ab2f3c3208bd087b30f645e748cd90fa1b2a45dcbcf03ee0c5c3f0c4730fc122660f88733029e181244bcefd1e0a2f3c7c78bd11e262a342478f1b0dc23d5c334902f112d1e4e3288b4d15b91d7e19d8aca87f73de43af83fb04da1e4a44bcfe317ed2236372887d9e263c6a1dbc24d18920eda43dc48f0975127e053805b0686127a43bc30103e104ee5e783c302750e465e783c306560e42018c1a500610a5614a823c90a31944568484391b2210c46a482197a2005c00a87831841207e2eb8ac2903b12bc27b47f597a605d429f476f86b22f3a208c41115e228d43b785d8855b0bac15644e989d22fba3f0c03b0bf51f3e01d855a8f372cf44f186810f0f09cc39f46b788de1ada3bec2570c4e37a46b082d117091d5e02d88508ceb2f541a386748e9f176456e473f9c922b72254cbe1137e12a239dc32b06a91c8627c8c3d09e91c0e7288b72846708cc5788a350ede2d32379c0db16291bc66f486510f0d075635d81d4842b18c431d86bd031e08520f9c0db03e51b9679b8a528dc33cdc52a46cb9e6e1b2a363cf3514a91ae648386c68d6b241c79046ab91761b1a167ce69059d1a067348acc853b0a747204667853a390a005c29d0015094e1298e408c77094c721463184a6002a315c6e51c7d104650084108c4f280435a4233846610421cbc35b072d17f649081f48bdf04cc39d45b386b2238220ac41517a1166e1be862a81e303c45e74581985e2f5a0a1c3670285077600681dc8adf18943814549802e244a297c7230add0be617c89e6830306045e54525974e25ca289c7f71262245448844d594f62f521cfc7f5073d133610289de897f2a8c5eb447d86b2247a23dc62916490ece3e78bd6873b28cc5ea41fb83f614ba1bcc8cd179d0d762eb83b2843312fc10c433f93ee1ae2180c35d067d04f609e830083ff12c40ff4369825215221b2c47b17ad075e4f981d683cf00440f3434d8de2223435542fb97aa2a4437942e1899616ca106c00f04190b1e5ea8a3912e212aa147cefd0065075635e81d484731b843d5421595e60a220eac6310511064e2658aab0c01062e1b1855882a700d40cd836513b9036e11986b481532f4c18e840e80672f44054825704a6002c06d8033032602a45e880db00662d145eb818b1716095c12981530d8a390c30e8e3f17ae2e9449c888517a20d6450e82fb156a2adc39f86510b0226b411c84cc832738d472086bd0d8a2f745c58233140235e46b18b450e122f5a0c5c233140235e43f08d6280672f4406d80a904ae094c00580330316036c0a580db022202a412b82531af208cc5c581531c861b1430e8e3f0dca1f7c6b1418b9c6a390435e86c517ba2e2c1198a011af2358c0c982531c6a39045ee82c317a208140ea8e551c920b9c0c541d584a638d47208bdd040a0b0c5e88e6b10da264418b8b1500b60bac1ac848f0c1607541dc41938e122f5a0c7ce490c7e25620c5c6250c160f4c0cb8b1482972ea45dc413b8656185206dc0a904ae094c0058bd1006639cc17f815318761af45c58e411c6a0b845e88359162a065c16381970d2e115c0408c2103e102a65e8835917a200cc09d86b504a6002c0c780db0152062c6f440db962a390c35e86c506f22f7430e8e491c6a38fc0a580db174e16b44b985ee81b737a40c9847310f2246410a887912320a3c31380db0c750a3e2398b38842b17bc6138bb50c4e2c5c45c863a83272f4c5a28a1d184e266c3138bd517f23034425414b9bd22f5c0a58879123224e454a89f90e5217ba0a5c625069a06340a58214830b1c246b141538016390c35e40db8e4a1c842fe40a9831e04ec35a82531bd20b244028185174a02a41b480a9031e06145d288051bd204ec35a825300160b2406d81851bd2061c1648bd1031e02a401f85ad186a123c0a98b8281b738d472086bd0d8a2f74571888f127225cc6b1851303262f4c394828f13da208440f881d0cce1bc434080da86d3392461d888f0d8a0de4571893912e6358c289819317a61ca414789ed1042207c40e86670de21a0406d41538ada054a054cde901510bee5d2870d171a2f52054c473030e2f44164803f05d6016c2478c270c2e187c1e789c7015106166f48bd1031e04ec35a825300662f5c1b48e4918761b141bc81850d6a094c57182fb1c6a390472a8e6b1bd200fc2398bd1132221b418b85fa830b18940c2834c86f3390c72a879a86d30da46f442fb92321f7c43c8a951ac61ca40c9cd79022207ca0c7c13b0d6a094c0058de91ce60bfc61d86bd1c862c540c382fa82772f4409d818f06f2))) (q (q (ReplayFast.packedGroup 6 0x12bc19788b711d606940d1802901260c74211488584ee1602327cffb0c9d0f8e6c68d8b1096047408f87690e020f8a427c95b109d21a66bc8574909f2c4c21c86ea9097046c51a8bfe885b3d8c7a78bd30ed21af47bc8f7b1eda10b47ab8a2b0faf1a6c55c87d6861b2414150c30d0541212658887fb1609089e7c78f4f1ec61afc7b684750db21c0447b86f9045e1ac42de8ffb11863f5c5f5822690173f4c7a78fe31015210e1f381fe811b2f4c1f4808c905b3e3c4ef480b9ec62372324c6d50c911f5e34d87b512160e746bc47b59c6a1a6c40d85748c930bf45aa86488eef18942c441ed9c9239444f181ed0f351bf63138b148d672f5c5c686b287c73f8c1f18a468d672794322466985d61f5a327c8f714fd0fbe5eb8b8d07de0d92324cfe31fa610e44d7462d80ba28da16cc48d0c3e0b622ffcaab179917de7eb8ffb0f721acc2ff86b10c59172680186ea894f2f5c5c684a717ad16b638e894880132e24004400380062f542278bcf17a20c0441644e989d221244278b0d179113a64248808894f2e8c4fb8364893f0d1c4344497955616e44c58bcc89173d5c37388d4886725e45eb442b9eda2c845aa82fd135d1096358822e85e72f4441082f28833400c54a43ed8b9208c21e8c7f30f110386070895d11cd05967e986d516aa0bf40b2428b8516085a128d0030b7906d64c4825103690e9e2ff87b5074d0e2e7f18f6313e61da438083131eae3db41c541b58fe606d21d2c6490f390e2e4ad8b130872054a1aac355063310942158be0844f280435041898d420c2a0a9c6e91529000e327815302962f4400182eb0fad05967e98fe30872202a048c02917b5000e5ea80030122113a07fc56d09d102460a98bd100b6163c5ea800313c22cc424783d108ca042c086810f0cd2179c5e7847306b2260c1dc8625078e208c510823081171bf446b81f68007287c0a985ad000501d64b080910715000e50f888502a62f5400184cb09622e344ec400380060bac5e98bcf065e11fc50f888502a62f544fb8ba717a20294045858f1836006c03a408b8cd215142fb860d0aca15a4052858f00b619a42a288d10bd617d407f8c08800706245e98bcf143e22140a98bd513ee2e9c48c8b8d15aa102c5e885d500062f4c5e88bcf0602065c155831d08f9000e4f583190b1e016c40282eb17a60cbc23f83ed000613f404589fb02ca2e5a001c58f00b60bac04e8bd309f61474290851f068611944b08499092e122c1d883a50eee210c113800311e10c664b28ab5156e23fc519408b86022f4c18c808a8817132c258884a874b2f4c1d2840b082e10cc20c849f02ca16a45df8672893f13ec29080b706862f4c20583a5082e106403684a7063101d624f807481ff0d0407f4aa39ec62952529c6d516420bf45294a478dd2291a150c6f905412a5e36a8b2113bd237635f86a105fa23744d743a78c320b8a1c5c06d082d07965968917131101d65e7805b0b1e0f2401d885d021601d41c583ad08ca07942b48165092e122c1d38ba083e73db446a8ada83c308cc0f081f2943f2f5c3128bd317ae12c41028a1e85531b4c3b4847505512a563f08ffb152a0b8a375c6ed0dd5202e47b880a952b16f430c47638ec61ac2540c6b105c529ee7eb88c294ab1afc7b684750d7a294e3748701148f1be451cca19054308bc7fd82a093bf11d438089af8dd22864375c6f91ff60b8c150c5bd0d6108ee1508f8504750c2e7c1830a861b0c343754905861a3fb247bc9050dd5230e4828fec8db33dcc7c446bf9ee21b6235ecf711f111aee35d86be8c6318c435e400b80161af241cc6bb0d791be681786f88d6740bc35946b1a05e1ac23f0d0310df11ed681886b28c3340c435845ef974e2f5a08cc1190f6906b60b181ac8493006c1244509801e142209bc1370bdd124e43f849287a318641e843bf8e320efa33fc7e1179d0f061ac83c08a9300442a44373895e230a018c373006107ee25a81fa8433063410c4301801a0c02315c4110c55146641c85188673214c19c415397aa19fc2278bcf02a620b2440c65111f920b630d80a88cff2f3c5a28bd08cd3163c3344589840a14b20f9c1f315e113ae24186d4831313ac5e8818917aa277c4108625163d13ae5ea89df0c4a1624416880517a226bc0208bd513be22041f983f10ede103445781f102ca19fc27784eb156122062308473179d20e64688b87181116262c48bd085ef17b417b882a905b203c5d48b11105a20fc41c88f715ce2ab4557899f165a220243ec35916511c0e724863f0e0506762ae819c82cf178c0b3480d9ac6203240bcf570d36205a370c87d0dc128d66c687a91b150516264814486bf0d7c51a49d58b9e27545f74a35807e15b41928ab080931e0c0244a33901e2d0a515cf071289289e2e78a0493ab173c4ea4a0191aa070a010c02300420f624fcc01900360f624f9cefd1119277e5eb888513bd0aa6380903105511f063e083168bab2f3c01f847f065e17546218a2693d721e437788e5108503fe46580fe93cf2cf449f469d8d3a3d5a4efcba50b7127765e7835907921f822cec75b0b390bce17981f0938b3bec4464063891e018c3c149ad9e9e2d222cec59d042d25ce37386e080c7018c07e47f187d2050a334cb810e851736247866889272dbc3f843d18bda124c1e840f1979e0d64078408b90ee) (ReplayFast.packedGroup 6 0x1b14258843920063f4c6fd8bcb174a26943d98d7911723f8c32a82f908690e46739868107490a1e2e789bd07e6242a0ffcd610c4e38d412986fd17ba2f2c0ff85251ce62bcc1438f4f1dfa38f40c98e491ca22f4c5e787070e9e1a0444681d50d56120c6f48bd50ca227dc21c8b8d200637ec7b18a8d085a3d5c7b6864910163de47bd867b049e1f5a143c1ff1ac2189c71a82530dfa2f2c2928e7303aa2f745798bd515763c4c1eb863d0ca22e8c71e81931c9239448018bd11bf62f3c77e864111062d7c1438bcb03fe14941608bd502ae27dc5e7856d17a200dc13282af037638d46b086fd1c7a064c7248e511ce63c4c313825317ba2bcc77e88830e0e3d34010864103aa2aec5af863d20060d645e08391050a278c5468f57164219247b18f6c850f37a43a78681151a3c143708691156e1dcc6bc87b50cf63d6459085b084fb0f5c5d186f7180e1dca0ffcbd1091e07fc5e9849106b22f3a0ffcd610c4e38d412986fd17ba38f40c98e491ca207fc3a782cf0c620c145e58bd5171a27945008e730d021ae48018bd1179e3bf43208b391e0a11b435a88cd1e9a2d247f188c3151907fe1438e351ac21bf471e81931c9239445e58bd5171a2f44313825317ba27940ff8a011e9a39cc0ea8af304f90a1e5e98707179d00865a486e5004227e414289e284fb39cc4f2863d0582055c7c78439179e3bf459c8359091215b401b86ab08e2120c13282b3055e0b7c17781b30376104c3c2839113c60a1c51d827d0809104e7b186d31dfa400c7e9888d0ed23f8c4ef44058c8608b2132c4cd0bca13ca0ffc2c102ae123c2f0849113b61c3c1b887830efe28b4202841308c1064e0c981ff10862f4a0ffc1930962173c5e78a05179607fc3fd82e717aa15845d18bd107ae099455b82770ee6087c38e86870496123c1a5805d1782053c03488aa84cb09cc6b086271c6a094c37e8bdd1bf62f2c0c981ff137a09946f485d91c7a194459e8b730ac2149473981d50f361ae477e8f050d6a23345ea863d151a1b8436a87fb05ce17c40fc900317a204f67f18bcb07ae18f425885cf179e281421c89f717462e347e98d61091e170c1ac8bc118163d347b18f570ed23db417e8b550dd228647fd879d0f723f5c18586a10cf619544a685751af21c543b986631392224409e83468cab2fbc4da841484cb07fc0fc82c10caa0eac0308366832709cc6b086271c6a094c37e8bdd1bf62f2c5e88bd50ac2064c6f485d91c7a194459e8b730a4a39cc0ea89e30d723bf478286b5119a262c1398d610c4e38d412986fd17ba37ec5e58bd117aa15840c98de90bb238f43288b3d16e6149473981d513c61ae477e8f050d6a23345e782e717460f5c54686e10d22132c55b82770ee6262438e848f0ff22f0402e874100d2098c1328b3293172f4c7a7888d179e07e48018f63151a26bc7ab898a93572e8c5c683d70ee622444bc4919804a2262348cbcb17aa0f5c31e85251ce619446f489f717462e348018e351bf63584496859713de2d8c448898f0ee626ac6bc8b1d164613742ba867b1eb22c842d8c5990c91064e5e7815713ee2e8c5c6856d0b62064c5e0879904de223c1dd8ae08b6325943cc456197a2123c5e58bd50ac219447c7827320063f4c71a8d610dfa38f4313825317ba18c46fd8bcf1dfa173430486c517a63d347b189bd07e618f448c8de90bb22cf45b985b10e1239cc3cd8fe3087210d22d8cf8f17a215845e785cd17a63d346b086271c6a094c37e8bdd0c623bf436282730ca238f46fd848f0c1226f41f989191bd2176459e8b730d56120c8018d79143e09cc6b086271c6a094c37e8bdd17962f445ea85610ca238f46fd848f179e18244de83f3123237a42ec8b3d16e617345e9863d0b6216a47b18f4d0c623bf436287fb0b9e3e3c8018fd3174a1ecc45c8fe3158e10e45e08435054a25343484a1f9ce61e6c1d2cefd111a2a347ab83a48d232fbc4da87428ac32f445e783590ac22f2c5ea8b8d1ac2189c71a82530dfa2f745e8900313ca2804739863d0ca210e43188efd0d8a2f3c1ac8f8f04e63f4c71e8dfb091e1a442488de91e9a176459e8b730d56120c7f189e3111a1b544ef8f630ed115865e9846d0ac128065d287b311722592348c9e50ada0b040ab835903f22e345268799174a223c4bf840b0776288c11f832500c21a423a7cdfb0e9d27ae59184dc861b1b544ad8475061926be23685e117820fec5a7498b96423db432444f384061dfc39984f28e0f1784383497983ae2a9a48cc1f90d211ed671a8d610bb22b743da8bca92170b040ab803717821dfc39988f180e203fa473ca8b042d0d4e5eb8353154a0fcc1f888a283cf08140f382c102f601841d542f9929a0be20f6ce351ac21bf471e8e491ca237ec0f68bca8d230b04597417582ea1a42467cb5f16920aa2282cbd703ce12c42e7858914ae0fcc25885cf02ae0b4c390850506ce0864467885309121e123c3cb730f0e0b3a3a7cde90ca21d3a46ec2ef0aa5235e55588489037068c0fd430d9fae0c320f6c81b03d9230e21c8f8f1fa63d5c5ea863d152d206e46089e3146a206a3dbca3515ad19267e98648823715744a6811b185620721d2cbd50c7a3d8c3b487011fa61afc23a8fd3087223dc7f18a191ff63d8c1d247b58f6e056c3da45f79fa610e42fb48b788da0d8c31485e10aba)) (q (ReplayFast.packedGroup 6 0xa5c010862f091e0d644a082270c7a189422384570ff602447a68b490daa194421c90031af238f46fd8fd317962e34496859713de3f8c5b1898f0b262bf40e78b2309ba23043cd8a8d1eae2c8417e86e90df208bc35885bd1ff628645aa8f631ed902465e78359065e178404884fd0b2626344ce858081230de4143809301210a1e5e085450f16181a113cd610c4e38d412986fd17ba2bcc7a78efd1c7a2f3c5e987070ca235e46fd8de9169a1e6c44682f90d8a1aac24180210c4a2f4421c90031fa62f2c7898a8d1eae089c5e78bc117a611b42f0832f0c4a123c1ac845700e6151414387fb09fa164c4c6899d0b010a1e278837902aa161a113cf8f044e3d8c2ef8f6d10960a1a186ca9d179d0be6129863085eb2f3c2ae835b06560f0c1ca42a980ba216a14bc62900410a1e5908b55061908de5c68a00826b1be41178f630ec5044e6bc813480432f440108113179e0cbc45b823704fb11b404641ed9c6a358437e8e3d1c9239440f6423b891e124211bc70f179e14d41b9855d1231064e243845e82272f3c089802117a22f5c1b98589034606941a54113979e2f2c0c98bd10042044c1b981a3034a14941a5839083272f440108113179e0dbc1b98165834606945be41358f6a09f2089cbcf1ac2189c71a82530dfa2f7431886511bf62f2c5e880210abe37a42ec8e3d167a1e1c1828f4d17a6044c3848e730f361ae4241813513e610e47a68bd31fa63e3c5ea8f630c7a1b4c3b482fd0e0223dc5468f571eda256c7eb89050bed04d65ea811b935604d40c9411397a2044c7f18bd300420dbc5e5848f1af21fec1b98d610c4e38d412986fd17ba18c43288dfb0abe37a42ec8e3d167a1e1c18284391e9a3f4c77e86ab0906046c2928e730f3622345ea8f630c7a0f5c3698a8d0ed209dc7ab82fd0e3a1a1c7b686e904962d5402e8a1917e217dc451830b0d4219ec3da8e49014e1d0208dcf4d1ac2189c71a82530dfa2f7431886511bf62f2c5e880210abe37a42ec8e3d167a1e1c18286ab09062f4c14b8bd51ec618f45c686d3140239cc3cd8f05111a08da089cbd317a200845e582971af219046b086271c6a094c37e8bdd0c6219446fd855f1bd2176471e8b3d0f0e0c1425784391e9a3f4c77e86ab0906044c72481650a4a2e8c739892d0f361ed42f2888d1e0a248450286b51eae046c5ea8f630c7a1da47b68f131782234c36e8b55050a08ec14341659ac238d45e58bd10042157c32886fd1c7a37ec6f485d9167a189c1298bdd0f0e3bf47a68631060a1aac24181131c921d3c5e9829708723f4c7c78bd51ec618f45c686d312ca11d4739879b02ca3c1449087691eae1c047b688f712b63f5c48285f6850f0c1c7eb828682272f4c14b848f06e61fec2ae855f095e3d341398bd503f20bd4173863d171a302c4b28e7311b2278c15d82c5111a3c1436a8237174624b42cb8bc10bca22fc4638a0517de1024034894b022601740ac87310faa169c4b8854a846f2f4c5ea863d08723d347e98f8f08ea3d8c3b4870111ee3f8c50c85f7128a08da143c6a5120a193a13ec1c311a907b634081ed0e9d079e4f28bd482cb38d46b086fd1c7a3944340862704a62f7457989f280432f3c0108bd717a220640b2802117ae08145e78e7317aa400c7e98bd31e9a18f421c81ef0a5a39247f181e71c6a358437e8e3d1ca2189c12981d517ba2bcc77e86ab09063d8c369874f0d0222343b482fd0dd21f8417186190b7a3fec50c8b551eda3d5c54641ff858a208a0b2c02102ca2f5c1f38bd70b9e08142c641659c6a358437e8e3d03fe39247288bcb17aa2f4c293863d1e9a189c1298bdd0c623bf43628bd1179e190449c802117ae173c8018dfb04fa2ea41028f130d92120c5e0858d1ec60fc41f9890b0ca2303c6f4874f11160b3c3b988831af22d243b481651eda3d5c5468b410f6e0a9213ece351ac21bf471e81ff1c9239445ea8bd30c7a3d34313825317ba18c477e86c517a22f3c320802120063f4c7c78fe308723d8c282874f059e1aac24182a91692220c78941ff804207be1ee8bd683272e8c1eb8772827b22440f7402183fe2f445e7802110322f4a010cbd1179e19046b086271c6a094c37e8bdd0c623bf43628bcb050e14947398af30d562f54789888316be0f5c31e87fb0ca207fc2e784b1040a38f40c98e491ca2400c6fd848f178220647b18f4d0da6008417c8de90e9e1a0454683910b52111409e84391fa62f5431e8bd1179e19046b086271c6a094c37e8bdd0c623bf43628bcb050e14947398af30d563c4c4418b5f03fe3d8c3698e3d0326392472888191e9a00843b482fd17820be43a78681151a3d5c7b68b5511ee37a432890031bf609f46bc87b50cf61a841858fd7120a1ef43dc879c827b0acc15d82c50dbe0e940a7834b043e09dc09e43a5940a1c84455851f0e62252c2ca882304550e465e08359091e12c410285cf06361e3c5a785e70bda11a423883a506362f041ac848f0962173c16f878507210e9615982bb0e620e4641189830e420f3c4ea814f00aa241c0f842f9896208142e78157058223c2143c1ff1ec62f442478f8f0962173c71a8d610dfa38f40c98e491ca22f54801862704a62f743188bcf1dfa17341ac8a050c121b145e98f4d0c7a0a1c6f4874f059e1aac2418bc107221fec3288d610c4e094c37e8bdd0c62) (ReplayFast.packedGroup 6 0x1efc3848a9100c101b6024863d179e2f440108d610c4e38d41298de908222f743208f13174a39cc0ea8af30d9201b45e88ba5174618bc1ac864108723c4c7e987e704763d8c8018f4d09063bf4369888316921da47f1829e80db2f440108bcf0c5e01c2031c2bb03fd017e160815717a22e9430d858f179219a402d848f05d6022c073878300c60c7c02f888f077608fa028c4cd17a901260108bd10b1e01b40288bcf079208dc5e9832f08da0234457861b009108de5e8833d06ae093208ec77717ad024e1b78629092101b65e98021179e0cbc0368bd7096211b42e9808d012608da036c11d17961c24036423797a20d6419785e10b1e281445581f7052e053c02c833880db2f4c5e7832f17a204742f080210b1e186c1ac870f08da023445781f100b20b140498073085e105c1f5842700f201b415683c7046e185c22582ed020d0b160108bd317a21c3c30d8bcf065e11b404681f100b22f7c1ac85e10b1e151414b815509e20e141dc848e855b0ee4126849906821efa11bc23707250a7e3178ba310590a5e5e88b6503ed0a464fb8b8d0cc509fe0118867144909e62ae881c823b2f4c5e7832f00422f4402d85e10c360bac1e0882106b211b424783cf011a04745ef8385050d09c65f48bd084b32f4402d8be500d22eb2127c18706b201643cb4243931e0a4a11bc2c504b1018603087e4844f38d4328879a83db025c1d541cf8d022a320ddc883119d047e71a811e826b0b045c2411f967a1e1a08ecbd316ce0f9403941198c5e1f9204dc48f10f9019e3e9810300d6019c11e409197a2123c1ac82eb08922ce422d8065133622bc32b80c3019a17942cd83bc80ff2f442478a4d00ca25544af4071974a2e8c1028359055a01865078a4c80430084030862517ad01865ea8bd1179e190477e8d610c4e38d417c82530dfa2f743628f130d922f2c03080210c521c247398af311062d7c328843900fe3e3c03890030c4a18bc71e8dfb1fa618f47f18091151a1e6c2ec8de90e0e3d345a486d508ea1ba437c822f0d6216f47fd8a190e023d8c3b440919f1e190436386d508ea1ba409a407f97aa008403886251796046c0304071804218a480186250c5e3bf46b086271c6a0be412986fd17ba1b145e88bcf0c823c4c36480611c7a37ec7e98bcb17a63d3c24180711f1e3d8c21c87071bd219442ec8b3d0f0e220c5a48fe314aa3d5c546879b1ce61c4c3d94071979e2f4c197846d1dfa35843138e3505f2094c37e8bdd0d8a2f443208f130d923d3c24185e1004218a480186250c3e18bc5e58e3d1bf6115c03984211fc61c1c6f486510bb22cf43c38883169201c42928e7280e32f4c5e787071bd2176421c8f4f1fa638d43cd8a8d1eae3d8c35f8f6d0db20bf437486f9045e1ac42de8ffb14322d547bd842917aa10c42f0832f13ee093c5c682870c0e15944c18155140a01fc13c82e1048901865ea8061179e00845e88bcb06b2123c3128941046d01865e88bcf0c823bf46b086271c6a0be412986fd17ba1b147398af30d563c4c4418b5f17820a5c0308fe30996008431286170c3e123c3178439200635e471e8dfb1fa61944038863d02322f445e7802108ae0c6c6fd8e351ac21bf471e8d79052e400c739862f00c2132c313825317ba2bcc77e8f131106190417c86c50d562d7c3288071179629e4223863d0ff63f8c55a8ab7091e0d644a086250c2e187c21c8fd307ae09dc4c4821f0e3a1a1c3bf824b00ba0f3c1e3827b01221fec2b684fd0e2220ec252826705ae24944958159048a191c30189950bca025c336409181222f3c2f0830d120e2262048cf4d012237a416086950c8e17942eb809b06ea0e3416f81bb056d04667c781cf1f1e2f445e786411dfa35843138e3505f2094c37e8bdd0d8a2bcc3558f1311062d7c21c8d791c7a37ec7e9856d0aca37a45a6879b151a1b1c5298f571eb23d3433d811310fa177c72483fd1b1a362c562811f023a09c42f58118839f073c2478bcf06b21784387830d0c0a21f4121814f07d20a7c5b341cf9e9a2d245298f57151a1e6c0f688c10bb225346f4854502ae0dec4f881b3144902466bc8bcf0c8238d45a6879b151a1b1c36a8f5716420bf437486f9045e1ac42de8ffb14322d547b18f6c80e32f3c5e0848f06b210e47e98e3517a63d3c19787070bc211b46f48613011a2d343cd889708ae01cc303831711560f3c0a78055067101860e780911f1e2f3c5e082971ce600843178bd1091e0d644a082270c4a185c30f843920062e3449685970bca081c1218f4d052237a40ab82c1006e1a5411f807104f6151407f84f10e660cac030860704fe118c05a827908d210144cc42918ca22f445e786411dfa35843138e3505f2094c37e8bdd0d8a2bcc3558f1311062d7c31e80210c4a35e471e8dfb1fa62d343cd8a8d0d8e3d5c7f18a528487185c30f848f179e0d64197846d0e1e21f41bc8395080e0fa4143827b1132090c007829116cd073e14b87fb0ca202447c78bd1179e190477e8d610c4e38d417c82530dfa2f743628e7315e61aac789888316be0084317848f06b22504113863d0c4a10e48018d791c7a37ec7e98bcb0ada236c6f48fe3163a2c8c5a6879b171a24b454689ef16c61b1c26e8a530bbe2602048cbd1179e190477e8d610c4e38d417c82530dfa2f743628e7315e61aac789888316be))))) (q (q (q (ReplayFast.packedGroup 6 0x774043804b0996129a025c5450ada2f4419783df02461d7c2c34049895e0d64314855d0096069402440f18e1e00dc3f8809a8123358431386f10c7637a43fd8bcb124e2f3c30e862b129a17845028915042213f4146407187620efa034cbcf17ae2f545e9815f171a008443f8bd106b2123c4a08365099601a40388de901360fa4236818b2006190478984391fa63d3c7398d610c4e19440b38bd717aa2e34010887f179e2f441ac848f12820d9455a84cb17a6178c219870f17820cbc5e582eb0b1e016c457809d04b210fc4a18809012222145b0883501e22b7c44e817682cf37ec37e863b042a063c3648af309061764568892f16a6225a034cbd717aa057c5c6802110fe2f3c5e88359091e25041b28ab7156a132c5e985e3179624d451e8989110a08d45e78bd317a2123c10f804920063d3c3208f131ce635843138bd700422f541978bcb126a01a45e88359091e25045e08b8d05d613a44dd8711068202dc26a825880d31bf410a86c9090618ec0c78af31bf60d645e08e4908723f4c2368fe3124e19443fc80910d0e01743478d7912f60f3c5ff8545078a253403980691ec6230442884570f0a24bc16589f31bd208dc5ad87fe80930d64314837303460122038c0370ada0cbc1ac848f1282059c038415f979e2f545eb82871556082c3258b1117a2123c4a08f4f053e38d46b0862704a639cc6f4841103aa2f745798abb090619045e08f130b2619444248e3d039e07e48018bd308da3f8c5c686a9125a067477e85e5112a263c4418b351f1e2d247b1806d054237ec2ec89e7151a3d5c03f8f6d02be0fec4ad41cf9ac2189c14f8e3504a62f5c1438aab20063d3c7398bd51fc62f3c5e58e49171a082c6f48b11082207545ee8e3d15e6394442487fb0b26192c77e8bd11e262f0455d88830c82123c2418b49128201b4496819d131e3e3c7b182a10e9e073c7ab807f1eda057c4ad8ad317fe218c13342a18ff62f2c41f8ad31859082e5ea829f050e2f3c5e88bd7171a0b045558bd308da0d642478037128224b40ce85e5040e224444a82ad0c2e187c10589891622164a105c46300e22f9c150820a855b01240c68a9285431004524429f97ae2f5443f85b8852f2f5c5c6887f03390a1e5e78bd30c5211b45e88b4f050e0fa4451837285231a4c0b242878646061a0e4c7fb16da1b6c43f89270fa2072454f88730b3907860f086fc82a72c4c21c815284fb3c1478d86e7071509963c1823a849f15fc2fe419d97ae067432c424d97ae2e8c555865882bf10e40af42378da610aa0ffcbd7073e0fba0f1cf6307c62f520cecca30c89061e1f2836c82cb1e341e5866a82bf1c041898b130dd618bc150414d9e9e3c144468f1b09162a8a09ecfe308721ba42fb411b8e1e050a08ac6ef11ca24f2048c43f027a023629881f4811705644fd4085829a2d4203fc5990db101b67b186be80cb0a445ea406185ae2474157405f86de059202cc3f107e622bc4884051941618da024c31d08da119a01ecbd3065e09f2010c02100922f3c01e805117ae12c42e78bd10b1e186c102835914ae047431286d711a217b41f983f106962f7c5ea86f7115e016402f849912ae0d041db83c706fe018c1c282b905ba1eea02fc3b50772140c1bf838509f501465e7803d17ae173c2588a0500420bac5e88bc1091e096201ec02117962f3c5e880610582061c0ab856d009200f4127805105d61c2415b40518efe13cc18d85e51336014201ec157030e15b4160803d17a20bac01b8bd513ca099402f82b680c32f545e8848f179600845e88049179e01b4030808b00fe024430b861f00ca12cc62b84cb06b2163c04683b50682142c5e8827b078a0f1c0af89e50e122e3449684c50bca23d41768063048a191c15b8155115e02145c1409197a2123c0108bcf17a2163c1ac83b9011901fe5e58049179e2f44036802100c20194045861b099627941ac858f01220f0c384811b171a24b42f2805b091e0bac4dd87e516722a1c1a0819b07020df43df84c500fe0a1c3bc8a0d022a041a048c049011627940488341033a12643df419d97a200842c78bcf06b20ee402d409180422f442c78bcf06b2257a045c021009201b40328c5709962f2c5e7806113ca2f441ac858f179219a402d8bc1091e26ec1d88415079e0d04286850b02aa0f1c1e2808b0c3e185c13d8bb7030617940f18a4511ea2e34269408b979e2f441ac8bc1091e00842c7804900da01943348415045226ec1a08bc907620bac2658bcb00c22794543840b171a24b404882e109a6198433a8a65181628340bf406597a2123c0108bcf009201b4032808b068227945c684c50f7e06743bc87711e9a13845088952833b2f3c5e88e350042012431e806d179601842c7819d1ec6019408d90031ac2189c1298de908222f743208f130e1239cc0ea8af30d92120c7e98f8f0da611d432084391dfa220c5a487690e0223dc37c8fe31471057e103877f043e2e344bc408d97a2016a045c021179e2f92038c31d10f901965e8858f13ca0d645e58bc90cd2119402d8bc110420bac4dd83b1082a15141e783410452057c0aa8a05078e0f142f285d70bba13345c088d112ae134c1dd83470d121ea4032861f148a09ec5c740659796302c1a2890914ca01944a3406193ca173c2588a050c4a2f441ac8bc1091e0bac4dd82590682) (q (ReplayFast.packedGroup 6 0x2a7c53b81fd0ff62ddc49984cb161627ac424415396aa3f8c185815280db2f4c5ea89e1179606c4543800700da1c542a881bb8bca1fec5ea84b115a6077c616839d0f8506de5e88359091e0bdc02d85bb00b20f3c2c685c700c506ce5e989e116221fec29389390e3e2fec607891d178a0604445813716ee26245c889cb183e093a078cbcb000e2f4c5ea81b105822f3c5e882050042123c1ac8a8701e206cc59f8aab16da261454987fb031a059447c8aff03da2b3a0d9cbcf000e0b4c5e88359091e06c429d82c1040a06dc5e7800703622f441ac80f117a6123c5e58a8705a600dc102802117aa06cc58887fb17a6278429389390e3e303c48e888b1312290432e8ae70d0e1fe4347883b10621f345608a7683671d343bd82df05de06f40d9818d069616345a785c708d226643218823045a222428184ff067a16da0dbca4d02ca2ce402583f107e613240c6817b101e1a7c15e89390c16142432182ef0fba26644118567079e222402e850710b6219c11641b18c4a001a0c9c6830d1e092a0c5c99f17a629e44c486cf0fe9060648e8873134229da0bec7fb0f9a216442f82f10e9a30b209bc8e717a5014e5888805179624740038bcf07e20fcc457808b03ea08943e3834b10a6209c029868b0b3d022e10f813701160d2a0bbcb3f15562db45d288fa82cf246c45c8a3282cb00dc1a58a4c82bf3bf40dd40858ada2ce4025803708e202141a5407197a62c445bf8070829b2f1453b40f18982158a003cbd7000e2e940788021000e2f3c5ea864b17a2123c5eb894117f1048e41183ce81e32f5400380f11795046e4ff8bd681e32f5c5d2891b14661c6c45c81fe812321fc4718298800f001c5e8407197a61b6c1468a7d0691019e194835480970d6423481928093228c1b9400797aa012c003844f0041001e6b0862700962f542278e3504a62f5c5b68b8d13ca065444a8891040e01245e7807106b23e3c31e862f1ce63f8c5e586510ff602446bc8b39047602342408f4d12d237ec37e81711c7a07545ee87c315e6001c7b18067146a230455d893113e6120c36a87690e020c4c0788bd716da2f544f2863d009218bc7f18bcf17961a3c0fa8967151a11e47ab89cf1eda11ec801884e81e303c41788a8f023503c631382530dfa2f7457989f30ed2075455d84830daa1c04189862f10aa216c57788c5115a400c7248e5f109e0d8440b8f6c800f2f2c5eb80490c5e2f3c0388b39090211c45ea804b13ca2db42278b8d032a081c04683590476123c3fd88911732019c0038bcb0d122f3c02e817d079e254c33c809705ae302c177827b0c8d001e00382f1151e03c2003c96902e21f0c3fd885510b62bb445687f90ce2180c49280068237302c43940f198160602003c7a7000d019e0258bd5089e2f5c024862f13ca2db40388b8d032a081c048808d17962f3c1ac823b12d22ce424081710f8611c424787fb042e08a43e68c2d05822a3c549874d0faa21640db82df05de2f0402e8591079e09c441185d700cd02463fd8bd700962db45ea8b8d13ca06544488207179e01c41ac80490c5e2f2c4a1809101e214ac4b38b39091e08ec3ba848108f225a43ea81710e6a1cdc10b816510e60f3c07c874c81e302445e58bd500962f5c5b68b8d13ca0654448889512861bdc3fd8b11040e2f3c0388359009218bc247823b150e25a42a887c3013a29dc3ea87cd0d3230b44228799036102765e5868913921a4c0b28c0b01f20f3a048cbd500962f5c5b68b8d13ca06541038071009218bc046c7fb16222f3c1ac8bcb1672123c11d82eb026a2a1c605857d175d01c65eb8ba30091012e5eb80490c5e2f3c5e98ba306b208ea024c04b00922f5c0108bd513ca1b02036cbcb12d21fec53c81710f8630b43e687c70a5e1dca034cbd716e221fc359404b8092113c5ea404997aa2f5c5e7815f00422f441ac848f128201242658b8d06c901265e98bcf17a201c404d83e908da2ce430f86171ec63e3c5ea815f17ae0084034804b0ca23d3c78986411ce63bf46b086271bd2104431d863105fe1b24241848f0092400c1ac89410e1e2f0421c8fd31fc62f2c0368b8d17ad01b61b2806d17ae2adc55a86510ff639cc6b086271bd2104431d863105fe1b242418bcb124e2f547f1843f010e09dc56f821f051a29f4420878103e2194c0ac86d3083e11d46fd86e90bb21be4568822f0c3a1ac4579876b0b7901b66bc808d012237ec5798883029a2d2447e806d08ea078a038c15f00422f5403884cb094d01c65ea815f17ae00840348bd10ff6123c5e584a7156a2adc51e809d00e2088c053898903ea1d043438b2680e32f54739815f17ae00840348bcf17822f443208359091e25045e980492006012c25387fb1e9e3c4c77e870f179635e40488f6315e6220c5a4808d1bf601c407884fd113103c66b08de9082219447a78f13179e2f443208efd0c4e18ec31882ff0d92120c5e9806d17ae00845e5892708723f4c5ea8fe3051a29f4329876905fa1ba437c822f0d6216f47fd8a1916aa3db47ab8a8d11fa2e3443f82110bc6281204ecab7156a10fc4c4808680e32ad4247821f00aa09dc44380710e8102365e8870f091e0d645e082e7065e05a42c7805b115e096423281db05b20f3c49b809d017e17ac2ed8822810f10fc046404b97a20d64247870f178200dc078811b07d2) (ReplayFast.packedGroup 6 0x3d8c5ea80071fc62a1c01b804b00421f7c5e5404b9f1e2ce452683f107e6012c7e984390092400c0298dfb0ca2176456884c71ac2189c6f484110c7618743188bd30c7a2f3c5e886411e263d3438183051576057a029c4b117a20d64247858f00b6257c1e7838306fa0e042068bdf09ee086c4fd850309ce19f2025c80517a61b6c5bf8717102a1a241a4403793c2280a017cbd317a22f54010802f00962f3c5e5803710fe2dc40038b3f0db606c4247835904262a1c25e836b04362a3c3a6874b05be0bbc1a4805300b229342d2808480b30f5c5d1896d0e3a20440c94053979e0d6401b821b092629341f9817a80972f2c5b88b3f174a059c47d402f979e001c0d8808b00422f2c5e981b117aa2f3c5e8800710f200bc247835912722c3c5438a0307e20fcc01b81650096050c10c87dd0cca001c5e78bcb0ec222843f5404b9796246c5e986db16fe1c5c0258a770b4605fa025cbd316fe29d2017c0210fbe2f2a010c1b117aa2f445e98007179e2f2c0108053005e2cfc0bb8ba316da2e644b482051672123c1ac8a870c1211c40b885a507e20fcc02c817b0ff61f0c61681590f9a29dc43982d7124a302c122823f05e20bbc13d8097079e14fc02e860310a900be01081b100c200bc0308bcf17a20d645e081b1000e0b4c10281650582012c264818d0d3e0af40a28643041a09c2017c7fb162235843138e3504a61bc45ee8e3d1bd23e3c5e78bd106b20be45e98bd50c7a19047898f4d000e3bf436286c90906020c77e8d610c4e38d412986f117ba38f43288f8f179e2f441ac848f178200845e98bd50c7a19047898f4d000e2f2c5fd8ad7040a293459c8a871406012c1f883f303021794031811f200613042c1805f041219f42aa85ed0aa60e24017875c810739cc036820515e637ec02585d90106400c260858300be08242aa80bb11ba1122031c20517a20d6424782f700b60bac45783cf0c160e0c031859f0dfe1b5a030cbcf17a20d642478bc100a635843138e3504a600840d88bd317aa18f47b186411e263d340038fe3179629e44f08ba914de298c739806d040a37ec37e87fb1c7a2f740ea8af30d92120c369808b1bd2176411389f30ed23bf4546808d1eae1304469858304120d4c5778f6d050a39240be8b550e9e0c4c34d867b0d420c2c58986ed00c202742f283090cfa077c1f883f30bda228c30783e100c621cc24f8888813b19440108e3517a618f45e78bd10c823c4c7a68d61179625a453b85af013a35e4183408da0062f4c5ea863d1ec6014c5d48e731ac2189c71a8253179e001c0d8806d0dfa2f745798f131e9a37ec0458de90bb238f4328822713e61da45e8864103aa1b2424186d3040a1fec5378b9f173627845e58a7906b2123c0108efd151a3d5c7b68b550626054c350867b011a2ddc0508bcb17aa2f4c53c89e1191e19dc0d881bb000d02866bc81130bbe392426e893309962c2a046c6511bd2008471a8bd117a635845e5896902e21f0c61687cd026e16bc04e8868811708145e8835905a61dec3a68037031a0b7c177834b169e163423485c71046266432188890ace0cf419d817b0142181c29481eb0459020e7b186d3044e09f2036c205036d01867f18fd91fce3ff43dc83a680a700845e98bcb01e207f43fd8007040a06c45ea8bd1179e123c1ac8a8700a62cfc5558b6d12d205c43e18c2d02b21f3453b887305ae2494030806d124a2f4c4c288950d522db455581fd16221fec47c8b090c0614fc3388737036501b6526805f0b4a212411f86031541014e5e98bcf17a20d642478bcb03622a1c07887fb000e08140108bd500da293459c804b14060fc402984c10b06017c2aa83e1071221cc54f802f14ee1d742f28b930cf9014e77e900300da3e3c6b086271c6a094c07886f117ba38f43288de9000e081417c81b117a62f5431e8f63179e2f443208f131e9a1b1436484830da606f45e98bcf17a20d642478bcb03622a1c03680071406400c04685e5167211c452683f307e23e3c5e08d610c4e38d412980f10de22f7471e8021162219441028bd50c7a19047898f4d17f62f1456b83470a7e025c08f82f70b1e016c4af82eb01062f2c16a8bd3179e2f441ac848f03622a1c5ea800714062fec5888bc5026e0d1c48e8527149a163c4af808b00a60d042bf82c7098a0ffc3b88a89153622c458e81d116f5020e1e780fd068209ec1c183b109a609045ef808303bd02365e98bd50c7a3d8c7a68f13179e2f443208d610c4e38d412980f10de22f7417c86c50d92120c3698f8f1c7a008458886510ff637a45e58007040a06c40c0808d1ce637ec57985d90f3609f20dece73036e2bcc6fd827d0bb224c20d9c68f0ff1047e7b186271c6a0be436286c909061b4c6f48dfb0bb2047c59e827d16821d3c2638e4880db2f4c0108bcf17a206c4003820500da13040d9830907e20fcc02441b397a62f540788bcb00422f3c5e88359091e06c45438007040a01b44f087fb12d205c43e18c2d0f9a29dc4398061034a068c1a5852c80db400c0108bcb000e08140788bcf17a2123c1ac8bd317aa18f47b18f4d1e2619046b086f10c4e38d412981fd03622a1c0d98e7303aa1b2424186d3036e38f43288de91bf617643cd8bdd15e627cc3b4806d1af2278477e8a8d1eae3db45aa831302a61a8433d81130aea392451a82e71816))) (q (q (ReplayFast.packedGroup 6 0x2d340418439010a3f4c07c80851fa62f540398bd30872000c6fd8de904ae2c543338651019635e45a68083179e2f440888efd006619044f0863d1e9a01247f1863f1ec621fc5d186fb16e22ad455b82411e2639cc3648af31632220c5a4876905fa1ba434b8e491592278c3d68adb1eda2d5450c811f01763fe43d0830b0d4219ec5ad8d6300b229e436d834881f307bc7248ac916e61aac58c80f91ce61f7c6b180fb168222343b482fd0dd2044c1718619023e28645aa8f6d15b61eb478940f99bf637a412b8b150cce1944041863f15922dcc5ea8bd3087218f47a68f6313c622343b482fd0dd2044c1718619023e28645aa8f6d15b61eb478940858872000c6fd8de904ae2c543338651019635e45a6808302223bf45ea807317a618f47a680491fc63d8c3fd8493041607cc34b8f131ac639cc724808511fa2bcc5ad81db013a19ec7b686a116aa0c2c0b340cb979e3bf40198bd106b219045ea807317a618f42278f4d00923f8c31f8f63000637ec6f48257162a199c3fd814b1ce63c4c3648b19087212c40fa80f917aa01cc5e9844f179e000c02481f5096210e431e8f631e9a2f443208efd00663c4c3648b19029639cc1ac8fe30c7e37ec6f48257162a199c3fd86510926082c0bd8d6315e617644418b490ed2044434b8e491592278c3d68adb1eda2d5418986e902260b8c30c811f16260c2c350867b16b6081406540f99fa603e42b88bd5174601944b68347133e1c9c34240f982f62bcc4418b490ed20bf4374811305c6186408f8a1916aa3db456d87ad040a278c07c8e490196073a07ccbcf03ea04dc3a2825881970e1c34f80f880e72f445e7835904762f445e7835908de15bc5e78efd00662f441ac864108de012431f8f6317aa000c6fd8de904ae2c5433387fb0ca22f5c22784a7041e21fc5c6833f065e2e8c7a784cb156a2adc7e9885d0482178c739807317ae2f545e8833f10fe1fb42538ab517462adc1208b8d0dee07443f98697022a24f410b889f0e9206d2039cd79169a020c57986ab00e6123c5e7854906b211bc61a80cb0a8a1c8403e88e110de015418b8263126d01ce7248ac913c622340488073089e3d3c56d87ad1e2501ce03f8f6d05fa08445aa8613148501265ea8bd1179e0124239836f042a08b41f9896e809311cc5eb844f10fe0cfc5e987ed065e061c2f28b6f072e01cc1f48048827f056c09f8bcf06b211cc09d83c309fa09f42fd427f914612e213ec0410ec909662f884b1093a17a45e7835908e6208c43783511206147426f84e506e90916548824484a32f3c2b28bb2849f24dc5e7835913ba06c445d8591160e04ea124c2bf1505091638a8948846f3f8c7e98439046d090649c88ff0e1508de50c85c881970b9c60280cb094104665c6887f0dee0462105cbd313c22dfc3e88927041508d618e8bd8845f0a9c3d1422d8c460122113c7950515086637a8276842b26f41928584842711d43b4821280c3018472442138e0208467f1843901e105ce5a48172841f2e8c24b420b97a629e42d38a7683e724e443c8ba9162207cc385420980aa1b0a0fecde90f2507d624285690c220fb20f9cba90e5a1cac4b141ed90c6269a0f1c1290275077e27e813a8247260c20240fb9af2044431940f99af203ec07c82ef05be048a0eec7cb1381076e7a6888d0f5a3d3435e81f282ff2d340de4061858607e41bb8061068505ce0bf8adb02e506c649b874282e701fc0d8416390c6215c3478aa8823305cc0b18141128604620e8cb8d0739073e3798dfb1bd219445a68ac8839319440de417592a205d40fa400b853a002a0afc155003e006c2a2815e837b244c49f873f0d0106ee5cd81fc82cf2c4c0b341b7865e15b451886e283671da40d84165862605920d6c4750359054e3fd815314fa13f41ca41b188ea1c04078409d8be61a72045c08b13a60272078ca1911ee03c408f8424835b1da4374870101e2286408f8a8082cf0c4c0b341818f862f8c10b41198eb6085c3ec88de817702ec08c82e282ff3d8c04e417d891a1b7a0bdc4c7031d05de489878682cf1bb420c40858c4e078431d8631010a1b1457986ab01222204446416596261bb4089822f0c3210e408f415f8036007c13f41538d120a4209bc58b05d20b6208fcffb04a10466801864c8227400c3f040f1a0061be205dd0030d5d02865af86be813b1b2c35f409189061afa046cb5f0da5022e36586d4810b18ac30e408395a21872038c2f103b20aa2036c88517ad018e0d68bd280c3008c124405f85ea14da029cba5023100de5cf80368097083c535400995360022010c35f179d001e0258021000e2f3c40c8bd08097189400340379646196a017c71d121900865e5802f00422f4c01b809117aa2dc40038b3f124e1b6c0d88bd1179e123c1ac8a87097a0d240e487fb00b229f42d38a4d09fa12c40ac87e8806f2f4c5ea863d1ec63d346b08627005e37a4208863b00a619446fd85d915a21874318804b1ce62bcc1828abb09061b4c003803708723f4c01081b117a23f8c5e782050a5a07bc1f883f3125e01244f990030ed20bf437487e105c618642de8ffb14322d547b68a8d1ead014e00381b1179e012c0364037800e2f4c5ea81b117a2123c5e78359006e2f2c5438021005e249c3fd807080972f3c5e88359091e35840178de908222f2c0108bd30362) (ReplayFast.packedGroup 6 0x2f745798f4d0ea2278c4f9876903aa1b2458c8a8714ba358c77e874f0f5a1a6c56d867b1eda0184350806481d303a41ac8bd081d30fc41f9800f115e228c3128473011e03a41c380eb091e2f42075c0971272173c3fe83e707ea2f045e88317079e009c1a5807d01d62c4445540f597a22f0418b88ab079e01f4013834a81d3023c00783f107e61ff445188af07ce0fd4161862505e20b7c17780f501d201f41a58027022d03a6047809708e603ac58884fd139a27542e780e8822f27f45e840f5891e2f42075cbd508be2f4c5e88bc104e20c5c2c883cf10b2017442a8863068e01c429f83490bca22aa038ca5d14b62c02007c3f3040a03d400786ff00e212b2067cbd101d604244fe407388e60b0c2a78c3301c901c63ee80f50c4a000c4c382eb121e2f3c4078473022e08141618bc100e2189400182c3121e261c17880f5040a0fcc00786ff1192045c5e78bc1101e11cc5ea83e717a60fd4039886310be218443281650932117c01b8a59150a2f440678b7b02ba0c5a0b2c62500060b0c487898705e203d410283f3001e1bfc4648117179e2f044078473044a2f541f38bd310c6217c1a38bd1091e2ce418b80cf175224ec4db818b129101ce487880f08e623245e8848f062e033c0478109138e153c020803f10e901c603983f3001e1bfc46482f117aa0f9c5e983f50932117c01b8a59150a2f4406783cf00ba1d5c03887d50b222c744318861082a2dec0ae407380e601c426d40738fba18944c3890f101e045c1788bd507ce2f4c1fa886310be0d1c255834117a22224247807282bb29dc4db40e996a20f6c33f40cf97a223242e7820d029e12b42a281f70fba13d407480cf00e701cc1e7411797a20d645e740f586962f3c55e8bd0817b02f407a811717c1056e5eb81451345054e5eb814508a1049e5eb888f028a27b45d3819c815702ac0ae40b980060b0c04a8bf3028a054c05c81531746000c161809517e605145558bcf02b6081c5fa824d024e087c35483d482b7054c5558ba300060b0c04a8bf3028a02c42f2865713ee2f5205cc1550bc2274411e80b9040e07e4140893d02ca056c37a8bd482cb2e8c32c89f717a9056e2f084cb04ee0c9c525415380060b0c04a8145091e03e40aa85e113a208f410381f904060a041328783059a24f4317863910022f5410f821881f7036c12986f317ba07545798abb023a03ea093c09501622d1c3bf870d0b2e049a0a5c003000d05165c68bd482832e345ea413f979e3bf432080330d91047e3bf88ed03e104761198dfb0ca205fa08dc01917a20c5c01d847312520f3a08cc8b90f6503e61008a2c819738d43288786816f38d406d82530de62f746fd8de90ca22d340bb40b3974a1ab2051c08f0212037a043c9b704f1020e23780de80eb02cc051406f9bf607f2032c30b02c901865aa8f631ed9012658c81b2800701243128003089e2f52001cbd5179e2f441ac80490c4a2f5c5e9832f0006123c317894100c221fc5c6843306ca178c265806509fa01243128bd7179e2f441ac848f128218bc5c6836500c210cc5e9887f0bc6132c23987fb058622944538a0518660ccc4e388ba80cb2f3c1ac8bd308e601243128bd70c2e0de430a860d11d602dc1a183c50f0a01d2030cbcf009218945eb8bd106b2123c4a0862f052d002658c8b490425000e0018bd30baa2f42001cbd5009218945eb80031ce61eac392862f047207fa001c439000637ec6f48257162a199c024862517ae2f4c5e7832f0ff619447a7828f08e63bf47f186290c5e2f5400480650282056c46a869310c62f441ac813f0c7e01bc6b185d9010621fc4a18af30b7207b442d8f130d563f4c58e87db1106018437b8bd710fe2a444fb84a70fde046c55a8b6b044e0f42030cf8f02e61eb44f18061159101be493815280cb01243128bd7023201243128bd7000600246fd8de904ae2c543338bcf0ff619441478efd0c5218bc5e883590c8221fc5c689430dee16e47e9848f128210cc08d836516d62ad455b806f009218945eb8bcf08ae107426b806480df3e3c03785d91ac610fc493852b010e01b457486990d0e1d1c21d8a890f221e22037cf630ca63d3c0418af30d562c6423a82110e021da45a488831e2501265e88bcf009203e408e80cb07e20fcc1b382c915f60f4c613821b028a1f7c037411d97a22f3c23e406f979e01bc08a40cb81f2081406580f900920b244eb811c819703e402482c901962f3c5e8847c822b2f3c239803f06b228a2089cba3048903ee4f980ba81f301245e88bcf08e600fc5e78bd5089e06dc5e940cb8b6a275a05dcb190359012602480bb040a2f5a024c0bb17ae2f3c5e8804917aa12c41ac81f50fb2217c3fd81ef16b2032c038848f05de0b7c1e788230bce171424e40cb81762f5c2588bcf03ea2f441ac847300921fec59b8a99008217ec1e383c505660afc491849d02fa288205dcbcf0092032c5e88359017613f409d8bd510fe238c114874b02322e34178893d091e2c6a065cbcf009208a45e880bb06b213f409d88bb186a04645ea40bb979e0d6423987cb10be08a43fd81dd051a099c02082d70f8217ea042c1f101820e32039c5910ead01662c881ec809301245e88bcf184d01265ea807317a618f47a680491fc618fc7b18bd1000637ec6f48257162a199c3288bcf1dfa190401980cb1af2)) (q (ReplayFast.packedGroup 6 0x150c3fd80070d2e05145ea81950bca184c0b585170a2a16442c5857b0bf206cc0958205184e15ca063c0c1019a07d427b84fd000638d400386971c9207fc6f48257162a1d446fd800b1ce60fc403282890ff610e4161848f1fa605141f28f4d17a63d8c5ea80c3002e071c4cb84490562081c26682ef0bca13d43098159044208741338e5d10be218c4f186b9018e13f47f1863d0fba20cc28b853d035a08147c78c27138a02ea063c19f035e067410b83b1000a05941a181f70206031c3ab85910a36145c079816b02de17e2105c1b7184e2f3a102c14503720a4a0ffc021000d06ee414882f09fa05640dd41f583ea001a0fec05d17e107d61f28bd307e205140e3833502462f3c6138bd083e7207c2ad41db810e30220dfc56d037d04766f4811c838f0fd43e2411b8036046a074cbd5079a0d8c0e3814508e62e743228bf90bca0b0c50481db01d107be4518c308007000c003406580ca2f5a0f6c88f17ad04fe09f8bd68197032c5eb40b5816a2f5a0f3c24317ad05160a28bd6823304645eb40b381662f5a089c11317ad078e2ff8bd680a7014c5eb41e183ce2f5a0eec49517ad076e2928bd683af0da45eb41d183ae2f5a0e7c2e117ad072e4d28bd6838f2dd45eb41bf94462f5a0ddc83717ad06e61eb8bd6836f263c5eb41b592ea2f5a0d9c8b317ad06b621e8bd683471c445eb419f856a2f5a0cec3a117ad062e20d8bd683132ad45eb4187994a2f5a0c2cb3b17ad06065b48bd682ff22445eb417d93da2f5a0bdcaab17ad05e655b8bd682ef001c0018203178d058e190854681b3001c06c89b503c5038623980e0803309c400c801d0b0d04be4df864682172f3c239805e81d326dc0744087800630dc2a24063803e006c192827880a304bc484812f040e30c40d2805117a2068c314836f046901460078bd7028a04bc1038c31058623641308003033e29a45368a6f14be29941778051025e081c16188d905e218a44238c310ffa05e43ea871d17a605dc0078a6914de297c2578bcf08e6042c4dc80e917aa021c2f28331125a12dc575816280a3106c00088a30112191c0318bd3028a2cec028834117a20dbc2c1888904f62f3a031c92d00c606e40df85330f7e1ce414d83030e5d058e0b1834682ef003c0bb800f025e081c61881a3034a0b0c001831d13a213bc4c986b682ef264c5e9412f825e05140078bd682e7148409080e08217042c47741718d460c420b3c6511bd2095c58a8dfb023a06f46bc8bfd0bb1059608588f282632f4c7a6863d031101460288672825f04bc2398bce825f003c5eb8a6914de196455b8ab50586067451e84cb0c8a17940518bcf01d32fb450280e8820304c4097810082bb157c5e8414d97ae2aac0ad4147858613b427783250efe22f40f841419af204440f04047808e0134072413f93ca2f52091cba317ad02c60588b570cad045e323823d0bca081c32240f9838e072c28b40b197ae081c0a2859681530b0c5e980b1015101d627e8075179d03d61968319084503ae4fb8bd681d315745f740b5828202d2065c88f0282191205ec2c3075d02d620d86448163025407c409795221a4c37b878880fb00fc382836680eb0d6409d400f801e001a039c783149901c623b8230801f003c3128bd108fa2f3a007c00f179d019671a8dfb1bd2095c3288c150ea20a745ee8af3016e0b3c7398d79030a1d3a030c9130195003e258800e804b01d40aa8720801f003c1f883f317aa0f9c1fa862500c20194226845500e60e1c17882df05de025c01285e50b96171c2d08367115e2c443fe8bd317a201c44118a79037625a41e781710f8601740c0885514fa1d5449286030a7d009600182c30c4a01cc1c3806508aa11340308473001e081411f80b100fa0d2c067802501c9025e00182c300ca1154226806108e6003c1f883f3144e173c08f8025138e03d2039c06508aa1134030847307e20fcc00780030586025c05a809700ca003c22a844d00c21ff4001820505862c445e8807300ca0fc41f9800f17a20d9c58882a300c22f541f38bd307ea18942f285cb0b4220ac0388a7917f60532039c23f02b201f4039834b0212009c4fe40b58b9e047c01289c701e9025e03283f107e6003c151806106ce2f541f38bd307ea000c10282c30c4a08a40588a270bca172c2d08bd1105601c453c8bfb14ed01c61618c0110d6026411740658c4a309c5e84061801e0fc41f987fd11462f541f38bd30c4a03a4513806116da01946138bd080c3189400183f107e6003c457820501d2289c1b388a316222644114809708e61ff45ea83e717a60fd4088869f17a2123c1ac8b390c8202d403083470a7e01c452c859109560d0404f8511076a1684013850f028e0d2a032caab174623e42ff406197523f8c7898bd11c6a37ec14e8de904ae194460a8bdd17aa0f9c5e9863d1ec63d341fa8bfb1ac63bf409f85d91632244c065888316921da40308ba90c6a1ca41a687db13120192030cd79054a1eb456d80610d4219ec2e884c71c910196342865c80c33db40308064816b0fc41f9800f11460d9c45784730c4a2f4459c8fe30c820d642478003040a264471a8bd507ce2f4c1fa82c31ce60e1c4bb82df05de3924075853f147e173c0fa83b30a460554411850f172a02d409180bc81d72f541f38bd30c7a3d8c7898dfb053a37a412b8651182a) (ReplayFast.packedGroup 6 0x48a0bcc00f02f106260078188808f003c02340c3801e030a058c00f01610196007806483a7003c0f6413f801e04fa065c00f019502d600780b4818b003c0624117801e045a034c00f00d10516007814481cb003c07240b3801e02ca089c00f022507460078210839f003c11b41cb801e078a085c00f021503c600780f0827b003c09e4053801e014a036c00f00d9072600781e0838f003c0eb41c3801e0742022c00f0089070600781ce837f003c1fb41bb801e17e20dcc00f12fd06de00781ca836b003c19a41b3801e1b020d7c00f132506ae007844e8353003c49641a7801e06e20d2c00f036d068e00781b2832b003c0ca419f801e1fb20cec00f0d59064e00785968317003c22e40eb801e03aa0bfc00f02fd061e00783cc830b003c32f417d801e05f20bdc00f02f50606007864481db2f4c7a6888d0271022e04580ec82eb20345e5416f97a23c4c0b640978f1a025a0b6cbcf1dfa22a20b5c4bb04dd04e609c8bd4818f052c71a80c6809f3c4c79383b90386013c5d840fd80aa03f20b2cbcf0aba04ea0adcbd5029a2e74054865f17a20d640a383cd028a102c1dd8a051706123a01bc0a9001e00dc5d4817d02b501260548bd51ec618f402441539bd2095c3288c14829b003c0038109179e2e740548007079a0514161859701ca25720a3c0a9173a05ec4be8152827318f43374133911a13aa046cbd51ec60232096c15705a226c4474412b83b2074c15b4127862e09ec50d40918122274c27541258c3621da050c6510549023604680a10c7a26b2076cf4f1ec60242054c0a917a1031e6f484110bb20722054c00f17a601a45e98007179e11fc197884d012a0d645e78bd3000e11bc054886f006a03b405d4047933a031c0624039828a26740db8a67018e0a4a016c2c3008e0f3c01c802d0175047e24c8a91097500de0c48179006d031e09c8133018d046e05281b0806f23fc01b41199bf6194460a40e99682194456e40df83be2c0203cc54106763022038c14f0e4100f65808ae716962bda01bc03d079a05140be81950bca2ea42cb84cb024e00dc5028bce806f00f4038800717a2123c5ea83cd175205140be82c3032a17942cb81890996049c01b86a714f2284c0518bcf13ba245c1ac8bef082a16440d14037807a01c45ea83cd028a05f40ca8181097e037c5d48a71150a20145d480370a260d3c3b38a2e80e32f545d48145079a165c0bc817d032a298406281e50dea28340da403d979e2f445e980df00e21c3c1e68ba9028a17840038095058611bc207803d065e1c344268bc101ca01e2038c07114ce077206fcbd1000e2f3c3148373095e069407480a880f321c406f8c010e6601e40a786131155042e003824f17ad040608d8bca816304fc00180b081df04b4092810081c303845e540cf81de033a081c1db000d025e4a1809680fb01f45e540fb8006051a079c003023d03960c38118819b17c43d28bd6818f05142e04025804a001a062c14503cd02a600180a88187235c5eb40a381462f2a041c083179503060fc824881770b0c07240b9828a16aa038cb9d029901a600380b917ad018630b8070808b05144b24041800630da008c003157d00260018e3504a60a743be8dfa800300045e840059c6a0182000c821000200143148e7307ca2f4c5ea83f10c5e01a471a8dfb053a05140e38335000e3f4c22b8f8f0c7a3d347b18bcf1dfa008432080331bd2095c58a8bdd15e61aac7898883001100161f28bd317aa0fc4000862f00d238d44108dfb00160a740a281c7066a001c7e984571f1e110c31e8f4d1ec6030406683cd12ca0eec1618613000a37a4328811904ae30546b180a317ba17641ec89130f0e0c1477e810b0d5600244418f12800b0084003400190422f445e7801103ea033440783f1079a123c003814507ca2f4c5ea80c1018a00040e38473184e17bc4ec897f0bca0b0c36888ff0c262f040df8119136e181c18b8547142a001403a85fb02b201740208825049605d43e140118022001c16180450a42148c1a180e1179d01160fa8f6307ca3d345ea8bd30c7a39cc0018e351bf60a740088d630dfa2f7457981d515762c6478980070d2e0fc406080cd09ee2f3c71a8dfb053a358c37e8bdd15e639243a88fd30c7a19042b6855d0e9e1a044f9876905fa08dc5aa8f6d15b63bf43d6401183ea10e47f18dfb000638d400580070d2e3924739848f1fa62f541f28bd30c7a0fc40a28f4d1ec6030c0628001038e07fc6f480650ff6095c1448b150ea200442908045000e0044291852106861fec1f28bd3018a123c54382c307e205145ea80c30002071c103817f0316082c15986870a620bc416f82ef08d628240918a3d0496064c02e8103076a0ec42c889e910b2061433a81c1120101160798591076a011455d805d050a278c4f980c701763e3c0dc8123052600bc03640f387e2071c247800717aa0f945e980c1018a03340798145032a060425f87fb000206e40918037052601b434385ad005e2a144e581fd037606b4492876681e7309c5e740c795de2bac366401183fe1fec6f481f508723f8c0018e351ce6123c0038fd317aa0f945e9863d1e9a3d8c1f880c1018603140668017002200040e384f7018e150c0d381ab035205b4251831501e605fc0c58687041614c40d98d790b2203ec1da8f8f00ba28f412540f389ee)))) (q (q (ReplayFast.packedGroup 6 0x84239803f00560d640f882470bf5005e177861f0e990056003800100262f4457d85e502ee00840f84013840206340a4400d867a12cc07c400b800e2f44005862f03ae048c0298bc3002a22ba005cbd1091e0004011801f027e05140d980690b1e00343b6800b040e080c0e081950bca208450280ad015e184a005c00b1ce639240018e350002264435d8bd1027e06cc2c7800d1af2036c129895915e60a2455d8c2500d23d347e981351bd22f547b182330c7a2c643a889e313e604e417e81d116aa1ebc7b6400d800e000c0058c251ce604fc0d98fd317a23c4c7248e350002264435d800d040e002405e895915e60a2455d8013032e02243c188af067a257a009c00700d23d3400d801f0a72000c0aa813f05860514323823f0bca06a47f184cb013e0d0426a816d1f1e0122006cbd5000204fc0d9814503260eec2658a05179d002e000813f0366011406584cb0bca28145e74001979e002c0008bd1091e0d645c1400b800e00045e88301000e0424001808f17a2000402d82eb0586123c083806b0c8e20843bf4001800e013c054813f001a18bc0d98fd31e262f440018e350ca239246fd800b053a009c6f4806504ae30540c7830515763bf44418bcf0c8200647a6809508fe0cbc2f08001000e2f3c00c8f4d08fe0cbc5e8802f10ba005c7398e49000638d43288dfb004e37a412b8c150ea21fec08e89e31af221b456b894300b209c2000c7ad000200a42118807002500060038bcf00323d3423f804f015204fc006862f065e2f44017885d0bc2025400087fb05860c5c138854510de16446208acb01e600f41fe8223018a026a017cbd106b22f3a00ccbcf17a20d640548e49009e000c01380651c6a37ec005829d0ca237a412b8c15031e0c1455d8f1317a205b409f800d0c5e06cc21c8fe31fa600bc0038bcf002e39cc72480031c6a19446fd80271bd2095c60a8751009e1fec006862f17a202a409f805f0f5e031c08e89e31ac635e443681c3091e031400c85870b22037a02fc007015239240278003004e019471a8dfb00160a743288de904ae30540c7830515763c4c5e8816d01222f3c000813f001a18bc0d984391fc63f4c03f82fd01e205c433d89dd08e6017c4cf8039133a031426580b50446179407a8317115621bc4e1405f800e2f4405489dd179e005c7398027000638d41618e4900be01d41a188bb050a03844a7869b16aa01bc7b68d7902263d9202fc007179e11cc5e8848f002e39cc02780270ff6003431780a9027e000c71a82c31c9206b42c98591031205e400c894f10da028c5aa869b14f228f47b6806f14e23d945488d78805f3e3c024400197a22f3c000831a802f3bf4003800d17a20aac00b8abd179d005e0038e49009e000c01380651e26220c00680370c3e185c5e8848f027e18bc06585e5008a0394265814d07b23e3c71a8dfb00160a743288de904ae30540c78305157602a40d984391fc63f4c00b8bd106b22f3a00bcbcf13ba22ec00c8473115615ec0a7808d002d009e5e8802706b22f3a013cbd1005e003430f8617004d00d60008336805f001c5e8880300421dfa013c007179e00fc239805f0bf500360068bce802f3d345a48048802b005c0008072802725cc045847503a204e4380400d800e2f4409f8145184e00dc0918027001a0054111820301121f8c06287fb005e001c0018e3517a2309c01b80270406002441c800d178637ec02780a9035e004c7e98e73024639242f2817700ca054c1448abb0ea22f042d98bd51ec63d3431e8097163227cc09c82fd03a22b645aa402f830206a40bf81890316001c1778bd10586123c23983590056033c02f80e301760f3c51e862c804f009c5ea402b8262001a013c00717a2309c0918145004e081c10083bb024d009e0038bd1184e00dc16182af005e00d40158027091e11cc1e789c7062d00be003800317a2309c01b82c305660bbc15780a9035e1ccc0178c3d178211f4449800103e2053c04c89d116061e8c0df80fb037500be0038bd1184e00dc39982c305660bbc03d805f005e053c0f88001063500be00380a9035e1fec0918bd1027e0b0c0a286010686181c247835901c202c41e781a700ba062c062802e826317742b48060824f001c5e883ad091e11f400081f101ea294207dc4a307f103d600384730586023c4e3803501e503b65a685d9036e35e2046c007012a178418e84c3021a03d2027cbcf02ce013a03dc007090a077202fc00700060b0c093404f800e000c71a8dfb053a078c5e781c5006e39cc2ae8efd006604fc16181451c9218a4239836302ba09840d08de904ae2c543a8818f15e61aac5e88f130c82017c0b2848f08fa16cc441894f10da023c08480011e9a02344f1877f0fc62f547b187af01da1e7c32382ef1eda09ec141807b16aa1854115889b062603ec50b85791fa60d0426a8d7900de013c0988a7b027907160038629184e2f420b3c0070c52059c6128001006e07120f2c5e50351078e0038bd104122f3a0d0c0070026005c10081ee82cf001c0d089a8812f00dc73980031c6a04744f180c702ce35e456b80971ac504fe09f80a883c30a5400341df8bd60d720eec5dd046102866f480a0836f06dc6b1415b801e056a0edc00f02b501260078048828f003c0a34039801e00e20d6c00f03590766007820a83af003c5ce4123801e) (q (ReplayFast.packedGroup 6 0x20a43ac875303c207e45dd8348803b001c000896101a2032443d800303f21ec200bc0070002004c4b080d10192034c24780fd014a21ec00b85e117a607240a2849a802f005c00080070fee12cc13a80030ab608fc3b7807502b2136426887c8802f1fdc00181d7002a005a00dc9b30001005e0008007091e21ec0b58bbd03ed005600080d91835004e00380010152075c0e48003002a005c0038001002a2f5405481c903ae029400981d3149d004e0008007014e0724001880f10f615140eb8157091e04b406483a300aa1ccc00d856b136a004a00dc4f903a602ca00bc961019204b40e98a4e802b000400380a510f6132c0bd801501522f540e481d70bca06e200ac0ff179d004e0008007076221ec2a281c902ae0b4424781b11812306c46885f504aa09741a081f71656045c26981eb03d2032406b8a3f09520e8c1cd8b94801f04bc000400b9f1e00260918007000200dc004800b05ca16fc0cd819717aa2a44179400b800e00040fc82c3001e204c012800b0082002452c802117a605f400b800317a200ac00a8007000200ac009800700020084004800b004a003c0fc82c317a2204c0208a5917a605f400b8003002a001c000800917a201045ea811f04d206c2009c0090016003c01b81f90586004c15984470c3e116400e8de904ae2c545e88dfb09322f5460d8a91003625ac06480268057001c0008021001e00dc0fc82c300260acc22c881317a605f400b84cb0a82001c0008bd1000607e416189dd0276156c2f281a8802b16440d18b0100ea2f3c4ee810b0ab614042f28014803b00045e881f902ae012c0c880188037001c00081f90586000c01687b080270004173400f800e000401b88b480130024005c025002e1fec0e540098012192c5e740098002001c01b81f905860024229883c8013001c000803703f20b0c0048457107900260048007000201040108bd302fa000c0fc8bcf08e600ac233861f001e1c6438e818b178202045e8854506360794005400f8002001c01b8025179e1fec015847314be01040108bd302fa005c6b180130bca30640078007179e0b0c00d801d0cfe0134070400f8a8a005401e8591001e001c000804103f20b0c172812b0b7e039c0e68b2a801f1bf40038dfb179e11cc5e880270e461c9c0c5800f017100560038001000607e4161833106561a343d840138002001c5e78041000607e41618b7902e6004c0008007000607e45bc8bcf058630f419587cf01b9004e01e859102021052004c01700422f4c0be8a7114f21a9c5e88007000200dc0128bcf0ff6358c3138efd00663f4c0fc800900422f4c7a680031c6a194473980151bf604645ee8af30d561a5c45a845717aa0c6c31e807d1bd217640de888d02661ebc03f82fd00262d547b18f6c804f001c0008efd179e00cc01b8e73000638d40fc800917ba2bcc35580251fa600847a68bd30ca205d434b88b5037a115c4468bd50636024431e807d1bd2188404e807f05fa004c5aa8f631ed900560038001006e0b942df81f9108e115c5e7835913ba010400b858f063615144578089002a01e409d40258002001c01b8a7280432f445e78359003f001c000800303f20254161864704d61cf40208317065e274423f8251003e217426884e30ad21ec40108c1a802f005c0758bd4802f001c0008041004a2f3c5e8899d133e005c094800303f2162c0138047018a02d426582230bca2814239802b13ba22ec0438035001500a60ab8018804f16440614025802e160c5e840219882162c0334017802e2f3a00fc001000e11fc1bc838e802f267c00b8bd5133a01b200bc047000e2f44265801708e6001c000804117a2306c09481f90586000c2fd803b0ab6021c0d885e5183a03340cc8a610a31005e00080070082306c00181f905860f241e383c5062e156c0438103036205542ee8a2506820e641cd88d10bea12a405f82fb074500560008007000607e416187b100760f2423985fa80273f4c0e7862f03a1002e0038bcf0016001c5e78155004a143c399827b10dd002e18b886f03e21ccc03840018152000400a800b000e00545e881450c522be457a81d90325002e005813f028a06bc0918039034a132c5e7819502aa007a005c00717a2002c3178c27179d002e5e78001027e06cc291800302aa3f4c7c78bd100d23d347248e350026002c6f48257162a1d444c886bb1bf60a744ac8065060a2aec010813f008a032c2658016804339cc4f189f3012211d40e887010f5e01fa00fc523002f17943904015800e39240018e350026002c6f48257162a1d4400089910d7637ec14e895900ca0c1455d87fb17a200547e98bcf002e01a47a6816f0122007c72480031c6a00044c886bb001637ec14e8959002601941828abb17a200545e7801700d23d340b780911fa637a412b8b150ea200dc0918e7313c61ebc03f82fd03a205c433d869b0e9e01bc6b18d7902262f5200fcf8f184e11d431781d10e0201fc3d789e301d203b47394017800e00042918bd106b200ac0018155091e04fc1618629041204142c184af00c600dc091805104fe1c843bf87e3044602242f285d705be0bbc05581a91046062c21b83cf119601743fc80e2802b001c5e8813f028a06bc0da862f184e2f3a009c0070002004c5e88afb02a204fc0a28015032a081c0c380170033001c00182c3179e) (ReplayFast.packedGroup 4 0x12bc0078bd500262f4c0e48187002a0b0c00340158356001c0008583002a001c000887b04be096c08d401597aa247c43d855b0bca067a009c00f0012123c049400f800e00040a6887b0152051c2a2880503ae003c16180131e9a1c3c2f08095010604340878015122a13f400b812906e2071c03c827516b9005e0038009000221ec48a848f180612441fe840301ee184c0fb8c1b03be190a00ac001000e3d3400780950a9a1c3c25a8c01179d004e0c380131bf6076c5e74013800e00045ea800f1ac605046bc80db0c76000c71a8bdd03f21944139814d10f6051c29c81d70c6204440ba891316e60c1400980a1028a055c57d83bb00ee2f1c0b181428027002c7e98fe303ae1ae44f98048801f000417380070002004c052800f000e00045ea80a7091e21ec00b8001000e1fdc053887b0a8a14e46bc80230676005448f8000802b000c5e783c1062e1cec05b83590012001c0058efd179e00cc35584731fc6075c0548a1d10de0ff43998f4d002a05ec0b78fd30091005e0b581f700120004003815f0152000c0e48bcf08e6309c1ac8a07004213f40fc82ab01aa07ec55e8084801f00040048007003a005c2658961021e034406480d3091e03bc0018c1b03f2162c2bd83a9001e207c50480f700c100860038001000608a43fb891d14fa))) (q (q (ReplayFast.packedGroup 3 0x1c000862905860dbc4fa813704c2160c2578c09020615dc28f8731024226fc16d830f00ae010c220400d979e056c000800703f20b0c172816902960adc006800706020b0c2c783590296003a006c04113ba15140fb87b104de05540448183001a0492007c001000e04ec60d84cf0e661344044801a800b02a45ea800f000a076c5e7400f83ae06140e9819c800b061c0048001000e002c009800f0006075c3288efd179e00cc1ac8c271c6a37ec14e84391fa63f8c09b801f05560b547a681fb157a358c37e8bdd002a37a42ec80050d5601240b74015800207e40144013800e00241b7848f179e11cc2ac400f801e) (ReplayFast.packedGroup 2 0x39cc0068de904ae2c546fd8667000638d45ee8af303aa003c317800908723f8c5e78efd003e1aac7a6804902dd003e0028001000e1a5a004c001000e247c00182c303f2002404489dd0f61002600480070002003c19e836f0c5227d409b881b03f20b0c00184af123e07c445180310aae03040f9400f8012)) (q (ReplayFast.packedGroup 1 0x4dc0258041002207e40ab8bcf022a0064239826d0a4605840c18ae510dd000e0018359179d000e5ea80a9030a003c317800303663f4a001c00b000a) (ReplayFast.packedGroup 0 0x5e8876f00060014000800708ee15ac0ee40058006185c000c001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000050000080a00000000000000000a0084000000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000050000080a00000000000000000a0084000000820000084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000050000080a00000000000000000a0084000000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 86, 91, 101, 103, 173, 175, 183, 204, 206, 230, 235] 0x840000050000080a00000000000000000a0084000000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j13.mp hpred)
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
