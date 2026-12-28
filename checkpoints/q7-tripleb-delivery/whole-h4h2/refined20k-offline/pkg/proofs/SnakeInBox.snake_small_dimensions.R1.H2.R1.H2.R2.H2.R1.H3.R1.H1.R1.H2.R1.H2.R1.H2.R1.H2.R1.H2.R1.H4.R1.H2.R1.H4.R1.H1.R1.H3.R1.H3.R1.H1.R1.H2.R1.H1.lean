import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc357f2fc)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xdfdb824c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x110197) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd259d338)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c63867)) (.fork (leaf 0x13623445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb2d5e2ba)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1822844f891) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xeb5cf252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3a472865)) (.fork (leaf 0x2022043f879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1e22c457891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x128820)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102175) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd9dac248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbbd702de)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc758723e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43a85d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc56891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe2dbe24e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x20230440841)) (.fork (leaf 0x1da2b45588d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd5da4346)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb6d66234)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12b826)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xced96242)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac678cb)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xe7dc8250)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdcdb224a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11018f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbfd782ee)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x87)) (.fork (leaf 0x1131a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe0dba24c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd45a1246)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c63867)) (.fork (leaf 0x19626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb4d62234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744c821) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xed5d3254)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121892)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622b454831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc33857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbdd742e6)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf55e3258)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x108a0f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x15222414809)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120810)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe3dc024e)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d432835) (leaf 0x133836))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde19c27847)) (.fork (leaf 0x1da2c45688d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4778e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd7da8248)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb8d6a236)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd0d9a244)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15226444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe95cb252)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12681c)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e80c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6704e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1a22c448889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4d897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe05b924c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x123816)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11a804)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239452865)) (.fork (leaf 0x2022043f841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c457831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb215c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12589a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x13e23c4580f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbcd722e2)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12222408809)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13a2644a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xc7d8830e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc56831) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4d897) (leaf 0x148689288))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe35bf24e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda19426845)) (.fork (leaf 0x1622b45288d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x124818)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb7d68236)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15629c51883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xf05d9256)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ea35462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122814)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea19431845) (leaf 0x129822)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a472869)) (.fork (leaf 0x14224447889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc0d7a2f2)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5702e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xde19c2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11620c05803)) (.fork (leaf 0x15229c52889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc658523e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c237c6789f)) (.fork (leaf 0x102a03) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2444688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb5d64234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844e891) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcdd94242)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1de39c678c7)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xe75c7250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622bc5382f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdc5b124a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x19e27c4780f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d88a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x85)) (.fork (leaf 0x1ca2b452825) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12d82a)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635469853)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc9d8c240)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe45c124e)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1942a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd8daa248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb9d6c236)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf25dd256)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd1d9c244)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1922a444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb1d5c2b6)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xea5cd252)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144681286))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdf5b724c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0x16224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc2d7e23c)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6d05a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1a228448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc3d802fe)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xdfdb836e)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d439835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x115197) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d239c53867)) (.fork (leaf 0x19623445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb355f2bc)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844f891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12a824)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee1d439863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcb58f240)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239462865)) (.fork (leaf 0x2022043f861) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108175) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12581a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbc5712e0)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf3de0258)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc758730c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021f42e83d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe2dbe37a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d432835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba15426845)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722844c889) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11b806)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12b8a6)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcf597242)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1b235c6a8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe7dc838e)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc558a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12223c46889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc05792f0)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5602c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1111a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16625c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba372)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2b4558a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd4da2246)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb5563234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcd593242)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c678c7)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622bc5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11d80a)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x19222424809)) (.fork (leaf 0x1722c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x120890)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021fc3783f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe3dc037e)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e2744d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd85a9248)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4888f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb956b236)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd159b244)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19226444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb155b2b4)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023f44087d)) (.fork (leaf 0x15e29c4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdedb624c)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a472869)) (.fork (leaf 0x14224446889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11e88c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc4d82302)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4b88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe05b9370)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b4558a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3ac738af)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x123896)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x112a23)) (.fork (leaf 0x1c22844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xecdd2254)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121812)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x118629450))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdb5af24a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf4de2258)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae35469853)) (.fork (leaf 0x10416f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1322240c809)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc8589310)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be27c4d897) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe35bf37c)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x114a27)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x124898)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb8569236)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16629c51883) (leaf 0x148860))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf0dda256)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x122894)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1298a2)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023c440871)) (.fork (leaf 0x15e2ac5382f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xf8dea25a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1121d1)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a626c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c6789f)) (.fork (leaf 0x104a07) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe25bd24e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb6565234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xce595242)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x107163) (leaf 0xe75c738c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc588af) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbf57723a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12d8aa)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c436831) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f87d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c457831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd95ab248)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba56d236)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f4768dd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x12c828)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd1d9c336)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c638a7)) (.fork (leaf 0x11e23445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb255d2b8)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b736c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239454869)) (.fork (leaf 0x1a224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc357f23c)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ea15cc43b149210c215ac2b50b5907760ee8a4703b10ad654085ae85631c4c38642af912a13a414b42ad8ab6144a155c5e702450aa61a489fc854b113c14fc147086d0a7622784368537386c1e68e1c8533051c21e413b9cee04ec73c42978b4e2a342d4429594d60d22149c63312450a460ac81d8851f1d840a681da851b19fc54d868085170d1c4fe42838af22a342bb4281869627f213ec9ff028e09f2088c11113f509f6226843884af10d44ff425184ae094408e427593ea17fc33f42738256177c31785d884e30cbc195812084d71fcc55687f684d31f2c4a287ee84cb11dc218426388f627144fb424f90c2093a12dc2df05c20472088c111107a093e4328122849b27d43448a970d05092e1ca89a30489092652686e6848f11e421842458f2a238445442439022205408f4241886208fe16d82d9023904464fd8839022220f211dc2c9058a047211cc9fd04ba06f211ac2cf059a0472119c29f054a0482118ce991d5106460c88cd4845f0644669422783223342112c191199d08860c88ccc829305245f5421b82922fa210cc14917cd08560a48be4842705245f1416782ce2f72108c16717b5083e0b38bd8841b059c5eb420b82ce2f520bbc177178108260bb8bbe840f05dc5de420582ee2eea101c177177107ce0058bb083db06545af41e3832a2d720e8c19516b507360ca8b58839705bc59e4187830e2cb20e4c1871655063e0c78b1e832f063c58e4165961e065c0b28b00838b065c57e403393d600ca0e0c36313f906fe3d688d0837b0d641a441bb85aa04720dcc5f90d0d06a634685e50cc506766748ceb0f5d064666480011995009e13f8027050d05fe4f9866314fe1982037cb35166e14a403789fa80fb14f403e89f682ef2ed40958bb682cf2f445e980e98c0a27d4074860713ed058e5f68bef02ab04044f9862b13e905265ef812f17c102c65d18ba1146a2de2048c0b11719002e0058b9d171a05140058193032a2e740488b4f16be2dc4005819502de2e740488b9f170a2e1c5bc8b6d16ba06745a6414596c628cc5b24091971a2d145138b46801706a4048819516c2064c5a981911686061c59981550292058c0b38177028a002c7538ea51585002e0058ad0828b051456f417782ee2ba20b3c16715ed058e0b18b068293052458b415582fe2c92048c195032605bc0c3818f16ea2ddc5b28b5f169e2d445a38b3f165a2c7c0dc816502aa2bfc5808afb15de024457641b9961e164c58541a9832a064c0b78b8917162de40cc8b7116be2d440cecb3d166a288459b419996f22d8c5168b64832f065c575812515d9065e0aa8aee832b2d540968b56832705bc0c88b4082df064c0ca816f02ca05545888b1316162bfc5808afb15de02345764195831e2c820c9c187165d06460c8818f02fe2c8a0c8c1871661063e58c80031635061e5938127165105fe0a4816f162905260b181491609058e0b3816315e9059e0bb816715cd05de0bb817f1d4a3a8c560417f80162b3a0bbc14515b905be0a48165160505260b1814915e5058e0b3816315c9059e0b3816f1d463a8455f416f80162b320b3c14515b505960a4815515e105260b1814915c5058e0b181651d423a7c55e416580162b2a0b1c14515b105560a48ae102aa058c74e8e9b1571058e0058ac682ab051456a41498292055474f8e9d157505560058ac882932b5c0a2c9ef15a5002e4f58ac48013002453e800a8287002453d800a8277002453c800a826f002453b800a82630024537800a800f0024528800a800b001450d8006825f001450c8006825b001450b80068007001450a8006800300045098002825700045088002824f00045078002824b00045068002824727c44f68a06824327bc4f58a04823f27b44f88a02823b27ac4f78a0082372774005411992b6002a08bc7c1000d04563df800682271ef400341118f76001a087c7b9000d04363db800682171ed400341098f66001a07ac789000503ce3c1800281e31df400540ef8c3e001a076c61d000d03ae30d800681b3186400340d78c2e001a06ac615000d034e309800681a3184400340cf8c1e001a066c5d70005032e2e88002818f154c00340c58a92001a061c547000d03062858002817f141400340bd8a06001a05dc501000d02e627f8006816f13f400340b389f2001a057c4f7000d02b627a8006813313cc0034097898e000a049c4c3000502462608002811b12fc001408b800e12f40024089800e12ec0024087800e12e40024085800e12dc0024083800e12d40024081800e12cc002407f800612c40004073800612b40004069800612ac0004063800612a400040618006129c000405f80121294005405d8012128c005405b8012128400540598012127c00540578936002202ac41b0011014e1c4800880a30e14004404f84260002026c2110001012e1058000809303bc002404781d60012022c0c70001010e0618000808302f4000403d8176000201dc08d000900e60458004806f02240024031810e0012017c085000900ae0408004805301fc002402780b20012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x89611283d51b9d08960988ddc84330864112819d19e908961f58d0284330f8c6884215842a08640ce8cf284330fac680421587c6343a107c20f042a0674678421587d633fa107c3e31a190836106820f033a33ba107c3eb19f908361f18d0a8323064410683fd197108360038cc6840b08bc10283fd196d08160038cc4839b089c0e683fd196907360038cc2839308940e483fd196507260038cc0838b071410c80951796083a0e2c16317e9065e0cb8215041a08145e4419782c62fca037c1cd079601bc0e48197038a0fb2236cdbb038236e21d1c1e3067e047c27183a2848327fc23a8240819304ac07d80e1019111ae09385190a250ed64fa868d076911a637786ed11a10fbe4fe835907dd118e1b0830c876f27cc34883b6867704941d142f982560be2032c12700f20192196c9f701b60cea194c8dd11be0cb419440e3825603e407180c8860f0c1c4fa4461912a0b72156c127055906a60d489f288bf15ec543858088bb076c51f81de82870d7c0a183e909291166292812d0e6221f42ac4439887227fa21dc43b13fd023e096808e88af1a0c4fa4455887227fa218c43113fd114e38589f688a31c244fb44478e0a27da222c68513e9110634389f4887f19944f942ed85da27ea21bc0010f1910d600287c48867050c24a435186a227f21a6c34d13f910be0968558885b20ec4fd42178002085a215c83d13f510a60018506884f04ac06442ef85de27ea178c2f113f50bd617a89fa85e70bcc4fd4425824e0192016c125005904a609489f481ef04bc07b4421825617620cfc19f13ed06860d089f68347068c4fb441f8cc627ca20ec65d13e510360a189e0840f00244f441d1886627fa0c7c1270a250516004849c812b081c04a8bab174216f45d14095881a07445c6814503a22e342068095031e2dfc5b381cd079601bc0e4819707da071457c8a1d15f505165bc8b7d028a063a04acb63012a2d92187cd8f061e364204ec09f013a047220dc7530a4e15f220ccc1f0d2a30821ccc3990239104e004849c837327d434681b8882327d4126837f0d22048a1f6c3ed161907460e88b94879f0f3c736440f879e39aa206c1d1172d01be0378b3887970f2c5a4440b8d0227d2164c0a302960b221ddce4712923922153cd3d054e34fa164c12705920eea204cc6f0e3231c2200cd8f10ce36421feccaf039632b21fdcc7d18fe31bc6388c63149e316a1fcc70313ed0d1e4fe834714560d421fbc92f07610fc64fd82bf06b20bd21f7c2bf06990ae61a68a5b068d099640b81fb84ca27fa0f9c36b06a1078e3178635023d072e0fd877513ed06660b0815f0239065629d85a683270ae44ff417793ea180c18f416f824a132a0b3c63f0c72047a0a4c5ed13e502464fb85fb0e261c1a005c3ef07e205240b38187179e05dc0f181cb001605bc0c9819517622e845d98b63033202445b28ba30ada2cda048cb3d16a202445b28ba30b0a2d1a048cb5f169a2d745b98b8501222e620e5c1cb16da07cc0588b8083c707cc05881e3170a2e6c0058bb287e3058c5fc43ef97f6302a104c16317ed061e10483ef03a22e6c0c381e3170d0fbe5d781d1172a2e345d68ba3146e2e820e8c18717062e040cc818f82ca2da20c3c16503962dba0b2c1d107de0fc40c3818f07da05921f8c06f16750fbe1e58b4a87db2c242768b0a800f32ec0038cbc87d733dc0028cf887c73414683826113f90f566e488951b950f464f98e3d126e38fa1e7ce69069e399a1e6ce8902863a2a0f6ce9100123a4a0f1c1cb16e607b41e58193169d072e0f183cd00de072a1e6c3cb1699066e0cd89f687972d1403e8b46878334dc6a58d4d1a7a34fc6988a631a4d0eee03580648773048c0968120876f134c33243b58bf21a121d9c00104b20eca1d7c7fb075d0ece10f82168763248c558891e86c71484373430d86c60d64186857c875f200409143ad925e24821d1c55d09a2132a1d0c795115e043408b87f0872703a403e870103350e461a5838b8ab6157408f438993ea253c13a838b0f520e221c5c33f0fdd0e2613a811e870f1f2c154438593ea1a0c1bf80bf02450e0e4558aa911590e0641b89fa86ff27d418f80cf0d050de615e82b302410cde4fb81a3033601d409081b50366282206fc9f70906037c168c9f7066e01d409040df93ee037c19d41bb85a206ea0d2c1a513ed0d9621b89fe86bb197c4f9435b86c227f21aac2e313f90d3e22889fe869716ac06183498b6e048a1a2c9fd01420ddc1a5434387ca0fa4504434186c207042bf433f8f8e1f2408f433d87560ea408e40c38b56030c2d3433b8356068a19bc19b03420124199c1ad02410cb62e585cd14150ca647188df11ba238409185c50b8e282a193ce1b11ca3872191c87b1102048a18fc67f13e90a6623c8298862b1ab43588a0a862339bc2438e70861f21c44368122861b148c4fd430b984a30e2184cc6f036231c2183c62304e90c1654185b085ff21044fd427d872a09f2160c38f05810bee4698aad11ad0be62f085d885ef17fc46841379ca204dc729429183ea0a42175cd8f06623642147c755051d0ba6161843685cb35846bb41319bae04c46ec42cd9ce60b3216ec9fd05a60d1a16dc39f08610b665348438859f1c344fb413b827639f2166c13b1cf50b2e46f88dd14150b163b8876d0ef20a444fb42c18896)) (q (ReplayFast.packedGroup 6 0x179612c825f0239176e0f4845c853f27fc23c829e85730ae44fe45bd974616f45d045d996c615845b245d781fe07d40f045d593e613443ae841c854701bc118820b0616084c20c8c0e85430a841518a088ba7111c55183f88ba3026c0f4845c8b9f27f412e8361052b0a5414045cd8f26229a005c23117f617340054231978605245e2406f93e601bc26a82308b9b061c04a45cb920223622c7c58f11ad15162a289f48b93047c30082728b8f16b405685a68b8b16e42dd8a0a85ff2a1c17f45c3824613741a545c193ea253c2748167021116fe2da852f0b5916a629a82ac8b4b1eb446d45a181fe07f40ee459b929e13a43f7436786ce221c4fd459989ba165e29d8296851b0a344fa45938f52047a2c8c9f50d1a17e4205458f821a23422c5c9fd04ce0dbc1a3458988ee10f22a4c1f50a91161634681228537389c714829b1c0e383a2bdc78f086d04f660f813d1841065e637872118e1059620c8c0f07f902c60b280b1032d15e668d8d308aeb307c3548c208673363c19c8d908ae702ec1ae457193ea17e446b80ed088115b66fd8e0e8aab15544fa4565838a08422a9c9f502ee180c2a94559988a31322abc44d08791146637872518e10c8e6c783231b21034622880d107f11556301894702ee154e057844084d7225426e826a8aa301f418e454f8246093c3d0885c8a9b361c6ce454b99ae08ac66c454981fe07622a3c41d016e107a2a2c94702ed150e6ff85419c26389a29fc7ad128a1fe229ec4d9093e04ec25181c5059a0842299c715024514a638a842e8a4b07fc50445198c46189c08f4517989a318a28ac51f031d144e000811e81b3229c06c88ae81df03bc06984528a2316c454585aa8a1f16d429885ac8a1b27fc0a6850b889e0742284c3f307c1141e293875d0af1141631489f2817302f405c857a859f0b3c4fb430d86c216d41864503886211e44fb422b8f2e08ac4fd4501927624a449244ff93fe11e40c944fd93fe11e40ae44fb93fe0d3c0a3836489f327dc0d580db072d13de194839909a6117a084c7ef0fe604241c2419f8c6218b408f407593ee06b403a819e89eb031406385ac89e718b417c44f18a4616d42be42b193ee17ec15844ef8bd2048a089c8ad0226229a167c52f0e2a0b3c54c8450873323844718122872f27dc0d18a2903490b061cb8398847b08f410b42a5858227fa01ec041007a10c20aec2a513fd056e0ae815b023913ae4ff844d02a20742272c3a7074a047224dc39d0933112c21e43f78c660fda137c567031d09b6136826f0239125e3d38436892b36746cf82eb1b0635946b744939bee3842112cde91b7e0892248cd951b51123e6b58d84891b35ac6bf448b9a863562244cd171a590f8e68b8d32844308841f1448598ea3222240cc75191d11fe15e8c5e88fb312462f447b98923192109c2131871105e6008c1882c7058c60943fd9802304a1f5c3d51c42126c70443d587a2126c70643d187aa0f4424c8dea87ab0f546fc43d187a2089424b8dc087a30f3c24a8daa879f0f3c2498d96879f08342488d80841b08342468d6c841b07242458d5a839306741fe8d44833b001c1f58d2e800f06740e4820d000e337a0cec19d1a3107261e781c9091232821e7c3cd090a322a1e6c3b9090231da1dcc2bd08fe318215ec2bd08fa312a15ec21308f630ea109c20b0426309a105c163041630520b1c20302c6300a159c2bd0ffe202415983b88437123c20b416582ca086a0cbc1651722065c1e88ba88407059410183cd172504de09b83ce894312841e744a5826e129226cc4a10949133e70b8e2c899b386471544cb9c2e38aa264cdf11c09131e6f88e02898b36d411744c39b16368a260cd8d1b4112fe6c58da0897b35846bc44bb9ac635da25ccd391a9d12de69d8d4e896b34e46a844b39a763542258c2191a45064664a8190895f325c0c844ad98da3202255cc6d190512a66208c548017002c618421b9722080a0b2c21b02ca2daa10dcb6716fd07b674081ec842339fc0f642099d023a120e2ce7f1d09025604a8c1a801702540058c1c830f071460240958952082410d8211012a061c5e644a9838a3022253c1c5180d07b674181ec827739d409d43cf9cca0f3a252ce63079d103e730840e8947397c20741379c7604da250ce39026d0fb671b83ec893f38d41f643cb9c660f2a24ece310795126e6fa83d58932379a117cdc7045d089e6e282268263370c09883d51ba104c60988dde8933125c24c8dbd07aa373224cc1311bb5125e6d384959b26124e6be84919ad212366ab848b9a820ff669583eb833a345210ccce5043108566718214841f338410743e399ba08320cec00707c60fac66d819d19d90fae1f58cfa87c70f8c684419199520642102cca50409073665181cc8443327c0e44007891208840038c9d07fa32c2003c007197d1226643848598e6120662e847f988e11f661b847b9846084e608820b82c62ffa101cba7032d058e1e881630426082c5e38ba50405058e0b18bf087a32e3c1e6cb6716f501be57d806e84632be403741ed846207b41e68e8e83db07b474b423184620f441e68e8c87a307b474a4137826e393c1e88e44826f04dc72c43ed87da39341e88e4287db04dc72b43cb8796392c1e88e40879704dc72a422f845e0f546ea422f8262378a113c22707aa374a113c1311bc1) (ReplayFast.packedGroup 6 0xb4c23c86ad93fe1ab421846a19b321a82144c289050d1b3615f84fc8d9718c470946c591c222ba361c4850441135626a89f28d83123424846bf91c218820dbcc6f036e31c21aac35505151ae62ec8b8d0b7a082a358c3330349080e2ec8202883f313c631841e85d311e417446af8cee34d20aec47905860572356ca7306c91aae35d86bd023d1aa61ca84aa840716f410140e389ca038a210c64308411a9e46a8aaf11ad19fe1ab867e86f334f41bc8d3e8d4b073463c8c8c82af34f40ab8d3e8d47010c0cd46a1826237ea0e6c2d70399088616b8220840b0b5c10244af85ae12ba0c8c2d70321067616b819c83930b5c0e4469f8bd20d222fec69f0bfa1c4c1cb469f824617f438a839685830b041f383e0814f029c1544543864e389a25dc9fd058e0d641c3409f83ea076201fc09f007e00b21e0c9f70ee2180c29785d282cf346c69b83c10966357c25d8d73097e361c2628d9d099619ac2a1853c80e701fc03989f509d2059a2accc7d07f610242ac465b889a11d4169814d0879137e4fa84df0cb51a7660f86af18410dfe4fa84e90eda0dfa34dcd3d101234fa20fc30918f103b62a380ed083d10ce22484328d330c9c711469789a2047a34ac00502451a362c285eb02fd01264fb81f7034201240cd468193f62184340452d87321e9446c446b8a5a11aa2b4c1e313e5159e49789f2899319ec53f84f085af326c31d8c98812b132404a827d182d025604a8c2c84fb307c6108c0f148630320c7cd5505ae354a047c27d13fd00e62b38569023d00be28e818e80570484199806d005e00e4015808e8d17249454e891c8cfb27f415f836f063f27f4129867c82cf27d40b3831e82ef27d42748176815f27cc26980ae8d13251c2c286290d151a1e4f9868d0d0b179c20f46838c06251c46842d785ae27f2340c79505fd02be057843e867701a419d416f867e05ba33fc35f141107a60f4809b03b519f61ac835082ef27d43b881768cf7148c2da857e8b2f223c2cb45a18142168219dc1e3067512b663781c318e10bce4fd82f314460bd2255c9ff089a193a21dc4ad095631bc6388c6718b6293c62c4427867a10c2183c49b089610ea117c9f512aa0c1a05ec0bd016616ba107c22f084d07360e6820e899302546174427884e132210cc4271c01085610a854b0432349233cc2151a4119de10a8d1e844f36cc11346638146198a31dc76113e503f62af80fc8c0b0b4c4fe451f81061812135c36f04d5140e2af87630b7216aa270c9ff0d821acc281426f8d7a147c13744c780fe131a216c4e10c75055e3ff8379101210b2032c15701460b540324675869e0d9220bc4a7082d174e2e989f68ce302841a6466f93fe0cf40e8466d814a0aa2335cdb1044d19a6274831e8ccb07ac0f38a088cc7029408e466189aa09fa32fc9fd06ea0d4232ec9f309a2184a2e0c5e30841166e4fa85c10b350ab628e82ac8b831e9c2e0465b8d2211122aac7a50aaa048a32cc4c7023d126e1cd839d0239126624c849b073604722e4c0a30849131e03980630d6a1722262c4c5098d195e6898d1a8cab0adc15d8a08805700a401581888beb3664098c5f51b5a04c218acc1f062a3082189cc1f027e308201dc3131af500e601b803b031100be01780390311194e2be8a7f0afd1616348858481db03b4091440d933a103215dcd3d057634fa15bcd3f056e34f2328cd3d14c634fa248c4910449193e4ff81d114da1152134c7ad04d106fe4a281be830b17ac49788a680630614018818a8c9727dc62c84090c93318c63c4645893e150e2138542866706ac1994641858e18fe227843c881727d42fc895508162a7c22245db8136176a313c9ff08ee051c21c43fb98fe0fec62c8c6289cf0e6446b416f89ce189c268816e832f065c22881228c77189c19d46399b62384c1138631884e37fa316ca5305e118ae3b583f88c47236454b88d28c4322a454988ae8c3f000c19a8120886f1eac21b461d85e20bd4035821d0239186e6938d491a26122230cc9ff02b2091a1a4c5b50691185e2d58a890b5d185627485aa8c2727cc2f5892f083918462b0857c8b1311342c4442d825e048a17fc9fb05fe10b229ec3bb0a7912861dd84a087ab11b46f2806f0a9608c41ea44c588da1312112cde508da089224ec3bb09390f461188de508da01bc2a583d11c2104c62368130894f08c425342218a960882003c2310a9601bc0038d32841f152c10743cd846201bc1e68c8e842b152c10a44b18a9612c20c3c231030d02561188094841b01bc2a58231041a35fa0cec2310a9601bc0ce447f846201bc23f43b9846201bc1dc41c980de08c42a581c91ab1058e037823102c5183e0378231079a3222109c23100de084a105c23100de082a101c23100de080a058c23100de02c215ec23100de0af463244a9801612a226cc3bb09b104de1dd8136894b0eec25243ed87760fb224fc3bb093d13266f284c8898f3794263422788da089a117c46d1b6e08ba2facde51bd9109e6f28dee81cb039421340fd8ea617d207cc0f901fa0472306c0e70345182e0828107023918261848c7c8c0f24a44968a0a8c0b021426d834a8be327cc1db84d30d2217c22fec7330e5e048a2fbc12307321e8c46a45f58eda18f43a6443f93e610fc2f8ca9306b90ace69e82b31a7d17be27489550fdd17b663781c718e1))) (q (q (ReplayFast.packedGroup 6 0x1502374cd1b0dd11c463848c788e1f136c2d8470d93861c2e4ff82d30d591c262048c5a8d6b1ad411040c18f46030446c45138a26198a383c8e10f462362277c4ef07051c164ff81590d591bee0458085011217da376c2191c2515062a089fc8da3126c36846b58aaa1212144c6b505110ece24d83b2879f34f469f869b079d19463d485ee8c2f137430b461b8df2194430d46e99a621762371c3db061231e236ac9ff071e15fe36a89fe822f27fc23a857e8183045c06045db829a0e9c1d285da8dbb198c16e409d93fa02740c7468399220812182c5c306920c1233dcc290de908f62f2823c8cc3110c21e45db8cc6076a2eccd470df1175e1fe830a82a305440a9811c84c309844fe457b92422a84492457386e6027415c45578616313a2aac30b08f915061b980a1057114f629785d8881f1274166c40f05990f4e23c83d2891712240ab848a890334746984441857e0d4220acd470df235ba208c1c3000a065a1edcc4f18b2192c631848080f732340e6404980f601221eccb79171a16f423f4237846e085a1ebc2530cfe0a8414243d588ca110c1b24381953226f41c043d38936155a1c0c92d0c0e0b2c4d688d6868f132c318854107a90b464ff849b09550a5614a89fc851318042e042878a6e09ba13fc489091509ae4df89f50aaa1a0a123c6b50d6e047a117c7951161089619f86ec804f009c2af80270ac20f6c4ff83d703ba05340ed81eb0c9e110c0e589ff004e15844f983d90ab615744fe82dd05a622541b7822513ea13a4314838884371bbc53585d683ef13e416841e993ea13a4117412583ee02840ec40b989a616dc22f40a98f3e15ea02bc11f024a0e8a02ac10d0df5014e26e80b90fe100d633281e4806706e44fa812309b61042013c9f307ae0f4c1ec83db128a27fc4fe80a90c761d541478a7f029a07a405281e100ae091c1b3843304fe0a1c0138055006600d410d864f05a61b8c221828900a607c420a4247815218ec1ed89f30eaa27fc0a681e1039627f40f48a7f07ae251433d864f09560b4c1a78449088613fc49789f7019a08944fa86290c061614220422580ae0f4c1ec83f503e208920b7c0a1031d043e030816e817f043c1c040ab85a6091a054c9ff029a27f44ff89f307ae251416984ff13ee1c141eb84ab13fe27f416989f3125e193c1a7843108ea033427f89f713860f4c1ec8945021a02a44ff83d713fa0b4c218847509fe27dc4e189f3125e193c221844907b2251405f894507ae12ac4ff89fd05a610c423a84ff13ee270c08689f3125e193c1a780cd07a60f6429185db0dba09ac05584c884d7198437440bf85f6134c05f83d907b618cc381853c817f151c2b9843f0bc2147405d80bf067e117c13583468e0b27d431481768e0707c40f381e08bb7176c26440a986ce1bbc330827f01521c061a4845e805f1b2401745738ae627ca2c1c9f311c6179c35380cf02fd15ce26985730b050d764f9869109a60d7234cca990d311bee34c85c2874324241d046ef86ce0aa2371c9ff08ea08f40cc8430805f14e401746dd85161dac369c89506e6170a2ebc3670501125e3c98496828305042eb4311826e103c18846c58672048419acd8f066a3642103c891040d1a66042808905f5170e2df85c28c3f02142e1446d9b1e364419c861f06450436041808705f503363ca86c48183043423640738182033403945d98112021c1a485b1150616fa0e1cc6f038631c22d4c3490a3e136c2b2ca8b0b610bee1cc88d905f61e8c2fd81228183223c4fa84e90b4e030419f85648aff0b4c0c94457937e06fa05bc0ad0afe026405b8456815b02b405d84568a1727fc163850a8b370afc11c456593ea13a444780c30b35152e371857c85130a241a8453d87ea101403844a38dde047a236c7f515061fe21f5c6b70b510f3e3ff812280df124403782eb1ac90c4609d82cd0ac90b5e7038e0f0d3108c625182cc844b27f4029867f050d014e4fe80550cfe28240298350831f1b744fe4167831e0c440b3406f831e176436982d7044a152c0378231079e36a2151c6d30bb20a8a1eac3110a790f2e36985d9031e0b5c1ea43bb831e1b4c2ec82d7077608c46f2846d0a9601bc1f583ca87a3063c36985d905ae0f42245c18f0915001e36985d905ae001a1e6c5d90da60f3225ec18f09790b960c782e4841b063c2ec86d305ae083223fc5d90da611fa1dcc5d90da60ee20b1c5d902c5183e2ec86d30c1d084e2ec86d30425082e2ec820a81631764058430b8da60c2a15ec6d30bb20af2254c6d30951002e369800b1882315a09dc31102750b3618882cc8df3063c6ae46f78da630fa37ac6d318791bce0c78d5e80e327f433f8a0906d20d42033c07100ce1722378c76b06920c142d646ef8c022342376c88f09c61fba375c0e9037d1ba62af83490b051b961548a3106a117e62fc88e30d4d14ce38985328dc70d9c13f46e1937e1a0a36ec37305b907262af888f0a1e170a0cec6d3031e17640ce848b07f6072236dc30918b1120663d8c4508f9042627480c302110df624081cc828b0df40a246d993ee039c1cb43fb9a4e1942188c3111cde270c7384311862227da0e3cc6907f5070e0e381c302411b5e23a89c30d051b560a684aa8da730cc0a78c348c1327dc62d8c670c111b464ff844b058e07421b0c9fd01360d8415446cf93fe) (ReplayFast.packedGroup 6 0x67c20e4413882615c213ac9f509d2255413a458993fe0e7c08b458189aa1602232c4650f0514e610185d685470a8c4f944b98a7227fa228c30908a227da104c0890102021c10442bd812a2fec0c3423d8d7612e211ac6bf13e5073611a81cc817702ec4f941bb837608f2109c1470b1103ee10982bc807f03ec01f42f18e4a27fa112c08b0ecd0186030822482a70bc44fd406b82a601aa28ac8150a2917ce2f989fe878f0f1c4ff473d8ed227fa14ec29d13fd1b1e36389fe863f0c7c4fe42d993fe0b6421842ef8e7a27fa017c815005d0a1e40a828681c7003c071406d80da0bba00ec01d003204ca351c023003e04ca195c62907590bce0e5876b0335088e4fd822306560bca311c39902461e94311414383d6050a312c7550c49011602286a28f37179c0bf4799932e26745054687925e0aaa077c0a301dd0e1614b85310709184e04486128a5b022404289470a59184e1a481230a6216ba197c9f30eba184a09cc13902fd08964a2822485e301b419782f082cb05944f9462593e6189434346b18d6227da08ac9ff05a61c12085c10b022a1fc22ebcc0d13ea27cc5fd84190bad0bde4a382f68f2f121c21843218f5e1eb4190462d9b3604c2177c9fb0c5a0bba2accc4d0c1231a42ac470981d2180c0cd46db8ac20a2a1edc89506990af610184a7182e19ec62782bd07b60732307c9ff089a0e3c0e8426d917a381a11ac3b90e1104f662d860e807f0474136803e80d7003411a806b084904ce60f8c2113e610644fa813d02650c2e3d6888f0fdd073610184a7182e19ec1fe830b0dc631141dc81cd0db60df2209c14713ed0dd61ba847308251afe2a382aa88b71e5435f414388b6050a3c8c36b06a51a6e03c869a8f1f24bc292478785ca12fa3c2c30d06a106be4fb814708ce06bc0d045258bce238c1c141f183e214922c5c9fd13fe162c1d582670752198c389458b84ce0dbc169858b0e260d442b583670eaa02e426482d30f0e1e141a7892f05551e363c981848f170c34380c89506a10aae1cc88ad019a0aaa2eac5d5023d03b607688ac83671d54380413581fe0f82099c135024103de09980f6820706cc15040fb820603ea3c4c33d07c105965fd8164887f1fac3f4877e8177134c22f80bb087d13de27b83290a46194a3c3c44d072a1e160a681d08f0711c4504414588e2051234dc9f708ee039c0cd460d93ee11dc30645718ae227da324c64900f5059620b867b02ca1b922f1c76b032903ee07d811c8973268c2f185c10a4e1d4c0748249034512d669384b9096a34f469f869b1a6a1ffc33b81970f0331e4102423d847a04723bfc8d915322352315c9f7137e18aa3a7c6770e9d1d9e04185e90ecd0fe610183f88b8b1dac2e145538b8a16b2257cd4b0979083636184090e7501be106806e84af27fc1c7847504ad114e39d847f08121b0a1fcc4170cf503be0ea80a5084d03164fa89f70c06154c1fc8453018a03ba10bc081064505864fe86c7095e1c4a0afc16102be06642f28216895f0e9c33142098a4612ba077c8d70b1e03bc09141ed841207b23bec88f0b8d169e29a85a68ef71eb444785ee8e130df438481cc82df05bc4fe45a9810616a2113cd99044d1de633182908eeb19e469a47739b36089a131c2630be50a6622782c30531193e1a7864e8ed3053414e44378f2610da3b3c6b30a661b9a37dc34f03a107160e282108d331a6437d476588c2198c4fe429d85860a72056c0ad0245192e325807a8e1f27d4056870e878f142c53a85f2877f0f1c1df84308ec329d40e8475981620ff23a7cd350dd3352c37a46c785a61d3a0fdc25b03f517ce163829c8bbb1ba46b744218d8e17742f984208e9f11d4218474d89d21dc42cb46e3988a313423d86e28e7f36246ce473d871e1134313473b988a0ee436186db0c1d00be2b1802e8e6b386c4728e1c8e2727f41b782dc895f048c127842e81c7057c00980e2842b12bc10a419183220852258c4af09611bce0c884b0841304ec10441c58276071225ec6f309791bde3798d748deb1bcc6b94095812a1bda102cc9304091b9661586f4890f270c24389f687a7051c1e946d18da227fa2b9c57313f90c1e18389fe884f109c4ff43cd879a27f21a2c34513f90f561ea89fe8b37166c4fe44979022125a087c063021d05760ae89fe85d30ba44ff465b871e196a19dc061067513ce38989fc87d7146c1f544858dca27f220fc6c70c0213ca1edc41f07b5088624282208c571804315426b93ea1da44df826a8c5727dc29d862a81971a9c06583828a7311340e8422d845a085a22bc60108ad145629c85148e631dac0e4440d910a1032397c6a711b227041c9471d9cba1c72307c60f04411cb64fb847903411cae3ab874f059505b64fb814702da068a388cc7906f9107e388841e8e3b36246ce866b041e1b3c38e47279106181a21ac24f073210d409145a9810a16a21e6c2c7037907361e681cc8e4b1134391c49b03a108963d682248b8f14ec4df85bf0b5a171c1cc86a711b217ec3d283488ae311e40fb426b8ae209aa38fc531085d0ab629b82ac8acb0d242b2834a8e3b381c6f98327068d1276185847a868b094c1a2448588fe0c24242431f858e0c7a188c49f093a0c4238dc85710aa234238cc537056910d63d2879508691c5e4fb89bf0a761dc430185d28df3352437c471385a6)) (q (ReplayFast.packedGroup 6 0x1d540e785e3004a00ec000802901460294050833d018a07540e9856b000a00c447081a507321dbc3b184f111060102018c6330052008c00d83830292178401883830bc204bc1a78423019a22bc19681b30f2600bc34b403183160ccc4fb802f0f3d00a649789f2800b04bc04280050e821cdc05d40058aca02640d989f2800303142b5823f13f6000401480050e821cdc05d40058142001404181c8805300a44fb8001000a08fc4fd85e3006203a401b81b1012e048c3c789f2806303140508001000a08fc4fd80a501460cf4272856b0062048c0df81c90232223c3b7850e823326ac3a087370e861d8c27887270761025e291869a806f07540e98396806327ec2f1878f13e500a600080050142029405184e50ad626fc04b80290ad60314050823f13f600043b580050106159404c81b313e500a609185fb037d000611f89fb0142028c05284e50bc615ac00081210052025c4df81670006048c3c789f2805308fc00081210146029427280a1067a07540e98031006e00a423c89f68053068c0748945040e235c01440978ed614f2020c72b059613c408d840c806f27dc00189fb09ca06c401b8172806327dc11f80010242000c4fd80a3014a139419e85e3090e01040d882d309f600c427d845b13e500c608c80308083121c05081d503a6068c07489450d4e081c014403193e61e3c01882aa806f2384471839900630d2429882088053238447181c8800300ec0e98019000226fc20940018002028c05284e5037d000605080a3014a139400081ad13ee1dac2fd8288800303a409689fb014200942f181d503a615ac0e7818903aa27ec074801903a600a401b86b1000224bc4f940018bf600bc050853b039e15ac0ea85e3004a00c405180a509ca17ec050876b067a178c2b5814900820e0c33188e1116e22fc000804d048a15ec04b84a2848b0d242b2834b0b62225403e82d3064900c6018834f019a1bc20c4c189031a0d3c2118149008209140d186630ed600bc2fd860100020a1c09142898e0e0722143c56509ae047a135c25306a108fe05180a509ca075413181670146029427281d504c60cf4050823e834b02840d242078e821d0c103423f928a05cc0d287410e86081e08c8922834b238c0e44173928a23643d641678f4a238446c894482cb27f405080a313fe0294272833d13f607541318707128a1eb40df88d901a607243a087430ace0ec209fc9f3125e134420e41398272282409f817e823324bc4f940c5813627f201dc03b13fa029405184e513fd00ee4fe89f50bc6251c2fc863d004a311425482bd18a210ec0ea81d30ad60294051809b01422de4101876d0a7216a418781650ab21b8c102821502321d1c4e889d7018a36944ff8e5d067a05cc717830913ea251c2fc8e070c7a0c9c6f985b50b7216ec1a4832904d614b43538c5b090e26ac131847d0e12181c4fd8d6506fa0334689867909f600ec0b341738a2213a208cc9f5014602944a3863d13fe0cf4491892f13e5012e2f58666804b27fc01283ab0752198c4fe402593e600943a3892f009503663b685a8812711fc184837c809f190c144402593fa02940518025067a27fa012c025125e27ca012c02500970ec431989f2808726ec3b78943040d00964fe80a3014a178c0ea89d113ae27fc2728119009e24340128329047e27ec16380430f4a23642438675022627ca021c329069217a44568675090e23643d640258232013c4fe89ff13ae27443a187490142026c3a985e303aa074c2b58025050e106c22f888301260364079811f0c560a2423c823c804b0464027890d13fa028c05289ff09ca1d0c3a480a1004a1d4c0e9856b13f60b1c1ac835100862254025850f0b5a171c2d5866300fa14dc04b812b008a047c24387ab11b202bc1cc404393fa27ec16380a3014a1394050802503aa074c2b58351112a16b42e385ab00fa14dc04b804303360694211817305d908fe4d180cd0d3e0e0a06cc9a3019a149c45780d90596159404c83990e521a6a021c0e9008617042894119925e27ca027c57b12890096012804f03aa074c2b583dd13fa028c0508663047e1d0c4ff84e5023108fe1ee823f074e27fa11fc261111e251428087ad04d224742bd84dd0e8224b43be850f13ee0e6411f855311b104664eb89d104c2094c44789450f5a1df4134853f0a1e15ec4fb84dd02320e642e585538e5e26ac2a945e38bc627f405180a5093627fa334c66913e91c7e3d588d28d930f9c20383e08a9716042a543f184520fc234dc5b510ca1c7a1e9c2d307a5178e0ea84aa888b0dbc1a8423f8f5a26ec4a888d881d714dc4fb876b137e1b2406840ad86fe02b206ac0d501d61b9a11bc69b13ed087e44785e2823b126c08e823f043e08da16dc47505b5100e4fa81230b0a02cc222424d93ea136c348824c86eb07e4201837488ab27fc24389bf08aa05644fb45d1829a17423d0c6330c52055404f89f48f3f251419f89208e0f251438340ed93e617ac497811303c603b23cec9f7090e180c2e940c593ee26fc062478384ba04d23b4c9fd04ba0d820ccc9ff0332175a202c3f5080a28223b3c9fd04ce1c4a089c5eb125e044a3b0c1cb0ee2068a392c6a30565165e0ec809f0b2d09a612982688d7f27ec15f81528b2f072c2cb89f6892f1f1c24b45d793fe1d841b2457193fe0e542bf441d93e6) (q (ReplayFast.packedGroup 6 0x99e133840702690fe60e5876d03b104564ff847902290f76032860a87a31194330429993fe051c14c427d867e1a2a101c2030cf61b9413e81a483fb02840fe81d887970d3c1b243b98f420eb21c9c48708ee2362150c46708e60a82117c123073208ba03dc49d0d4a01ec192c30906490df65c685bd02c50cee5fd82a486670b6c304422588ee051c112432d834a1552192cc590aa90c7e4fb8c5b0612318c3c041b79a261ba417f82b31a621a8c0db8d1b0aae1922058c0b10cf61b9413e8758863b27cc5fd841907f10c3e5fd8250824312a4090419185b20b6c21d860903210bfe6a686f485f3353437b42f39a9a12f2176cd4b0ded06ee33c81ba85cf19e469b42e38cee06ea102cc7b040901ee63d807a857b0af4628400b857a002a04ac09518a10b6e04a8c5285b3025400542a3854611ea152c2a308f909461518c4e8407080c20b40fb8406129a058c0b1082d01b603689fa81670054059409381f6024a0b0c1d302c227fa08ec2510239073607d81cc853b11e44ff400d801a27f214cc6a913fd0a4e1b982ae851311e43ce4213871e084a031c81508d5010e4eb804280c3018c0304287902210da138c6b70a29048621d812083231a0c0c8412182420642135c7c904d5043608689f484d7138c19d414993ee316c184814884af27dc62c84090291091638a8096848327d431b89f50eda09d2106c3670c2104f61dc813c80d7004c035413d841a04f211fc3d107963892111c9fb057e088a0d6c1ad13e908f64d185cc807700ec3f7423b8c3617620dec9ff05a60d92006c013001a08ec0de4165802e003c00989ff067a0592112c44f073e10f210fc5d90df20fec24442098d86007434e8410840f27fc226825683f722541a841f984aa03fc36440d1873e053406841d78e4206c44fb40d1858603420e7c9f3125e05fa0d5c35913f902ae4fe89ff01560ea41d583dd0139063626d842882e727d4606841902e504862ac8682813f03e404f406d84e201b4090418b8a7211f2062c9f30316001444a89fd018a09aa0c5c18b039e00142b589fd0cfa026c1b389fb09921d5405c8399087d062e4ff85e3000a22540ea856b13ee11e44fe809b05a60d941a7825306a227cc3aa892f0cfa0c344fd80b90555011e4fb801b03561ac4023818b05ce06320e7c1d5039e075436389fc839f27fc0e983a7039d074e00b801113fe0e9412041cf8cc627f20e4c44f092e27ea0ddc4b3096e0fec69a41b38f521fba0d6c95502ed069610183fc833714ec44785b2832b1d4c29389a30449062616382a482e7305c33d40398072169c08f4049809227da0b8c9ff058e0d920b3c1ef03f228220b2c9ff02b602aa0a4cc6718f904fe3b88194821b253c33440ef8f461712074c33d053103960ab85d8808b0204022404d8f1e048a002c9ff0ad603a4002804d13fa0284077848708f227dc3b5813e809b27fc16989fc800b27fc00282d313f900164fe80a1009a2514074800503aa15ac3d185f309fa121c4fb810d0b8901364fe89fb13fe059423c85e309f605244a281d503a615ac04d89f30eaa24bc31980e5017215ec3a3874305560984026878482cb27ec0a485e3000a15ac4fb876b0b7e27f404d89f30eaa1e3c05c81230f45052605089fc827f251402a40eb8c86013c11e40e993fe075406b83a7074a198c4fe40d78d8e27f2034c26104aa17ba022c0830c3d00164fe89450ad601a44ff80050142028c05284e5008a11e44fb876b00a901160028069014627fc05284e511b2238c470834911a203a42b581d303aa028419e80d7008a01f42ce819b00a901162b588e311c20d2405085ad0e8603944f9400593fa02944ff806901460cf4002874301d500164fe809b014202944ff806901460cf40ea85e303a615ac00289f3128a27fc169848706ca0d3c49786330eaa0fdc2bd8747009a17cc4fd400593fa01a44ff81d505a6121c1b2834f013602842f1856b000a27cc49787550c4222b42f385e1053a27ec22d80b903661e4c1a4812309a2011208dc5bf02330e643bf40eb87ee27ca026c45b01721e3c1a481230da616b429589f7067e0e4c17c4045823e14ac2d64005814200040e9856b11c623841a485ad00fa0c740268663008a0012072c92f0525035e2d585af00fa0bca068c4750c7d033e16d89fe818b0b4c4ff406983aa15ac4fe80a113fe1b1c05589f7128a01a2059c21d037501a63b5877f000b23840024041815627fa002c8e30b85000600289f7000207544fe89ff015500de31089f2804b0d3c1718680800b27f42b581d50002001402080a5014201a43b58025006e04ac34089ff04b61bea04cc9d10eae1032034c04113f6205c00081d50f2e02843b580a5000a15ac012803702560904383404183aa00044fe850a807702cc3fc4037800a02843984031912a0c7a012c53b13f6087c18284e30f2a2184121864f05fd001600289f7006200940ea800113fa1b1a012c5fb004a00144fb853b0ed626fc2fd844701ae01a4068873901d604fa018c42113ed00964fb88e301d626fc38f811e800b00942b38004804b00c44fa800103ae07540e989fd014a27fc012802908ee03944fd8439092e04ac0b889f30c1a00bc1d1403191c61eb44a288d5019e27cc49786330eaa1a12014c9ff08ee0b62012c1fb13fd001631289f2800327fc4fe89f302ca) (ReplayFast.packedGroup 6 0x6762de819c88bf37f41b1443b93fe05344fd844f05d227dc14689f285ef13a4383894f0f5a1dec2fc888f02160bdc19f83490ac21c6216bc92f0c52248a14dcd13033904264fa810884230c9c1a341379bfa0d8c14d849f062204dc16b81c50cb6084213ec9fd057e09f21a5c591069510e605180a50da1108e4fe825d0799106e2fa862d0672122c246428d93ea180c4aa84e90ee20a320b9c0fb02e5105e0cf86e90c9606fc211440d830a1e4c07643b183c60ec21ffc6cb077338bc1dc43fb8bd624bc11741578672055a1facbfb040508fe067823f036b38bc24f4103836a040a1f6ce2707d90fc6225872287b716f419d423f82760f6a005c00b1b061a8411f413587ea04d21cbc7751a3606cc69884c50bb2132c0ea8396815f195c05743e78cae103201fc2df007d0f6e09881c481632fec05840eb897e153426280ea8773061c71383b903890eee121854e872f061c335839703890ee624f8130872f1914098438d8bea389c1c0cdfb06510dce68982e2843308642664363843238521a3c63109990ca63188e1485b336246cf42cd9b0e130a15ecd871b3d08c616c843a8423396c11841879cba136209dce5d094904c672e823080170eec15e8187182e06943728c4d038e1a0c35786e91b0e367433586311c26318c3528d1b1a6217646b78d831b3204c46fd8e0f1c520fb4166800b087612c417182e5097e13142678137042204ec743410b821627f201ec03d13fd02ce00b80b285470fc44fd427d84fa27f20c4c18913fd0a5e1518251840609420b6c38d07fe05b2060c03b0182048a0cac76b0abe0652134c2e5098103960728d6e833715d4235419589ba16dc0cd410b86b20b1c1e683db04d100e614b8039032a0e7c4ff40bf8fe2042c05f430593fa08e412e8304832b27fc0ca89f708f205640fa803901fe0a5c1d483ab13fa198c0de818103c9065614b803913fe0ea41d5855f13fa0b4c33184f304ba08e44a2846113f61a640ca85c4852f27f401c82970136173a14bc03904ba27fc169855f0c3227dc27089f30ea20ca400281fb06b227ec05c8296865300e412e89ff05a618644fb84e113e617ac3a88633125e151c14b83cd13f50c161ac82ed83f600120b6c3e70f0503261d580c8811b05b40468438818727f43c580c28563268c066839909dd0a5e2938753032a1222081c103046503be2ba869d01dd07566bd81d4807300e44ff80c513f9075624a80af1b0d06ce6bd84c3097e361c1758d6504dd02be17683fb05f100e64ff803908f205644a289f30c6606cc1fb89d713a21d0c3a5867513fa1b3c1d682611206044c2f5836102de22b44718329015e104c0fd836706b2106c4fd41b385a627f201cc9ff13ee1acc4a289fd05a627cc31984c703aa178c4fe89ff13ee27cc26382d3128a02bc27982b9112a1dac13580390f8e06ca0eac92f075a0fdc3cf84f304c2157c3a1853505620c1405782970d32044c23081d5082d09f61b98670847b3474698823a83af31c40eb8c6e837f008c01083788107020404183ce8037006400d8378833f344c137416d97f6080a077c695026503ae3358e5d068d038e0468c62815f27f41698037015e053c35d86bd019e251419f8472815f038c0578753006e038c4fb81f504fa27ca071c9fb006e11d439e403d807a038a02ac21f1add013e0ac845e806f27fc02789fb006e01542b180eb09e62a0c26e853d128a04640ca80ee81d727f43a980550d7a00dc2b1804f13f627dc0ac82d309e611e454184dd0cea1c2c4f986870bd60d8a070cc5b033e27da02ac04f13f600dc02a81950abe13cc4a2853d09ba1a6409140c584a60314389405593ee013c4fd89fd02b21b3c4fb847903ea03ac02a40d38f5a251446c80d3037d02365fd825080ab27cc49785eb047a0232027c9ff009e00dc070856313fa0b1c2a089450a6a2a0c2d680050b7616e411c84bb00aa0e042bd40e1809e049c4fe89ff13ee07d40ac8479150600141e682590bca03e4070816d03c9013e02789fe823714cc1cb404f8abe0ee401b894509e62a0c26e84e3009e164c08d436389ea0d8a1dcc9ff13ee05644fe82c706b22a0c23d8a8313ee0b1c4a2800504720ee44f9447b800a0e1a239c7450e8e247222fc1f500020792223c3cb115910e66318438872f0d8c09142ff8bb20be214ec7d308f502be0ca85270ea627cc31980af091109f64d1852713ee17ac12481470c1909be68d82fe8343251413e419f8aae111a046c9f3033e175201bc0370b1a168c4ff89fb011a157c002847e811b1d0c00283cd0e8211ca01bc9ff0ed627dc4d1829d0b3a163454887630ede149c4fe81cb0ea60b4c14f8147089a05d407581a1072e01e4070803713fa17941698360806f15f422f8883110a023416580370f2620a4137811e8913268c2f5892f0dce1c5411742ff85ce0bfa23fc47f0b3627ea23fc9fd04ba173c10d841a88fb1bfc37e88d088f71f9c69f8d270e9d0bd64fd822908960bd2239c261128a2472235c2a50d86344c13f87250339119e4fb8c5b06121ad2223cc6308730c2435244378f5200ea12bc257188a15620adc34f0bad0326007815b01910f8e68e83e2884704cc2ab442183961dac0ec441d8b7a0a9220bc34f0bad104e2af834a881b12bc1fd82f282e7080c0b98bfc85ff1ba417f83fb87f634c21fec55f0991))))) (q (q (q (ReplayFast.packedGroup 6 0x61c0e28131064e0be2187cd130bb90b5631c82f88237044c08d4211862219aa0e6c4cb0a9a052e0c3866b038a1b2c17c8130827b360c16c866b0d9608440c381c502621cd417c4007839a04f468e80068023004400a83b280cf0b540a58066836b38a40da413b9c4e04ea17cce2703690bce6fe8e0e85cf37ec24942e59a3a0b9a166ce2f081d061e7178186856f38bc250427f85ca0b32128c4af097d08de17984be838f09440e3421f843e0be2014c02913fd06761f889fe832b0adc4fb40c9833a27f2062c0c513f9005e00b80c8831b00f411b81d304fd02ce33184e50165058e6228b7901f62e342de80b105b6303c0b1830f038e08c40d78215190a06540c64215842a0dca0d7c68302420dca0c6c18d003a10440d7429797f60a5a0fcc44f0bad033e06783ac822327cc4fd892f134604420d4cb7903f1066e693819a80db088c036419b83360a6a025c75d009504464fd852703520d74088410993fa094c1ab810886c727f4051800c86972de45c6807a80af125c02b432993e61d74194433b925e0ec2073c4d10a0d027e5fd873a80971a44269804a80cb117424180e703ea019404f43298c6a197218fc5fb137e238c4a285a4855f1dc4297853d055e1b6a156c52f05590c466bd82eb0a990a965bc8b8d0b7a0a9203fc5bd00fd0bde1288c6285bf02bc36042b783ea1b62156c5210b6a14a214ec2890e1505160ff814483fb07f44fa4281814a1c4a0fec15503f908262b0855f0a9100a6272802883ef0bbc6f941a785d61cfa0d0c7ab11a1037e2df84e680432fec62280df054a16845c640198032008203acc4517f6316415289f713e6082439d402193ee008403a8a3b03ed05a616f82e101f207f2054c11f067e02a203fcb79171a0cea03cc07f03410196032807902d2069a13fc663013d08fe2af8755017103060698457067e030211ec1f508d507e662289f718b60c240fc423b96f216f403d41f987b61b0a0d9c55f036507562db861683671dac29e41af81f6311404a8bfb040615643c085bd052d06761ac844080f731145fd8203189a27cc14b820b0d4a17b4622807b0d4a1144077418d988a1274192418b835e19920bbc39503f105ce2db8691031904de04a8230824b05341e3410d8a620ad2084c36b050103ae09980ae81bf303418889f4815f2de45c6819c81572de45fd81a481071c4c05183d280e72de41be404985d627ec0eb84ad08d901064fa804916f203ec622809502e615646428683010610ec20080ab189a1d3462d8c6313ee0c24352818b0d86349c3ba812106e60f9c05789fd13ea13a444789550f5a1fc43bd874d13ee27fc0a68073008211e41698165075213ec33189f308b6246c1ef83f9070902be6d289fd1a4e1dd468e8d31047602bc260874d13ee27fc0a68e2f01d60f1c1778d651be635bc262873f0cd627dc4fe82ef1be627fc0a683c71aca11dc6d28d27064e0d1c6898187038a04c424f8e27065237ec2fa848f04fe0b4c0de82b7057606fc00d83d50892037a075ce2f1b4a27f43a689f713fe1c746b78d6504c60bda055c4f313fd020e04189f30519020e4fe8d7b009227fc4fb84790e7a35946938c85181a2de421d807305a616f45fd81a5188a27d44f9841908ce05cc6268c5b18c60c24352823d1ade360c07d80950ab21a0c3ba8d1d03aa13a427d814d129e0104090837307ce18a4135808304ba0f7c0b283a9024a198c3b283f908b60d2c2ad8388810738bc6d284f31a262e3409b407393ea01cc4fb895513ea27cc314817680e727fc0a686cf13f901264fa863d13fe157c21d804913fa0b4c2a089f50eda27d44aa8073055901264fa863d035a27f44fa89ff13ee051c23c804902ca0b4c02083a90eda10ec27d825d065a255405589ff0abe27d4274837f0eca04241d08412809327fc4fa894f0c7a27f41698da50abe012408b83a7074a15cc3b6810d06fe180c5bc89ff071e37cc07d8c45012a05cc2ac82311a2612c46bd843b1a4e31344fb8c5b063e0c240a3829f09fa318c0c583730d5e0f542248d650e220b9468d81b3098a020c6938d131a3634c44fb85d9056e0aec0df801b01bd020e6b781d51b0619ac4ff838f1be611d419383c3068e0e5c11f8323071901264fa863d035a0c9c7038b7901f6311404a81730ab208c44fa89ff129e27f41698d130962157c6d28e2f1af610ec6938c4d13ee316c18f8309028e11e427e83730d5e1b3c27d8d651be60b94041836317fa1d54343832b0f1e0984191876d01d61ba414e82b30092030a1b1cc451a4e38bc4fa894f0c7a27fc4fe82d31a26381c1938c5b16f205cc62680fb012a156418f89f70612051c3678df3046212c41b984fd1aca0b940418da51af610ec2a08b7902e631346318b8d06fe10741918362872f27d428f870f112a15421b1c71108c1020e5bc8173189a318c6d28083072e062c38842ad93ea13a4030888f04820e2412182ac865b27fc23c8147089a18141b243258f020c94102431193e62fec20c832c82af08f46b741378cd6311414d8d7b091a18b418881371b1e36444408156862319ac6bd86c1026f37f41b181b3041e04dc1938218826f150c09b41579af6349c248815700dd04de09b83111be637ec24983271c4511ae08380a503b9037e0b380de821715840854461833e03aa20ecb7908390c164fe82bf0609) (ReplayFast.packedGroup 6 0x49422781531c0e033c3358311082e2fec35c419193fa023436641038422033a003c007056d036e4fb823301b6040c0d141858726111a0a7c9fd011a1b344fb407980f20cea08ec4c50309044e6f98327034d04364a382d681cf16d408640d393fa097c336405587c60152049c9a30d0d02461c08219077102364f9809101ce27ec122808d0f1e046c4d183fb0aba06d2046c08d13fa27fc12987130146029424d857e812327ec4d189fd13ee04544fd89f3011a27fc3ae85270f1e044c1a489fd04a60b4c389820d01d902364fe89ff01ce25144f989fb00c2223c04689bf048a14ec263811b04860b4c08a83eb0cb20cfc21b854f0122034c0a7860e811b27f44fb81151a4e27cc4fd8d13190a2de40498c0f07ea03ec19986830d5e316c4fb85bd17f606940738d650f1e06dc0ab8081012e27dc4f989fb1346044c0d885eb125e22b44ff8159012627d40fa8c5b17f6039c6d28c0f0a4e32145bc84f3171a02340c88df313f610046b28b7901f60fd416d823106661a0c10a8269098a237c62d89f713762144423826d0856033c44188850cd60c5408e873e832317f40ca86ea830b153433580ce82af268c3ae840d0d0e156c0da411d844204f2073c9fd13f6055c4f9818504a60dbc4ff82d30e2603b436d80a3014a0d9c073811b023a126c27541859af635940ab8b7901f6024c60783f505b608c464289f313f627fc2798d130de627f4135811b022a095c2de8b8d13ea316407184b50d061024352819f04fe349c5fd8175990a2de407d83f505b627f408a82570d0631644ff84f30b7a2e341698da5029a1b5425c83d50e16381c1ce839b08e2198c15c845d06d20bf40f381eb08ca363c32a831308a60b9208dc4c70f1e268c3c6838b048e06d408d40eb86720cd4075848c82af27fc6bd8d65190a2de41fa80fb03220ccc34184f3171a27cc62d89f70b7a02340dd8d1304de09fc23c815913fa0b4c0ab870b13f6268c4fb8159012627d40fa8da51be60614262882d1b22153433580cf1c0e05d4306415793ee11e40ac89fd0e1627cc3ae89fb0a4e268c04989f513ee05644fe82d30f1e044c1a4861108ba060414f40f59be60b9a05fc0f5010e02fa06bc9ff09ca035a09ecd2702ad043e0e083448127024c4ff40f59aca27ec2fa8217017d03ce24681ce817f349c20d40a98f4602fa049c9fb012627dc4f980a9098e18a44a389a3065624bc0c280f300960ac41c584c9105a0ab2054c9f7098e27f416980a901ea27f43b88535029a0a7207ac1fb021e047c07a86d7029a1c2a054c9fd027a0b4c4fb84c70ee2180c4fd852707d607ec08780a901160734344859f0b0e03c432981c101d902a61f584c713f606d4091810f015107ee4fe855d0ac20ae444a836f01e107b627286c6839b053414486ac827b27dc3b882cf0782053c38640ed81da27f2049c9fb13e6024c0e6878e812727ec4f980930eba04f42ae862903da090c2ff85df04e60edc4fd89a3125e08bc36f809683db024c4f9875d027a18a40f641cd93fa045209ec9f313fa04f20dcc3b5150206e20bfc1b50f1e268c49785eb02261a1c1c183490a62132404b845911ba0ad444188850e520b52067cdf3064e0dca049c9fd13f627cc6898c8516f203ec18e82db04621bcc5fd875d0c5210646bd80cf1c0e16f46b282d3027a156c2ae856105723694279889506de2e3407881c7098e177c3418093076e0454171826f1be61e3c13f83270646073209ec2d308f227ec2798705036a1d7431489470f1e268c195892f0bd6044c343826102fe0e0c1a484c908c61a3c441888506a20b2c44a87770c2903b6129844481c307040fd40cf82b227ec23b80cf13fa04f42ad8561134627cc3ae80e1102e20441328705057203b41e28531012e1ccc3b0829281c327ec06789a313e627f408a84f3022603820f6c32f0ade044209ec9fb13fa27cc3ae81b50279073e248845f05f1033e23b81590b7a251c6b289fb190a2de407d8d7b039e156c2ae856113fa369427982d3171a0ae4058889506e20da41b782db1a4e08c44f98bfb083218a43ae81c71a261a0c0788215098e177c62d8093076e1b1c08a80cf033e15e41de83c51be61e3c1c3827f1c360c8c1af84c50a9a19ac1a38187038a04c417c83810bea360c20a8055057606fc00d8221066e07d460641cf93f627cc3ae81b5027a27f2078c0f1023d04f6314815903a611dc4a382d30d8e04540de80cf074e1e3c1a782610cc6116c34382a90692118a078c33f0ca103864f9862913f61d742f581ed065e04440e785310b6a025c44288830ade03c4349845905aa0ad2049c20b18b627dc05880e10126321401c8c0c81cb039409e436b87c6105216ac891141507b64f9892f0c521a320dac75d0171069e2b68e230369052e20a837d034e052a0dac4cf036a07b210fcd13043d0b36107836a83af0adc26586c3030e31bc63881d7038a1ccc1e782d4856f067c1be84c50996061c0e2813105f21b2c33581a71a2601520bac15902ea175a08dc75d0bd6046a071c0b101c507b616682b703d90bce17981b5056e071416683271c450e164f985850f36048a1bfc2b7059a07121bec2eb04d10b5620a8131034e0b520a5c4c502950dce26583fe839b13140e6414b8996052a1b5c4cf07710b9617286e90a9a19ac1078481082a360c2fa86ed099e)) (q (ReplayFast.packedGroup 6 0x125c02b845d02fa15a425185e10b92074c1df83c5027203e4075408993f624bc06f852505a6053400c80ef0112025c26481c10dde034c1a880a30da6035c4a287ad08d103be169814d01c103ae09484ed0b2d03864978019137e251444781d505f6056c15540df829a1c2c255831907360e7436e40bf93fa053400c8603128e0dbc16989bf02c21b6c38d80be80db01b44ff40bf8032251c30187710a3e037a036c0bf0cfa01b205fc06d13f627cc055c94513fa0dbc16986db01aa0d9c2648713125e00640a68161014a028c34c82d10a4a048c0ea80b91126223421f875b0ebe0b2a036c9fd05a601b41e6835906a22254002808d802227f416984fd00320f342b0835906a222540ea8da5128a01046938b7901f6311404a8b8d0b7a02c42ac8c85029a10e439e808d0d0606bc6f9848705f60abc03d8c0f0eea02ac03a84c50166040a036c06d13fa0b4c4f9892f128a00644fd80e1154206cc20f823f029a1e7c29a80bf016d03864f989fb1aca27f41698da5002224bc4a280411a4e35ec5bc80fb188a02545c685bd0162156400c8c850d0606bc5fd807b033e09fc03c86d502ea1a6405a8c0e817f1b5438682fa816f08fc00c81b30abe24bc4a285250d0e1bc41a785d70d3102d627486030ee20abc34440799af602d2036c9fd05a6369400889f3125e349c5bc80fb188a02545c685bd016215641fb8079021a32140a68d13024e303c1a58683035e1abc2bc80bf01920f340d580ab014a01b40ce8df30a4a13141598101019d01b622782eb1a4e344c2bc89fd05a636946bd8d6700da067c00d8311082a19ac6c1820f0bea1bb405b8112817f3694008892f0082349c6bd801913f635940cf827f17f605d405a40b785460bf424c40b58a4a11b405b401d9aca04f46c182d9003a19ac37682cc815735ec17580e3054e0942041c4d302e500664ff8019089e27dc0a382e880df14742ad8652803300644ff401d9aca02fa00cc9f7128a00642af89fd05a611e40a389fb09f61b3c4f986330eaa08fc1d6868704c21324186821b06a22254002401993ee00440a389fd16f203ec6228095029204dc68984b11aca27ec070830918b632140fa868317f60b8c10185170d4a09bc08e8c0f01560064200826902160154361846700fe0c4c0b480a103be0ae41bd836d016a062a00cc11d181e35946898b7901f6004462280950292321434189f70612316c07089fd17f6080c28b86a504de04dc25882e313e607d40a38da513f60c9c6bd84f908f213cc13f8019171a16f41bc81a900aa360c15e80eb041e007412980830e2603546f9878f0ac20d9c1a3846d099217d407782df01e900765fd89f3190a369468983091a4e066c246862d043203d4248806f003a1b1208ecd651a262de407d8011188a02540a48c850d0627dc1848c5b01c22fec10185170d4a09bc09b84b105c627cc4fd89470656098408e840104d2042c4fb8309190a311462d8b7917f6080c28b86a503ea051c27c847902de006415283790d860daa085c9fd13ee051c6d2873f0cd6083c4fb81f508f20b4c08540f588be0be4179837f1c0e388c17780f4823b251c00880e113ee27f44f9832b04c235945bc80fb188a02540a48c850d060c2462d8bfb0406145c352826f026e12c417181f5028e36946bd84f908f205bc169827f00320a941bc86c307c610546c182bd0cd6083c085c6cf019e063470340fd8432061c0e2813105f21bb41c081f71c0d03864fa894701c20cac4f940eb9af6089c075877281c303844ff40f3853603ca070c01113ee010413080e1010727f4140808281c327fc00889f513e601044fb89fd0cfa27ec3c782610e26035423c82d30ac20d9c27d84c908b6048c2c2834909a6136c21487d48107020c4fe40818102184a048c54d1b0619ac2fa809081ab27f416980ec816f37cc134811c80730354205401193fe27f41698011007227d431e894709e6157c0d689f7022a042c4fa876d09d209044fe863d0ea609843e387c9067e030c355851b01fa240c0a589f5128e0ac428f80e1016d052e4fd835905da12ea085c3ad13e5040617f821081c7349c11b8d130af102ce6938481043d023605280a3058611d401e80b2802302344fe801106b209f2014c32b03fa0eb2008c9ff011a19f40468029045227f4163835901a6054c0a7888f01c60044060812707d61b44183849b102a057c18182f481831eb44a289bf0181038e12282ad06620bd2008c44b058e06240cc83c9002100a6046867d1a2632145bc80fb171a16f405882db0052095c34189f3029e054c030811b1ace102462c80e30d4a067c6938231042a0234447810b020202344fe8124820315e45fd8da51be602341be84c5190a053c20485bd16f22e3417b86a501f602c416d81c70d06054c3a68c0f128a0c9c4df8e0705f6052c0eb812d037e04cc1ec4029829e27cc49785eb011a054c4fe82c706b2223c14687ad128a131c069853b02b200a40c2810111c623843cf83490ab616b40fc847c80531d344fa815905221584051802908fa1df2085c4dd021607520a9c08d13fa0d6413e89ff13fa023415f835901a6054c39e850d029a126c21c82c9062e0d320a9c9fd1a26023433e8d27190a2de407d8b8d01620b6c0c882570d061abc118821513e609ac0a782bf05d635ec1ac8da51be6046c6b38787098a) (ReplayFast.packedGroup 6 0x9743318295061a1a1a008c04113f6149c4fa84e90ea62554003855f04ba198c3b2821b008a185405480ad02461d1401c400b93fa0b4c003801101fe002c20380d50ece05141ab835f0146029419e8267003a09dc13d814d0e060f441eb400b800e00444fe825d0016166c1b180c9014a0da419e801d000e03fc0a1814d0c821c0c232400b93e6001c00880ff16f203ec2798b8d0b7a02c416d8231190a27f4169825d1b4a35ec4fd8d6500520ea41d5839f072a198c3b287791c0e37cc16e8295051e086c4fb8c5904ae0c9c1b8836906be1a0c0a683d50e0607740f88655042a10844a283130d3209ac3c7811b0476170c010819f04fe1314265800b069e0d9417e8d8f0a9a19ac365813b038a04c41f68e230ada17d46c1813d00361b0a005c6990f1e0d24037892f1c0e002c3e387a90b9a10dc49381190c9a148c2bb400b84d6046c6228b8d16f22fec11d892f0f1e37cc69385bd000e27f412e8da5071615a42f082350a8e344c22882af064615e46078415001500a600380ff13fa097400e801f93fa0b4c0a683d503261c0c0e88471089201c200ec00704ba0f9409a401193ea27f4169800713e6004433e80d50ece27ec1b385610146029419e861913ee180c3b885890326121c00cc9f5128e163c019401193e627f4003825d051a27dc008859b06c6029407440118082001c4fe84f313e60a344fb847905a605641e585eb04ba27ec30c86cf02ca0ea412587650cc627d4274800707be1e3c3c682c503d20e42003c9ff003e27f41308945000e096412f8151002215ec49789f2802300a44f9400793fe27f401e89fb058e113c00f825904be05441298261128a007418584dd003226fc00381b30bae0bea003c011188a007c4fe8253003a00643a68b8d16f216f414b8c0f00e603ec04a80b10ab200f44fd844f14b61afc1118133064a359c12c825f02a209844a2830b09ba058c6d28327190a0494366802f06962fec703869918b201d46f98197000d00f600f89fd04a609844a2801d0616137444780190a761eb418f89bf050e093c42e881513e615a41d6401d93fe13cc4ff801d05d6007c4fe82590022097c0a88b7901f6311404a85bd171a02c42ac8d7b04a625146938da504c204943668e0718b2145c0178df313e624bc195857b181e01fc6428205035e01ec3ba80e3098a033c335831100ea02ca017c9fd089e06f41698439033a0fbc18b806a803b35944fe801f04b2004412f815116f203ec62280950b7a2e3405885591af6094c4a2804114b63694130832713e624bc19583ad0af6303c0aa8c850d0606bc03d819f04fe00bc351801d13fa0b4c0f680a303ba0d340ff836900c900767038d13013e0072017cd7b002231145bc80fb012a007c4fe82530b7a2e340588559128a09844f9892f0af632140d78d651a4e1a0c020832b181e01ec0cf827f13f6369400c802f1af600446228b7901f6025400f89fd04a616f45c680b10ab2251413089f3125e15ec64281af1aca349c34180410656303c03d819f04fe0eb4317815513f60b4c12c825f02a23694193847503da175c103811717f600f433a812700ce14942ed877907460de4236816b00ea173463784810c8e308404b402f9c0e01b403c401f93fe00bc33e801e805f13cc4fd802e806727d44a384c90c5200ca017c01f13e602aa00fc4f3003e27f40178359058e0bb41e6402f8032007c0d9894513fa00bc09789fb05a627cc497841f047e15ec0a6833f024614d434c865b016d007e27989fd029a007c2278359058e0d4409281711c0e0c64046401f8b7a27f40088041005e27cc642894500320b4c00f837106d201947038699014e303c1a58091011235ea048cc8516f203ec0088c45012a16f45c680b10ab21a0c6b2819f035e3694351832704fe344c04f801c803f27f44fd82d3002200bc4f98d65188a2de407d80950b7a2e340588c850ab206bc341814d1a4e369400f812f05ba0d4436d80a3014a0d9c17884c91be603841e78d7b1a261abc374827f098a07b470380e5069615e2036cbfb02e90196169814d07aa11d40e985d701ba1b1c01e83bd0cc61174332816b02f203da017c9ff09e627fc4f9806500da381c4fe8091029a0f1c01789fa812327cc032806d1c0e02444fe812513f60534497801908ea0b4c32d81d3022e06f41df803d07aa14941e2834f08920724331874d08b60a5416e845d0dde0d241ab831b06e205f4037842500ae078c07c85e1027203aa048c0110122010205ac061092e047a04bc19f0a9a19ac10784151b0617d410c818701fa071462c80f30261024605f89f480cb01944ff401b9a4e006c187406580ca27cc33e89fb015501960368e0713e611d44fe82d31b4a025c008892f1af62de407d8c45012a2e342de80b10ab20064193814d0cb61cf40de8df303a600f44fd8d65069e1d943318525019a11b40538c0f016a32140328683035e0d2c03a8787033e04f42628090816b157c2e240a7816a006204bc9f300320a3200dc1bf0036070a036c9ff00da05344fe809706b20b1c2f9831906a1025e04b89f300da27ec017c019083e18cc497802f0f3d025e4fe814d13e601b4044844f06b20b1c0b8831906a102264fd8011029a24bc00c89bf05a60f5404485610aba156c05386db0e260d5c1af831b06e20c64180804106420d940c989450e9a))) (q (q (ReplayFast.packedGroup 6 0x1c0a6800b04c207c42028009000202942b080a303c20b0419e89f30c761bec05c8687061a0dc41a84009801e001402c805b000e01740f889111212246c00484f3006e00d44fd814d0016098437781d913e6160c11f83fd086a048c44787fd0fa60ebc014845b0a061e6201cc9f500820dd44fb86e10fc1003e2798037006a27ec0038017029a002c1308039000e0f9401b826107e6142400783a90cc61d9c003403980821eb44478945003a0e541cf83a90756018424b86630dde00e44df84210b8e156c251403993ee0a4400cc01913e5001601b8007002e098401c800500820124022804303ce199433f8790808705340f281ef0cfe1e440214045800a0124003803713ea27dc0a683f9008901260028017008200e401b800b000e05341308001007e07840e5804906be0d5c0b389f70089012600b800501da0102022c9f512361514274404394120d0c219403f83ce1994017c67f03e5001601c8037029a002c130888f007e001415c82a900a20d7c017403f8072001c0a680370e0619fc130835106d201c41a18665086500e60a683d4806f00dc00b800701fe1d9c0204037800e0414083825b01460cf401b8487032500de01a89fb002e001c4f980ff13ea010401c803709a605cc3ea4039802e001c07f80d5008100de00389f30ac2070426480ff13ea0534082810704b6028c19e86fb02aa00dc00389f301fe0a3201bc9f713e600dc045892f070900de09180330426116a01ac007006a0ea41d58663084500d60a6850a805f07c401a400f820a003c00987888053001c1ca84b8803324bc04c8755128a002c3d6855f111e010c02984c909ee1a1c1c984fa802f27fc00b8561000e27f412e818f005227ec00b85610016001c2af855d111e006407f89ff03ba0a440e589f70b3226fc29d82450ba618042fd83ba8053005c2b0859b000d005e4fe80070b1200dc01489fd005e002c0038019111e27fc00b89f704e209140604017829a03fc0a0823d052205ec0c080a3002e096c337403793fe002c4fe800713f609741b18359029a113c21182c7014a0d4419e8319087900a64ff8019000e27f401489f3007227ec017800b00c200dc005800700520e7c07f804f0302189a01bc9f702da046a014c03913f6002c24b8945134600dc293800713fa1d4c12e89f3065217ac319892f0d561b9c124832f0176160c26a822f0e2a00a403180c713ee080408f8463028e1cb4095848500ee00fa014c00b111e00a201cc00b000e0004211402f808a27fc0a68007001600bc00c82090e2d00be4f9804513fe001c01c800b009200bc00c817702fd01264ff814d000e09544fd844f13fa108c1b182c7014a19ba022c007007227d407f89ff02ee002c4f980450ac2108c14889fb13ee09140ab4045800e27d44ff803901fe05dc4f9892f0bd61d740a6870304aa011429389a3114e08ac3ca89fd0f1e0ca40ab811b069204b418689f70b02152c14281f506ea0fa415080da808b19f44fd40398cfa00e44f9403d8016157c06c403993f6001c2c540338c46002a017c9fd000e168400c40298016021c040402184c20d6c14a401b93ea18a44a381b8803300644fa800b00521c5a00cc9fb0016006c4fa8245128e00644f9401b93ee00a44fb801b13fe001c4fe825d00421584389402193ee001c14c89ff13ee006c4fd800b13ea00840bf89f2805327fc00389fd04ba0d8c21180a501d1008601489fc803727f44ff89fb0a4e001c4fa894700161dec3e3891b00362a341c585ff04ea11e44f984df0b2a023c3c78273049e024c36f842e803727d400589ff13f6008444780e713e6006c0ab4029800e002c4f9875d13ea18a408780a104aa0ddc1aa81108043002c3d689f5000e223c034816e8037002c08a8716803317ac4d189f5125e18a402581b9045d002e00589fe802307c40ec400b801603144fe80070b12002c33e89fb01aa07043b3825d05a60dbc36d89f3029a028c0528427067a121c23c89f7002203fc00e801e802327d43b886030031002e003801b075227f41d58395002216244f9800b000e27f412e809d05a6157c3aa8743060a1d9433189fb008a0aa4186802f0d0e27dc1a7829e8037004400389fd05a613fc4fb89f30a820c142b8814d036627ec37d823f0d0d004600889f3000e27f412e82d3001636945bc80fb190a03fc2a08b8d0b7a02c416d85890ae205345fd8e071be60f540e383270d0600a41d483ab0eca1de433189f718b208e4154828b051e11744fd8d6503820d5c1b88665062625141358919120e1a643c7811b0692311403d802100de067c01985e10c02151c2fb8d13032e0abc3618c0f003500ce5bc80fb0b7a2e3405882db038e1a0c0cf826b064e381c0788c0f08a6344c00d4029805200464f9800b0082004400389fd05a6053414689f709fe0a7c0b283a90302060c33183dd03b50046020875313fa0b4c003855f13ea097427983050e921d0c27481ad018627dc23c816502b2186433a83a90021006e6bd8b7901f6025410181210ab21a0c0dd827f098a132c02a8d8305b219ac365813b038a04c41f68e230ada17d43168049015e1232005c00b000e0c144fd801b13fa001c005858913e613cc2b881b3047e00be4a286990099006e00589f30eaa27f416980070abe27dc0b284ff065a057414f83a913f60d3c11f800713fa) (ReplayFast.packedGroup 4 0x182c30e821d045a00ac0118046801b1584211400581ce15842114001800e00041cf8116800300244fa89f30c5213cc002842d125e005c003800b008200344a38287029a09740088001014a1584051833d001e27cc26481c101a9003e00780850b6e020c12684d306ba100c0e5863b0bfe078408f81050a3a1c6412d83410e0100460038009002e1d9c020400f829a142c00489f50016001c0198123090e11540128426801b006c4f94009800e004400482e10146001c12e82a906ce00344fd800f029a00a40938015002603fc00580b508ae27dc00c877880230e7c08b400f800e002405187668013001c07f814d04ba00241698029001e27cc2c587030022001c00780a50ecd004619e866f003a1bec22484430022158400f800704ba07fc01781f0803f078431d803f0172197c186868680230424008400f829a0b4c0148009000e03fc12e800500161eb44478945061600ec276800f014a27cc069802d051e1bbc49784d504f609e414180270a3a148c1f0805707320e7c065400f80160b4c00380ff029a097419e8427003a0c6400f800105710026003814d04ba27ec163844f06b205c433780a506a60c64005400585a6001c0a6800f000a00241cf846f086100260078005000e005c0058039001e001402f805d00b6016401b803513f6)) (q (ReplayFast.packedGroup 2 0x13cc003800b001227d400089fb002e01040188005000627cc0a682630066022c4978384800713cc003800113f600344f9801700120104018800b029a098c1ac844f058e27d412e80030b6e00f426d8083017a16a438c813f00fa072c4fb82c908d6089419e800f0a32244c33981a0801f17c431d81e1020a) (q (ReplayFast.packedGroup 1 0x24bc4a2857a800b27cc001892f000217444fa8505000a09844a78920800b0b4c1b08000800700041698768800300244fa89f30c52001c00089fb01a2) (ReplayFast.packedGroup 0 0x27fc4fe89f300060014000809b0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a40400900000000000a000000004000000008020000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a40400900000000000a000000004000000008020000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a40400900000000000a000000004000000008020000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 77, 87, 122, 157, 159, 204, 207, 218, 226, 229, 231, 235, 242] 0x408a40400900000000000a000000004000000008020000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
