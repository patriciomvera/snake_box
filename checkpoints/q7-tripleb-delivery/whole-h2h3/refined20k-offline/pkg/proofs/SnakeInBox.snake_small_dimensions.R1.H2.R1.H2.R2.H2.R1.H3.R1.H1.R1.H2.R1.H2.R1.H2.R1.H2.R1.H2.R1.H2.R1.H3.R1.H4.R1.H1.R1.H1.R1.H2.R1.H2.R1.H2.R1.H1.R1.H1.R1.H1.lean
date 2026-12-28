import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1aa15429815) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e22c4568a9)) (.fork (leaf 0xf617c2d84b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2744d88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c634c61883)) (.fork (leaf 0xd619431823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x11018f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5d64234)) (leaf 0x1ca2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10c15f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2444788b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x14227c48821) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4778b1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61b43582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1101c7)) (.fork (leaf 0x1ca1d432863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1a625c49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39863) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11d88a)) (leaf 0x1622a453889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da39462865)) (.fork (leaf 0xf21d432835) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762d459893)) (.fork (leaf 0xf616c2981b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d875) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c69853)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10f1c5)) (.fork (leaf 0x1c61cc33863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1a224446889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb9d6c236)) (leaf 0x1ca2b452825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x118a2f)) (.fork (leaf 0x10218428821) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e23c4580f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb1d5c2b6)) (leaf 0x14e29451883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742d81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61ac3182b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4d897) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1a432825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x79072)) (.fork (leaf 0x1aa25449815) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc2d7e23c)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2c45782f)) (.fork (leaf 0x1aa15422815) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1cc32835) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e22c456891)) (.fork (leaf 0x1b617c2d81b) (leaf 0x124818))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc70881)) (.fork (leaf 0x14224447889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c434831) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1ca2d4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822c4578ad)) (.fork (leaf 0xf617c2e85b) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467891)) (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4207c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842f821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6604c)) (.fork (leaf 0x16a2644a893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc0d7a2f2)) (leaf 0x1622b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d42a835) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1bc34867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2d81f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43282d) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12589a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21a432829) (leaf 0x133836))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba15426845)) (.fork (leaf 0x13a2544681d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda19431825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x13625449883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbcd722e2)) (leaf 0x10d1a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e22c457891)) (.fork (leaf 0xbe16c2984b) (leaf 0x123816))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43a839) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19416825)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xce19431843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11a804)) (leaf 0x1c62cc51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x13224444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61ac2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744a815) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc4581300)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1742a815) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4781f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822c456891)) (.fork (leaf 0xf617c2d81b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433829) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431823) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc778bf)) (.fork (leaf 0x11518f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c437851) (leaf 0x139842))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6d66234)) (leaf 0x1ca2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b21642a819) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21dc33837) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xee19c31847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1422744c821) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4768b1)) (.fork (leaf 0x2022043e841) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x17a2c4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de2fc5788f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea39452865)) (.fork (leaf 0xfa1d432855) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1a433863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x13e2744d893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762d459833)) (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x1a228448889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbbd702de)) (leaf 0x34c3985b0ae15029c43026))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 3 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1622bc54831)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x18e31461883)) (.fork (leaf 0xd619c32863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6585b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x16629c51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x18624c41803) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd219c32863)) (.fork (leaf 0x17e2844f897) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219422825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc357f2fc)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120810))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3b472865)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de33c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc217c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e22c456831)) (.fork (leaf 0xb614c2581b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc678af)) (.fork (leaf 0xf61cc3585b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe619c31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e478881)) (.fork (leaf 0x1a224447889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb8d6a236)) (leaf 0x1ca2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xf61742d853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1161bf)) (.fork (leaf 0x1021842e851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e27c4788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb0d5a2b2)) (leaf 0x1822844e821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742d855) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11e80c)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xc21642a819) (leaf 0x121892))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d893) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b859)) (.fork (leaf 0x1da1b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1181ef)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235462895)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c63847)) (.fork (leaf 0xea19431845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x13625c49883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbdd742e6)) (leaf 0x1111a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e22c457831)) (.fork (leaf 0xbe16c2981b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e42c839) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32849) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744d895) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac32863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f4768bd)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4d62234)) (leaf 0x15a2a4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d636c6588b)) (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11f80e)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1642a845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ca1d432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742681d) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1622b454831)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635469893)) (.fork (leaf 0xe21a433849) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x13a26c4681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431843) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x11218f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6565234)) (leaf 0x16a2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xf21642a819) (leaf 0xce595242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21dc39837) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde19c31827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x102145) (leaf 0xea1541a815)) (.fork (leaf 0x1b62744d88b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842f85d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1c22844e899) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722d44c839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x2022043f841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0xca18c22825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5702e)) (.fork (leaf 0x16626c49883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbf57723a)) (leaf 0x1622a452889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2844e81d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x16228448889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61d439863) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba56d236)) (leaf 0x15e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf61742d81b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b859) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x131832))) (.fork (.fork (leaf 0x101147) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023045f8b1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb255d2b8)) (leaf 0x16629451883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda14426845) (leaf 0x20238440861)) (.fork (leaf 0x1be2844f89b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1d434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744c895) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc357f23c)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc4782f)) (.fork (leaf 0x1aa1d42a815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x10d197) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13623c45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1622b448831)) (.fork (leaf 0xf616c2984b) (leaf 0x124898))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a433849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2844e88d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023f470881)) (.fork (leaf 0x16224447889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c428831) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8569236)) (leaf 0x16a2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1b617c2e85b) (leaf 0x122894))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1021842e859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc728e3)) (leaf 0x14227448821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x20220430841) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x6704e)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc157b2f4)) (leaf 0x1da2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xc21642a849) (leaf 0x121812))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0xea1942a835) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde13c1780f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744680d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0xda1942682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2581b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1121ef)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1b43582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda19426845)) (.fork (leaf 0x17a2744a81d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1b432863) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x16625449883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbd5732e4)) (leaf 0x1101a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1622bc48831)) (.fork (leaf 0xf617c2d853) (leaf 0x123896))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e434839) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212423809) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c631461883)) (.fork (leaf 0xce19431823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4561234)) (leaf 0x388590aa14c29051822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e634c59873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da39471865)) (.fork (leaf 0xea1cc32855) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822c456831)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10e1ed)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12223c46889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c436851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11b806)) (leaf 0x15a29451825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe1742d853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xce18c23827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822844e891) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043c841) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61bc35863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b232463889)) (.fork (leaf 0xea1b434865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61cc31853) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1da2f4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1d432835) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x12581a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021fc3d877) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d21a432849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x20230440841)) (.fork (leaf 0x17a2744a88d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b432863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x1a22c448889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61d439833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbc5712e0)) (leaf 0x34c3985b0a814e28843026))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822c457831)) (.fork (leaf 0x1b61742d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a859) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744d895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x19631461883)) (.fork (leaf 0xe619c32863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e27c4780f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb355f2bc)) (leaf 0x1c629c51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e638c69873)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63897)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2844f88f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de2fc578a7)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x120890))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da394628a5)) (.fork (leaf 0xf21d432855) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644b889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19626c45883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x102a03) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744681d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10e1c5)) (.fork (leaf 0xe619c31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e470881)) (.fork (leaf 0x16224446889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb956b236)) (leaf 0x1ca2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2981b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1171bf)) (.fork (leaf 0x1021842c851) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x112a23)) (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb155b2b4)) (leaf 0x1c22844e821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742d84d) (leaf 0x12689c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134838))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xba16c2a853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1a432845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11e88c)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1a433847) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1be35c678c7)) (.fork (leaf 0x14227c4c821) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235462855)) (.fork (leaf 0x1d61b435863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x17a2744681d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xea19431825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4f01e)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc31833) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d80a)) (leaf 0x15229c52889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b617c2d853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x13a26c4a81d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5563234)) (leaf 0x16a2a4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca1b432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x10e195) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5aa1a3cae71112227c38c88708433086457143458fea2b821a1caa915562bf21a0c8d9122d0cfe2868b5d0a1d0ce6578824506710cf65778985174e25fa15acd6f056a35c219dc87515cd0b061608aec867318242fa4337913e21c219ac95302d50cc6575832516be0ec2192c3b515d50c3e0d2863e816702cc57243098be22bc2183c351069605a2053c0a70df62bb2182c5090a2200d429e816c86072b8c0cc85ad03950c060cc852a85ff2bc442b82fd953229fa17dcae5031a0a8a17cc4c70c5617b217bc9d513ba2bf217ac98d05d90bce4e389c315f90bc623082ef87d20fac0b442c1858225ac176c99102dd0ba6572862b01620a6216acb5510bd0b2e5538a990be90b2657282a316860a7a163c0b115c90b0e48e8aea85832bb44b3814512d50ace15982bb87c20f740b442b78c562b92159c35708c10aae1dd816c854b3e5c7d341cd839a3742149c1cd1b9d0a360e68dcc84f307346e54277839a37220d4c1a919cd09d60d48ce484e306a4671426b83523382133c1a919bd06b60d68cd884c706b466b4261835a335212fc1ad19a509660d68cd0835f06bc65d4257835e32e2129c1af196d09460d78cb4847f06bc659423d801632aa11dcc4918a508ce6248c5084633124627422f98923132116c0b7186107460e88c208443074460f4213981a304a0eccc0d1821070e60181d903862fd2107c1d917e1083656d88de84172b5c466420795b61f5a102cadb0e1107ee56b86fc83ef2b64198406795b2019a024cad5009107ce57188251716208a0f6c8270f961fea012c02502d107560ce86ef127e1b920e6cdc50002371a0e5c20f15c5071e5008a0302d502a637c80a915d906be657819f196106b66668ccf0337066c57241ab997a2cec65f41a999b6000c66e4119993632645998c6e82130424642400b8016325464281a9001607246248c950232310c6298c650016312405b8c950232325c63d8c7d18de318462881ed188106a662b8b3118b104666428c39164e30ea005c1f30232312462a81c9188e075461b81d1184e06b40d581af038e072c0d4800b1f4a3e8c5db400b80162f120d4c1a917a5072e0e58bdc838f071c5f541af835e2fea0d5c1ab181506b60e68c18823331240e480b703a230346348c6b18ae31646298c43188a30e46198c21182604640e181ad17e62fd45f78be301722f8208ccc0317fa04620f9cc49039202dc63f8c8118de07946328c53188a07b66188c29164230aa0f2cc6f18ae2cb462c41d983b22f7c0b98be083b306b45f141c9816e075461a40b783b207940e481c3035a30146038bff17e62fd45f78be3016e2f820f2cc0d182907660e88c2283ab075460681cd182d075661281d19836067460e41cd8356072460441ab835e06ac5fc41af838e06bc5f441c78396071c5ed41cb839607347d18fa1176907360058bc2839706a45e841c98356070c5fb41ab835e06ac5f341af838e06bc5ec41c7838e07247d08f9f176507260058bc0838f06a45e741c3835606b45f241ab835e06ac5eb41af835e070c7cf8f9d1761070e0058bbe835f06a45e641ad83562f540d681af1f363e645d641af80162eea0d6c1a9179106ae0d581ad1f3a3e6c5d741ad80162ef20d5cbcb03532b645e3400b95aa2ee2004c0091706002a0d3c0091702002a0d2c00916fe002a0d1c00916fa002a0d0c00916e6002a003c00916ae002a002c005161a001a001c0051616001a000c001160a000a0cfc0011606000a0cec0011602000a0b9c00115fe000a0b7cadb15ae2be20b6cad915aa2bda0b5cad715b62bd20b4cad515b22bca0b3c00b15a600220b2c00b15a200220b1c00b159e00220b0c00b159600220afc00b159200220aecac30015056e560800a82b32aec00541579572002a0aacab70015054e558800a82a3298c005414f94c2002a0a6ca5f0015052e4f8800a829327bc005414791da001a0a2c8eb000d050e474800682772394003413991c6001a092c8c10005048e45f8002823b22f4001411b9176000a089c8b9000503d645b800281e322cc00540ed8fc2001a072c7b90005038e3da8002819b1c4400340cb8e1a001a064c6e30005031e36e8002818b1b6400140c38dae001a060c6d1000d02fe3678006817b1a3c00140bb8d16000a05cc687000502de3428002816b001c33f8004815f001c33d8004815b001c33c80048157000c33b80008143000c33a8000813f000c3398000813b000c3388000812b000c33780008127000c336800081230024334800a811b0024333800a81170024332800a81130024331800a810f195c00440858ca60022041c63900110206258800880ff12a4004407d894a002203dc347000901e61a2800480ef0d0c002407586820012039c33f000901c619e800480df0cec002406d86720012035c3370009019619a800480c70c240004055860e0002029c305000101461818000809f0c04000404d85fe0002023c2fd000101060d78004807f06b4002403d8356001201ac1a9000900c60d38004805f0694002402d83460012015c1a1000900a60cf8004804f0674002402582da0002011c16b000100860188000803f00bc000401d805a000200dc029000100660028023000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b8217cc2f915e10756399885103a917d603880790a1906c6001853f031e08740c081b08be32bc42fa8b710be10ed61da813286db0db4575463b90e22b9a31cc81f15c518de4128ae28c6b17d457845ed8bda2bc2319c7fd15c1103e2078aec8c5b00044614613922e2baa0d3c1a70ca9182e4398ae68c0721bc57345fd930a2bba2fbc97f15dd17ce4c38aee8bdf25a45764205816608122efc0010615176e4b58aec8ba706844fa45cf92422baa2e6c91f15d5172e48c8aea8b93246c57545c7833e05c2206c40d15d9104e2098aec882f105c57644b3834212ca20ac41515d90de61bc8ae88b8b05cc0194215842a2b8a1bbc37715d10d2600283488b87000c0d8421184222b8a0efc1df15c1076e0ed8ae083c3078457041e383c62b822e0c19b15b61f522d9c19f0f750a7614e8ae4853f0a7c572429b85362b92150c2a115c90ebe1d78aea8b430e04574437f86fe2ba21bdc37b15d116763fc8ae08b2b1fec570458f8fea2b822bfc1a7157d0ede1db8aea875b0eb4575457b93062bba2bcc97d15dd15d65418af08ad329f4578455590ea2b9a2a6ca8515e1152e5408af08a8f29fc5784543833a1b922a0c87115cd094e4368ae68463002433042138a86151c57d4045808a2ba206ac25301aa328c64d8c99028103562a0823101aa084c63a8c5b045e11fc241822103b212641078bed16262fba2a0c23118de31cc10980d598ae035462c43f19d160fc4746453790de2b9a0eec1dd15c114a61b0836702d1148e06f80dd02d1147657181bd0326072a28dcae3031a08a410845199a3a20bc68f4517898205a228ac0d3027e03f224cc49918010dc61b88f6a89ff0dc47b442318462323a241c483185911fe23f8c3c89eb0aa4574816d063210dc1c0423386ae0d6c1a68233145113c67a285bd1e8d13be1418b3d050d139e2db85a515f5137e0c180410509135671c83c31c75134e74589931d1912c6574837900e20dea257c2bb08cd12b641d816f000a05b2255cdab035a36a2254cd7f1ab6358a07cc0fb165203e2253c89f10d91296398886c8947066429944a195d20e0224fc2ef0bf1126e18e8aec884314cc21843b3947611f210bc21715c50e0e0cb8ae485d72a6454e8aed063a142211eca5300c228a2119ca5315d508b618e861b0a1107964c7898b15f9072618c853d0a1906be540893715d906b657382eb11462b8a0d5c38315e106a60c38410821310844c98aec820f0ecc57540e1897a162428440b782e61a42005c1ab093606a40d681d1199606bc119822d001602dc0e48c49195632646568c5703ca041c62b8c9918520382083cc31188a042462b8c991872041a084cc53188231446338c7b02123242116c22d18c208f408c8c76846708f408c823318f6324c0058cac893733a467941ab9a0e341424d8cf5035633da24dc1d1198e098c13a825799d233c20e8c257093608c464981d1046631f224dcca9046232346428ca719362cd464c423183a231e463b81e50427070c62e41d1838608b463141c38462126c24f81d1042612640e1449f890630ba24dc47f187d12665fe805f17fd001e6db80071b7112466f880051be5122e5748dff06b63802244cec509323b1a243cf3b080e3cf21b8c3711ece182c7b2437186e22bc2242cf87034e3e2211dcf8f00123e42119c22d18ce08ec23f81c9188508b61198485090608b2242c47f1881120e61480a51855120657784811bca0cbc6f1448195d6378c46e8de485330a64572447f987202cc61d447d945e2e84515447b8e2e1a5c348447992861bb43724477833602cc14c43d987b22ba2239c8f311f21182061cae3103e11cc061816e88eb2bb423a8ba512d911d64b28aec88e72b8c20180ed103d11c61e8816c88532b940c88428840f2b8c201881f033603b4103446f95e229f45d28a8285470a8c572446d8be62bc222fc9f913f605aa22ec7f715c1116e02c83ac88af1e5c0b7443795d20a9c15482ad02da0f3421b8afa88a309041218168889b2ba41c085110a1201e401a816c889316142c68afa888f220c440888715c2010c07e444596460a12221c2a902fe0a1a220c0ff020a222421dc04315c110e60cb8298886f2ba42c283cf070110d6121808e88670aa41208175050d018647888f702d5017e030805f15c510c629e853f02d910be57583b3076e2c62216c2ab06f510ae4b38aec88530aa4150402b85320a7c015816c884f28fc18e8378884b22244468423814603ea20ec9a7135605ba208c281163a0a12203c59d15d110160c0833e8807207457144018a7e060428643ff8a7e060428743fb8a6a2d0429743f9800614fc0c082390361018603086bb15d50af66b782bd1ae10cd64aa833487df2b9c44483ee86e33d947b3837115362bb21f9c88910dd0fc64cf899b02dd0fbe5738719113e21c21edc61b081d0f5e4c08aee87630ec457543d39a4634e2157cd6f055e35c21e5c987171e26021e4c96f15d90e1625b838482272bbc46c811313090f1e3088284878b1f143dd41a39e9e068c7a843c191122b9a1dacb25025d0ea672e8e70874b3b4c0d08ed4872f294c51943939ee20e4a0d2c1a51ef50e4e0d28f78870b181c2fb43838bee2d442f6433995e218ac19c437d94a628b21b9cf190a823c6a1b8cf650c3a3d9a1b6c9211716247a0d2cf75034a3dda1a8c85d10b6) (ReplayFast.packedGroup 6 0x3342bc40a7814e1bdc07d47898b6605aa3c3c16b0f7e16ca3c2ce831d311e0674c8eac8df3016c37c477991ae173a05fc58f017e16523bbca37147a2bf23bac10902d91dce7a285bf1e8d1dc635e8489034a19cc12b839304e91dbe29c8afa8edb11945b384608ed735346b1476995d61aac52985c88ecf14e42d385328ecb2bbc17a816f11ae17ca3aec92f12562bf23abc0d701b205a23aacae90b22010c1bc4751853a2cfc14f474f81ae0364371474d816e05aa3a5c24f049a1b423a4c0b7038d05460a58afd029b05340a88a2c8c3b181c30e474195c216440c28741037607723a0cae10b22061418981dd0e7b06e40b4473b8c26172409d80c28e7312ec25c81688e6f05a4228871489a328142688af08e5705e4393c1950b8d1c7e06b86f08e2b05e40d985c68e27294c514471186f62d6c1bf470f952e151a386cae305ba0c0a384c60d0c3b18742a34517947628ca25fc35701b21b52211c4bf0a2d0b96168842285bb0b741728afa8e0f06142cd831d045a1bfe5ba85068dfb226c43e863a8df70c442ef46f9806e03640da85c4870b0e1457846f3849e09340b446f185a2025c07d46eb95d200ec36d46e7862a177a372c1930b8d1b8e26784cd02d11b86570859b030a076c5a281dc8dbf08740b646dd8146103a36dcae9063a166c1bc46d98c0e17e236bcaf1152a27dc2a346d5807206fc2e246d38e52150a368c36906d605a2367c9fd13fe05aa366c9fd0d972364316431f863e2ba2364cae711021552363cef51e1d0a367738ebb05191b167488ea48d87399474046c19cca39ea337ce3f1ca919b60038e288cd7384c714448b9c2638ba13bc277091519a66ba8d888ccf35d46c7465b8cb6357a332cd491abd198e6a48d648cb3196469c423f847e3452330ccfb1a2912ae11f8d0e892333ec6874481890219bc7534481890219b47494481890219ac73e4481890219a4733448184c2199c72b4261845e12ac720422f800e12447154007890208bc13080071bb512062408e14845f198411786651b41198632f86631b15197e32e86611aed197632d865f1ac1196e32d865d1a95196e32c865b1a75196613386591a49099e11f82671a2108fe12c823f19f900ce007800d02e6016418380328d7f0f440b644ad906a08e4256467995ce227c396886c8c9f2abc3ee4487956a2382242cab3119d0dc655986fe8647193c191404b8c9e012a0e1c1c30cf1083e0e18c89041e121c6504259838609642428c8a8347068c1b846718ce20dc233ac1a30ce91af633886748d773c5c79546b99e2a3caa35bcf171e511ac678a8f288d4f3bbc781469f9dde3c0234eceb108fd1a6e7448e9e8d273a1c74f46919d123a72347ce871d391a3672e8e728d1738d472546899c6e392a343ce371c991a1613c8e1e839b36540e646839b2e0732340cd6b1b0119fe6b68d828cfb35046aa400b801634c233dc00b1a5d19e66448258838719e40e18c5e8cf3316c63a423b9efe08ea13acf7d0475098e7bf8f8284af3df47c140d581aa3462110c0d51a2d002e06a800b1a3507461108cfe81ab19e412b827504c603540e88cc88cf3088468146778442340211dcf81047506967b981a486e33d8c1b846759ec20dc227fcf5f09fd19ce7ae84fe83473ce40d146719e6e068a24ccf3509311226799849889073cbc241447f9d8611fa149cec105250e9675f83a509123b321d2c3a51db519be747866d9cf219ae73186699ca6199e71e84ab9c4e12462408e1084f3378413c42719bbe09c2135cddd04d5122e6ec82608903001c24584911bae12046f34491892237d2245c48b1c0507366d381cc84bf369412f42519b46094213bcd9f045d001e3328277000e36742558dac800f001c6dd46659b0e198e6b986619aba197e6a3865d9a6e196e69086599a1a099e11f8cf884b3327c107423f890e196413382591982327411f465999d233aa243cc87090b316c63841d997de0762152cbed03b108ee152823b090a3e3211dc23b1f290a961528487090a3e2a243c23b1f25068e0d18f4d090e3d0a0d1c1a31ead126624c8f4b090e3d0224cc1a31ea9120e2418f49090e3cfa241c1a31ea511fe23f84891da111fe1d28ede85270a4c2448ece85270e9476e428d851a1224765428d874a3b6213cc279051a12046f7428d892237f213cc48b1c1509c61388279090237b213cc4911bf509c62458e0884d709ac13884811bd509c62488df884d7122c703426184c209ac2408de884d712446fb4261891638120e6c1cd04c212ac6da4261800e370a12fc29304be12ac6d9425f800e3702128c28d04a212ac6d84251800e36fa117c279045e12ac6d7422f800e36f2110c22104e203546628260844333a4677420f841e09ac12f82511985083e6748cec83b308bc23f8483044207641078498893b127457589e715dd11ee030816b0d5e11ea0d7c6090c3e186c0d7402b80562b9221ac19d016210d20b8c19f037a064c0b84657833a1bc4372408f833a025c04744a595ce227c252449b952e2a7454c849b0a21195623e8a2f0b7a2baa329c19f097605ec0b84651833a033c058808e8c8f2b8451d87d10ff50bae54b82ea88f3067423c4445855205fc2228442878b067c1e244058a7e1012185c001062612e4185463f93b6279c069846680130024563463d955a0c0457241ed83da))) (q (q (ReplayFast.packedGroup 6 0xde248fc93715e124763e485b28e2f1ab438b413380b204ca2bfcaa30afd246e26184c502d1246624a846a89e313c434f491791ce22c23efc0d1036a1f7a48ac3d5120a2bea487c2670cb20f4c1128d08826304c458c813492173a54484c8671d520e923a8c75115c91efe41587be88af115c3c94907954215fa3c0c7810525241671c83d91c75240e22f88c90c590f5671d8e3907aa2ba2480ce3916da38ea362c6c5051923fe4a58aee91f31354574477995d6276c3bc48ed93922702475cae704a62e4c2aa48e98a7e06443d7435b86b62ba2454c07702d921d66b18d788513186c0518288857b31bc43a40099152002215ac2bd056a2bea473c2a902d923961ef860d0bf101be295806f0a65238e5258a5103c92386578862b048a17c246fc945129205aa1f2c3e506220d2c3e548dd80720de246dcae702d60d44399825291af04f409f821302d91f062c387c091ab1acc34bc697016d234e16c8337866e2b9a419cd6f106635c245bc8b7061d233e5748589085913d627a858915d1033e06780d102d12336258816c91973a647928ead1e220a4c463c8611df923160cb87ae918716b429948c18e6a1ccc0b5412d82562ca409648bf816615e2393c1bd0e4d22ee5738735117522f642988bc917722ec57348bd82ea2b9245ccae10b2222e245dc8810c0522e602181dc916f264c577442d95d20d3c21640e1863e0384574417582ea0aa420848b5806a14ba1c0c07300ee0e02459cae9063a1132458cae505422c9414e421595c6085458b8216915f0b4413f48ad82fa1422455c8db0a55229e5738853110214da451c2d904fd22761718ae491370b8c0e54897862205a219ac735066922567118e451c1e19aa3cacaf10c622bbc4a3854a8473347468f823902d9115e3ca845691232ba418e858906f1077e0ee802f03bd00c613f80310505223e57483170b41223609e813f15f5062e0ba818b0b8d221e57087cf1476163a43fc58904591fbe78286b10d7a06947888f25091219cc1c987ee90ef14f418c8506865f23741978aea90eb09643f048738c121f1a19bc731066d21c6001816e8fb72bb454c87dc8f1f2bb43ed85ee8ee32b9c392853683a31ecc6858ae315c233dc11281d11a26349a152c2a50f1d1a7615287708ce30a9433844f19d6a1a72146c4f11d6a0a32241c2a509050e9675a83a48cef1ecc33b42778f1a09da003c7b30f1a07640038e2e84d71e34135465f8f66076432f8d8e84e31e3413846858f1a1a12110c7b3044121be3d981d0847f07643d9823e81ab1ecc06a422f8f661e340ec822e8cdb07643d9878d0cd9196e3d981d90cb519763d981d90cb909860ec87b30f1a098472a44ab83b21ecc255486d83b21ecc32f8d888cb31ecc0ec865884cf1ecc0ec826684b31ecc0ec825882331ecc0ec81188cfb002c33e46bd854a1af20d1c2a5034519d6152867489330a9424c4489854a1222353c4f10d4d1a7e278869e85273ad4149447f9d6a3acc23f486789e23baa430c4f11dd91c7638e872102d508c631785a9092e0b9c325823090bf1c7439081c690ab065c2e3484d8aca101c516484982da10c418d850a894f129c573484782da10c418c850a908b066415047178e2e02da421c2af1af920e651a8a3915f920ce431886102dd20c60808b0f01fd20b64a0894302d520a60698130904f2b843198b9708b91b86570804305a21b82412ce390d7e38ea411c03901f5208657480390e21207e19785f2903b0d4c1ac816890372bb4051861b08191e7664d879d193120560ec87b304ce0f4c32c85191a15204e4fb854c90230b4407d480b877a0efc57d480591ea1ffe4ed89c08ffb0aac19483b681530c7c20480a908551fee05180a508551fe607e8b1d02011eb63d68aee8d431a8434a80b68feb06143fa47f780860b923d2c61b0f491fd6021859b03cd1fb657385410aaa1cb41a847d589aa38b47068e168cf7069433983930fdd002e3d9867b0faa34243b987ed00151f56110800a8ee7089467a44f19dc2134477142a589e22bac7a387730fa907660ec804505491fbe7c2823a8fdb074406a47eb8b5616023f4c51919ed1f9e57080370b16051e0c281dc827704ec0a385fc8b7f16fc2d68a2c8e5f1cbc35680b68fc716fc2d68a308fc3326c0a08c98818b031405c816a828b01643ef4139828a04e42f9432d8bbe1f2c1968aeb14a6184a3efc0370b891f76576831f0dee10aa3edcb8d0791050e0a381430bdd1f5e2d685808fab294c57147d3880e28b23e8c3150f951f365758a530d6a184a3c3c16b0fa61e1a3e5c32b0bbd172601f816c8b5f16bc2e447c78c5617e23e0c58315f51e7e555879e8f7f209c0b747bd86e63c923d2c0a30f49083e7868f208387146468584908233070c08c820e8f7710c429944f989f214ca3dcce430f6f385c71647b59a3a210c68f42259a3a089468f47b3997e061c65e4787838e1e1a1e5c3cb15dd1ec6318862b0a951ebe2978b5f0a651eb64c887030af51eae77c8f0c86430c7c56a83208f53347441d8d1e8f4f29cc51447a5830a09fa3d1c6090bf11076745841d1d191e860c2850e8f3f293c004479b8b7e2b8a3cccaef121e29340f285f28f2f0d941af816885872bac2e48b9f05851e4668e88351a3d1e3e78283730d623c4479287708f1b374c18f8dd48edf14ec3b7478b8be6) (ReplayFast.packedGroup 6 0x289c2a34815830a2052336c66d0901210e493816e8ce719cc1c945b18b62202a2fdc5fb0c022bea40ac61f152a1422033c05f00cd1e8642187a1121d076654d87a1108607623f7ca9d0fdd1a7642187a110290a9654e82a48cdf2a7434e4481953619ba003c8430f421204003465f8f42210c32f468d95361a321d4ca9b075108fe3d0823e8cdb1e84421866c8cb71e84421865a8cbb1e84421865c89571e84255486d8f42210c43646598f42210c32c42678f42099a08cc7a102310f4e42183d28cfb210c33e400b9086002c6a08d56834b2a740d24393953a0e4a56fca9b1cb12b764218d3e95b7210c69e4ad99536396a56bc61f0c12151a56ac5a100f2239a569c85b10ba0184519426191e60982568c1850c12144a567c391076911a62308b2f08d12b361238536959705ec2e34ac9807627ba3ffc1850c1214223e6c9e50f9906260c485c684c3272439287fe845f210c54d87a1045e19bc54f82608cf72a7433a867a958f0abc6ac4ac5947628aa561ca9501462bb2560caf1127a1b5a55fc5bd0b5a28a255ecae30d6a294c31c46678cce094255dc85b140625fa55cc40714552ade5788a9712952ad62cd81dc956705f44ee4ab18a962eac4bf4aaf80f62ab6020816c954f0aac3884aa395d2166c1bb4aa1830a277254fce231202389254ecf6d0f363dba54dce4f1536393c577893b1ca12a6e57683e31ca112a66b484a8841b0cbc091820c858b0b140b646e582f61b92541caed126627242ed48439a66091c69a45ed95ca356c6b38842848f091c57242c3812a2bac35982c288db2bc423685ec9503144459e850c94ff239c2774a7d913e1fb253dc8c71e2123d647788f502d529de17983c88e7b06ec39e4445888a05b2537c66b14db19a413b4a69863a181c28848d5863a1682391c72311ea2352532c31d0a0d0ae66b782b91ae1298e2338b6b08c9298649b8aee94bf1254069846294bb12540698466949b1e8464287e104cd25063928a4c91bf05ac46f862c858725041614a578f66251c23342bd82fa05c2151c8e7054509663d0825905791e8662b80db18b11c2e6a78d6313a50dc64338e30840b162c3d041fb840a07ec1b8870a88db2ddc236479d909e21440b5428183060a0212cc25902321e746424a4d91121502523c0a5014617ba522c1bd037e0bba521c1bb03720bba51fcaf1098e2382512c43102da288618c81c9167a144250ec16d06360c1250dcae7110614da50ccae710a614da50bce3908e238ea509c2511af23632507ce3910e238ea1cac05f072a184a506c1970ca50946240825083b312040ec4277890209da12fc48104bd1a0e2408682839b12040e6422f890208ba336c4810cd9098624082609413186c0c2850716ea1422503c16902f627fa502c61f0a9927fe39c8431067d16be2d585ae93eb294c51949f3884616242c049f1865e173a4f7c0df00ae1712147c295051e13ba17ecaf1127a0bf24f6caf113d7251c2b449e793f624724f1c1830a7e143a4f0c4d31ced277630d827e93b3101c50384d10a11212e68e884b1a3d275e71c89311c75274e1578d788c0b18140d349d191ea1acc30940cb95de2644065857a939f1eb43b249cd90fa222c57e46ab8d5620ac31c49cb933606a24e2c00502dd26ce0168534934f0aa414243c593fe0f124cdc2ad054e2bea4cbc01700220bba45ac1911169265657282a9032222c24c3c5ab0ca921ee57583b71632041a42cc87b1132155242bc85710b205aa4c2caeb0b7601741d649838b7a157451749818b760c024bfcaf10f6615a2240cd9b05b2366206ac48101aa25f468940d581aa34aa4becd1d1a3e342c5a68d0892f70f7c23044cb8482132c42a497381460b4413f8971969e09f220ac06500da10524b7c07b00ea10524b6c3270bbd221e5708881110d25ae574858906260de2180c62b06011cb60dd81448e53010c07c42238e521cb40b5421f8446087c57d46ed8dda150a2fbcaef0af22e8c2fb49519d2a3a5c2698e770d8121865298a32865f0cbc57747b392a22bba3c6cd6f058a35c233fc67f1ab6359a353c8fd14551a7e394872d038d11fe06d8602874b11fc1d2426b88fe1a7a128c25104d508861108d2a8903035469643a590c21a9a146c8611dfd09e61d28e911d550766146878d03b21ecc240427184e21e3413c8e2092d309c470e486784e2386a1d2c3a510cd0a4e75782928f3718c457245bd8b7a2bac52b879a9253005449449038142240a3e9c0ab1402018418f862c8fa316243e9435f86be0f743e846dd95da186c36e400994a20022070c8c901c11e56315879490272b9431888448feb204c57847cb85a21fd20a2c0d102891bbe2c4840708f91b364a686cc8da7214437786d28e5706cc39546fd8dfa2b9a36ac35d0da9128e31584a286c30d843e547df80ae1f7a1c0c38115d10f9626683e490e3249c238893110e11c9e26587268f3f278c3cf496780d601e429647c3909e1f0c2d947118e222ba20fdc0a503f5082e18f820a8cc319dc330496591fa23ec0b5496191fa071a4aec5970b262bea4adca990a9513262648957899605a24a5c8530a8d252654a8af08f9713243e549459d5a0a4a4a0c06115d524fe318854c85ff2bc450182fe925f1ad4201492d80b61712080c039020124ae0e3856892531b8c3e5492593ee2a542a64921808a)) (q (ReplayFast.packedGroup 6 0x7e60fc812e949b31bc5264b939c8e1a324ecc9d9145122e657082d111712e462478464883b02b420e47cd91b21f325a6caeb1c4a13545a6414785a2051a11dc8850aa9069e30b81a6834b069411d4b8f8af62e7c1eb47ff849a283217ccae105f212f42c587fe91cb091447242519ab609425c6ce95052524660698918971725a47184b899d2e0a4a328c24f0ca105e60dc8178959f01642e242f985f22b3a5c3c1df02d909d657483570ea9095e12b8274970b2b9c42988830ee11b2e4fc86ca970720742304b81823212425bfce3116fb391c56d4b699cea1b0222bcd1d1a3e1e4411c8c85095a001435a89e50e061c6444f84569673010c07d4acf95d22b8402185bd165a166c59449d78c1a028c1414833964e2b7c4eb866b106629b21c6c38d159d20c6446883096573a1474c48e1896e18244704ac790a6217c50d426f95ca18ac12288e104de22c232ecd450cba29b4563886c96172b94564816905d3093c1744aff8c1a238256cc13d167117f64c885fc85d32b9417182e8906b1c9447e88fb15fd1de65958d1c8d0b347441a8d1e8d070a3478883731e4a1aec3bc42718d0609c20e6c1cd04e1098e0e68684834b06941314257834a095a346cad90d192b7656c8e6e95b72b64736422184422b7206ac0d515b9097e6c9825e94ab34a456d479994aa24443cc485796162b9a3c3c8570f0d2c26123860288830b642204abb96d22b9a558cb0915cd1b2e49a86ca93072aec578490391ba2ba23e6c7cd15d50b0e5588af08127024c161409d813a240a494c01112511f4e05087d2917b091c45e46e5896a06dc2c587d68b3f131437242db8c860b6a169c59f05a500ce06880328e17101c4c1435f89720d7a0fbc32f03ed19a63858ae484ef19a413b42e1911a0b8457d4829911a20a25bdc24b012e09fa5bcc0970ca12dde74c8e751d052dce16c860296df02c40954137816204da564c359159110d604d843496db0934127881c836b06d40d9816890db21b413b4b0f869a29745b88a5e959306d456445578aae3c6248dc3eb05de246c37246679af2199a4e8c3df08cd1c2e6ad870a879b0f34473465f9cea39fa128c65f04a10e7617b89c087370e6c1ce812a87a70f4c331471b93b62742334c65b055e19a2201c9c90e36100a0f0c1e3161e07820e8c1d115b52b7e7228ade96d706b42aa4b698e322c225b2caf1038e252a152c8c705492d8e26884b712952ce609f8b3896bb1ccc4b24b39896e17ec1824b378d1e3a0c59b46018a222ce428542db8b32180416d81a696b3220c38e8602969f2d3c13b46e583661b925abc2e30255274e4e98ae496ab388c7164b5391e62cb25a8c28d1e212d3e53786689203383c5748aeb1c4a135458348439c7238ec4eb8842912b2b7c4808894969b38b45934b49880e28b25a3c6110a76142a55acae100862ad259fc40715012cee34d8b379d3213c44a288c70fdd2cce574804316662cc259acd9104bd2cce38f881c85a7190c16940f581ea1e3a598cae900860de2597cd2715b52cb65168ba91451223e1dd888e965712b468f4ad18b362b42594c35b06f12c9e7218ade879b0f344cd4b2389220f4a590c249049605a21a4c3bb06912c7e5a7829a8aaf155c78d466f9c8e1a3c56c84f11cda1ac4741866e963b0f4c6a749d993b228b2537c3d30cc913fe241839389fe0e4a240ca6f09012c563358a0f090120e641c8a2e9623386471648cb9c862b7c734466f919619ba586c24515c92b4e73f890a944b2a545434a239b1a0942498c16d05560d223dcc3d31a9e358a3bcc4890cf5159e2b38ae88c0b185c57d42d385a618122ffc7b915bd159e2d08b1506fd15662cd87fe8aaf155c2ac816c8abb0b7c14d42f98ada0be43aa8ae085f3288c2d68ae315ce15b45778a2505f22b94315889f035a15742508ae90ace09142148b1d048a15ac2ae8b130c5616ac57589db11e616a42d185670b7a2c642ff81ab0d7e22342d7805f01a610fc1da476995d624c43b444378ef22baa17cc5670aba2c7c2b5855d14462ba458985bd0b562bac5738a2511e615b425085a91632145c4fc89fb11822c441bc8039086e0bbc17c8ae4944b15ac2b6855d1446034c58684a10b522c4c21bc24915ca18ac0cb84371161288e2ae8ae715e216ac57585670b7a28945138a2315a61b5c5408430944b15745788ae90ace16f458c8a24963f2a042184b1d95d2289258cc9f70a2d2896540853f14491aae3558ae28ef3249c3bc46d580ae034436a46af844605ac35780b685c30b8409746e5849a1b92019c03900652c5e01c85c496270b5c3024b11848e094a456c60911592c36574837900720bc2585c22316111b4e38286d29613227c2538b990a8118d626a8e0c8bff188c2ff8634960f19ac240494b95e22a644a54b0595ce214c3014b0382fa171a580ce390eba38ea23dc17308f5273e57789e5139d2bfe573879d14351a66570882b0d32117257cc2470c0520ee684883b15c52bde247846295eb266c4584af38856232438e47b99c4a2bac5748e0f09aa1ee241dc4ab10751ace35980b68d9723243654a9d893219ea41dc3d30fd21e82130c93304c120d641a883b02dd05e60bc84ca8e77232436646318c6218ac2a642c59ade0b146b8440392ca277c4e040e395c62bac35a889f13ca100c39d80e300c12a6e0c885c2921f) (ReplayFast.packedGroup 6 0x2f9c578432595d60c9458d83b680e72b845748591008610b41a781df0eaa0c4439e40318c1a091457680a3081e104c018807302d929f653e8ae698cf2b9c44f835111d5286e573885314352a767908f591539319629a8b430a61318e450879e98c30d8c52e46018636180210ec2a9043a170a0d8c2a903612a860c2861b12e22a8262fc64d0c5623923bace8d0ee931760db8ae098b7214c54b857492432b8444489210b1d3166022837a98af2bb418e86dc98ab10c45404c538622103a628caed0132103a627cae711061e745d24b998a822e641294b4595c20b440c28147168a076a626cb450421312e123885308862b92624ca3b15c2311e0218ae898472bac2dd805d18462612622c757104605a2621c9f715890a8e1518ae498831b3c57846518132194246acae90b122352185c32b061530fe1948980987b3a1434d84f10d621af40d2867309123c9478888c7128a30ee32f8e9a98730b8c5724b239a122b8c5708cf50a322c8a4d9c9b30a5526762d185a9111926664cc899d15f9231631588c4976b2ba45758bb5077612825fccbf902d9009e57288e702da104401388b0861b0c344b64c3782da0c641824c3595ce214c36448bf8cd2288a199c16d08620cca09ac8bf02690d064ed834098673a5c4844c3195ca0b8c4094c2f932a05b21e7c03901f102a64e480a8879b0aa41e683cf02d930b65758995185705b4155832910f530a6438836c984f017c3094bdf8a522f7a408c72501b62042612c8991142079253bc1e514ed2906520890686130c24578451d95c616d402e851c98472d841d74c21905e08ac5714c1f85b2091c3014c1d95c2162c0c286df036e078220cc31d0831306e2188a9b82da239c54d46af80c21aba60cc34d15d119a612c86771a262cbc3344c1795e224f42a3454390a2150a10bcae3042e01bc36f4c15947628aa609c0b30af52d5e0bc86d090db356c436498993ca1c0c4c443c981622d5a0fec31f079107860f08ae083f307f40fc41dd81d603bc0ee4c11812e22ba607c4510509303624b848f043d302e02b8168981332143f084aa92af12d42188204857b108c15e47839a3a347c11c8ae10a322b8c4ab429b81661e0c095402d808200b414d4c0795c20b640c281dc980b01741da8ae4807b00a401e829a828f051c57047e795c20b443f34c03926e2bba394c0a305a21ca2600c8ef118119766378c850fc21972341cf050d05241e4e3890697ff09145724bfd865e14aa5fdc73d0b221602027c363009d0c26315830897f310c4194853497ef060c29f850a97eb2bc454a8bf48b0f2ec40b641a78b0e191416b81a6809f12d402748af830a22ba5e8c18304f9013e0278ae4977b187c5d8404f977a2bc45778937009e16d45e8832902da060c5db853f17ee1e6c492850c97a32f442184bf78b122ba25fac6cf0a8d2fce2fd850a97e305f42084bef82fa05a22a7c54f0aa622325dec4bd0b6a19345de85810b122ba25b5c05d16d604ba5f6c3b100d60eb2275c4eb08212ef625e864d148a18245de87c715c92e7e4448b9e81a303442e24beb83322b925f4c5470a9a091c40942c7858e0a625f3c3510a8d2f961688b3897c70ea43474b13877e1282320c6411625188e57282450c460ab414f4be186520eec1dc4bdf8e5a05a25eec75708c12ebe44087cf0b291476171851c838721bc0e18b2f04b22ebc6894bd985b22f625edc32902d9013e1b1804e979b2bc442982fc975f342c1f78c6e857b05a422882bc93e722244ad43038332230a02dcbb302d2016c181495b8e3a180a4abc22b02d90c8e03a832289d30aa40b6407191ce0b22027cae915ca013c25a84e8809f2ebc171805d092a04b4058804f0b6a01c44f9404f809e255a274c4e915e22ea42748af115d20c4c2da8ae517ae2ebc0cc8aef126e114415e816912b60c4c5d784510b6a2f5c30f8bb102d9256e4ad8bd111860cbc3cd8631079626444c6819d038e1a7c51386a102de000c0b6495b8a7e05b2191c0650a590b86578885312b501c60cc82e300ba16d4322864b01a612541da8071179a04fc1708bb686430c8c1904bd992e2228a5b7c75708cd0b863128b6f05c208a410d4bd780ea01945e84925924a2bc25eacafb13360b341414bd3812e0a1a5e8c1990a612f3e44487190c752f361898ae8979728dc51942b18562202a33dc2e30605126633d8499041f3c141b9820e976706fc5d94bc195ca0b8c5e0472b84921caa5e4c773165d12ce09f84b28667063c4614049808a0122047c24b011d0c8e1918332978f25944e04bc58926118a113c2270b852f0e16c888901f52f06572862b03320a62422cae50c5621125dfc8810f3a180a5dec24515c921d66a6887514452c4e2c68b128387198459781c314a901c6038816c9777060c20880410a1d06f60de8249032a2c0a5dcc32f0af101c6032807107712ede0c7853f0f5d2ec61548bb0976b0194038887a96df06fc0de81690a462dba274c4bd0c9a0d8c2da8bb5148a13a42c04bb595ca193412286090f8d13a657285b509d2128a4f9c31313e62ece0de81689763060c2084baf80b612fa5d6c22702d92ea642988811749247655287c9123a1bdc441819b05aa0a825d2c603172a15525d1c81d0c7d2e864418b9f8e4a180a5cecd7904bd2e6e2688a2896ff219c5bf42bf857e170a5cbc04301f9)))) (q (q (ReplayFast.packedGroup 6 0x71c501847a81072b9c0418aef126e2bb44a7894d0f660f043af8745111207440ee80a301a6298c08b844115d10776253885b18ce1ab4575835b14b9020e437872b0e2e332c0e880831a12344c5978ae70f521e445708aef11061d8c3ad82d903ba028c5508ae483bb162c57682f5096a176a09bc6b50f25020e3728c390c8a1d146688ae118b22b9c44181b701a60b642c581851742078c0ee80f303fe07d445182871596020c606813715c91b9666786e499a32b9c44f824704a5333e1ab8ae88dcb1b945704ccb91122b9a163c79b058d1c5e3af8ae71112074444f88eb10ba216c6338aeb0e2e0d6c66647178ebe2b9c44481d1113e23ac42e885b18ce2bac5728ae119961cac3a2886f0e2e1ab40e38a2b1452101c2de8ccf145216f4575849500ba33440cc86f908961cb439c873699a30eb4197862d063e2cc2667cd091a262cbc667836508961cb439c8cbd0f05333e63c8aeb092a2ba43fe4ccd95c22ba4021886f0dc21c4468483bb1a261e0c5974ccb99960f045748cc915d61d7c3a28ae7094e217442d8c66999707444448ae699930d3452f4c678d5e280411e45db95da11d42ed831f10291cae3958ae898a727dc23e472f95d61254629472b95ce2224570831306a6166c59843c18e560f044ef8aee87831d7c1e0872f0e8a1d8c4e088fb18cd331e1ee8aec87830f040e8472f91fa1cba662cae9008616441ab84b099872b8c684851914c133062f68b34997f13ec2818378931326444c445a98b4616a457d47a18f4219925f3cbe70ee926664cc8e8a997b0ca429e8c648e57251c5774689899e1caa343c6870d122a7c718449184b212423c9c9e50f2532ee02e84950259226e5718199113519be433868b1c620ea433749d393a6288a476c93311d929866898b2e940b20745ee45df94c218c21aac3550bbd275e051828313ae281265cc61b176132de574835d1205300639987351802320a65ac79714b90b0e3cd87b30bba0b0a659c4b102d90b7e16f8828996328844734caf94a623cc516499f9cd2267c6574b5394a62d4a41ecd671af91a0e1d2890b0d0520de68e8d1f106e20f457e492f94a624ba657ca0f164d32b630f8ac3081d32ae51d8a2e995326ec47d88fd195116d62de85b5145d32a61a8856898a72bac19589848e2b0aec629419383261c5255cc4d10abe2ae2653caeb0b761ff20efc3bb03bd32962038c4906f1328e479871298f731ec57842fb85520bea4ccc9991d19269e0c189a6805300a40f34ab595c2061455a492f925e2b8a650c88101462aca64fc5890fad32762038589145d325e30f86070ae91b6e57480430db5325677888c683130cbc632417782ee0622649c8fd016d31f60be885491af131c63e454995de39d42698e7f1d323a544a28909074a1a0a2a2c8d70a8a1524446486387a22ba2256cd1f1a3a35bc6b8886309590fce1f98ae688770b64440843b01f532460c8853290672c9c4198e3a83bf0c5c1bf403b95c22ba401d81df119919ee57181bf00ae19ea4f5caf10a662bbc3cd89ea868323bc1a0487b80322bac1a782ab065216ac43d4345830e06141a24c8f896e1dbc2874c8d896a15bc63246d987be1b62645c93715dd322601f816c98d323ec47e8c68990f091420849d991e6294c4ec4497892e22321a0c34115d5320e0b588d911bd320622f851698f727dc63d4b8f971e2bba63fcae314a61aaa4adc95b15cd2ade3678ab698fb16441a787ea98f72a5c2ba4601880a180262fc1c715e131661b587de959705a42118aca980f2bc449e8bf4979f2ba42c8804309612c7e5788607096e0c223c7c5ef0f1e029407d429d81660a72493c62b096e23a23fec7fd02d90e5e47983968d4b1a5435280b69247204c2bc461381a61fe214ccb1f05310f0e5748613124602dc1e18c588bd3091c2f44833964e20cc4938e3896d32424512cb691d2d17a62f485688643091c42987a483ef011c19081f68d9723c4365483b926e27dc512460182da10c4300421b85c6017410d455395d20d5c448430f855a154c18747a585a21e923d0c25910751a7634e87a115c12ea64f18b5b17ed1c6e38d8aea974f0c7c1bc41df95c200ec0ef4b4b95da02b405a82f5126e17ba3a6c2af15c906be30481af15e11ab60b586ad0e9908861108d1d01aa21bc67b8cf51696347a48ec84f123929de53b8aec80b7016c571426f84de2bc2201c933080521ce12288728cd3131c62f46598cb219a25d2cae5032222c402087ae917f196445f49f393e62b9a33dc67b15c52e864448c06973f2ea45734b99973e2b9a5bccbcf15cd2bfe5d08ae6837b133c0de423b84762b9a563cac715cd2a1657f8af094b316f452c457595e215d45d385468ca32e6457343e7950a2bc21a5c3e70ca10c2e1a5830a853706b414d46f986ca1be249ccba515cd1cb61218b7886cf0d9c39648e191c22bc2369c9390da51dd63ba8e8a98f300643c14a6595ca114415142eb896e128a031c61f15320bac5768b7514c9014602880630a550a9677882a498ef011407d45c98a1e17240f1485990b22b9a012c0630042009263ac9f7156d31ce4ca816c98e30a4c74a8e9709a639843604c5398a62bb2636c31f0ff52efe5df8ae698d704e40b74c69977e2b9a4a8c95105252f9e00183f0964716f4517403180622bb241dc83b16452c6e3df81f28827) (q (ReplayFast.packedGroup 6 0x27ac318824710a62ef204fc09f014221744f9401595d6005c00a87970e5d25be2188cb08c0b184430247d9896a2a022f1c58b096a2a02294c34d15d113ee12381ad04a509ee03d852884b309645978a5512fa1242139c27304f603ea26dce5f15da39a4742869b0a9112161ff8c3688730d64177881d0e59072e0e58ae2882b0d641778872870f29bc333421f92de10542964207843e1b7a061c0c3040e2d2c3ec84850415094657482a90556128418c88e6810f2384574859b15c2162451d850109da13ec26d89f7145e2f042de8aeb197a31941958087008a00e444388e708a21042043cae90b362b842c48bc115d6136c27689f7147628bc2de8c6515de0cac5628c190e220e1c12880870bc617944628b6f0d4e26fc4a388fb177e1412043c25115d2166c570858917822bac26d89f718321c4457785970a0213ec675879b010e189462d880b054e0b342088439181d33ae47482aa981f091c2ba425195d2166c570858917822bac26d84ed13ee28ec51785bd18ca3064388838706562b142cb850109f633ac676879b0c4a18bc1288c5b1016118c15382cd01b2303a676cae90b12166c5708bc115d6306438884db11d20aaa675c59b15c216245e08aeb124e0aaa282c9f70a0a136c27d850108221c2c65e88e68a0b2ba46758ced0632141420888e699db33ac574834d09420eec2c34ceb95d20d342818b0509c212843cd88e9055533a61e98a131006339e1578cd099cb2cbc3b9811899c729bc3b9866499c308ac10849738c3625ca381c5ab18c917f657787030bf9070e08c81c31909337e0788afc99bb1d7c57040e5849a03925d7cbaf15c1336e59a81d099b304643f48b2e99af1a742f64529842601e4259445b95d614a422d81688c1b18ac122860c99ab2bbc4f285f699a712445374cd19ab229ba1e3cafb13360f1a667c319069133362878b5b0a15332e5728d5b055e32a66b18b9c993f066425189ea99330d6c4798468823304645978a5512fa2e02641cc4d1a2629546618cf717011c163308b1d19ee14643828cf495bb19f464c41cd8cee1a7433f85ed039908fe626823e95b7392456d4a5b9c922b72346ce490d1925a67238adc8d0f25a43434a5992d238ca433c8670d0d288e4338e3284bf35ec12f48039af6288a110c2211aa11ff61108d528017088400540d581aa354234ec0d51aa519de06a800a8cc71a7433146658d3a1992330c69d1a9d096612c86608cb3096433b411982321982327c7fd15d500b6572802d1921170625a8c9e84a332a4578414f91ea320a076c65904a10156401814f01da29642e0864f14b5011e02a80470a3e1442656c34d12310bee17d8ae499430b64650443b910610ea62dcc5b15e132ae54a8cac98fb090463e488f911e2ba263ac9f719550c3e308830e90e712dc4394835906a2b9a4a7cc7515e1194e0d986528adb0d6c2b648ad929e2b9a06ec0dd1159064e12081928bd313442f441f780ca07da660c61f0f61326e7078262993319fc64c41cd966a073264cccc10399319e26889f7039131765728d5b055e1a02497c92f15c531661ac89ee989b046433b4c1195da0aec62b4bc193ee0eca131cd8504c62f0457380d5044221bc33b8d0b19ee046412c8c8518de227c38c88890a8130365728d5b055e20f25e2c31909412f066ad8ae500160abc3404ba1990a1f8411f4b8795da0f7c62b4b4d896a32f2144c28902d92c1630f860907cd2b7e4b28a329597013c62e4a97926e2bba191c96706460dda329c1950ca5289640e8cb2930320840b4456d8b7a15b4516494f91022c12456c3e108690f2624a83c891470d344e848958b161cf42c047db848a2ec209ac35708c504be097849d0269131626288ac8f9b2ba418e89028f53119c2f184628bc317842f384608f270d5c17843c980ba0f223c8c015001a2c8460845c982f60782020c041082101d603a85c885f32b8417c8bfa80eb01d42844763848a1e8a3afcae30b76066423d82e300ba31323adc31f04e91d4e1b1864b17891cae57083170b222e1a38bc0450086163a152ce7515de3bc47358e7f1d3609ac15282930e2e134c74a42898306239c14447179cc21b0c51242fd95e2071c17e4705844a2b8a372cb4d112a2c9a357c0a313b91ab63d98af086132bc430484b7048a0c22335ca0108f91836306864d098e17e22edcb2715be2a7c335447b95c601742dd889a88ef2bb449b87da88870cac4c044398c3e2a5c561827c87b7025c5f2409b95da026c1ed421f883e106c10f43c186ae19342c042d385a2110a143c1910a7e14ba132cc9b193205020ffc31d0b1212d418241f58b7a16b459641e395e224dc17041dd959205a2090cae50b7a294c57182e31782066409081cb989a072a0e8ce2515d61a1c345863510cd04de1a68ae882530c640b640e595ca18ac21c4083810633dc4448ae681c728040ee40838106220c573408395d2020c57881e303a207d4573875f0e8a1d4c16c8aef01a62b841438aeb14a60b4c021889f026e2b9405987030e0a1cb4122803103fe09840cf881d08ce11a408b81290c9a094c082862301c603946068a2f0592101c13281da850f2bac44f8b7107be0fac5778aed026e09845728705048a07fc0cf82ef103a2b24231892f02520adc23b41ff95d61abc03087cc83eb078c574834d1999078e4448ae683bb) (ReplayFast.packedGroup 6 0xebc67a82d100862e5c2cd81850a2a32cc388813d04a20a144ca83bf0c2e10be31783c6875f2ba457584d504b219946a68a6d1ac6240450985ff12d20dd6735829c810f2ba406d885315ca217442d824713ee021c1ba8aeb069a125452b850486eb08f423e83b315c631245a2429d9e0a30f208ec8531b0a00bc434886b01b62b9442e885b048e1fb434f811d080e0a744a6842f15d608f446c8ae30fa6194c599429d848e2b946ad8ea11a8a31bc32c80d5181a2cd45748e0f0cfa3174138886706ea101c1578ae119ea28ec12c8ef11a9a358c5098e1714b20a747ac84b70c122eec61b429d9c1e0abc6a28c6f04b235346b18a131c2e2ba479683af1c1e385c1b984d3129a2ba47968cb91cea285c5c9868f09e21fbc46389451d323a0c4b485ff164e018411e89e511b238b43168ae31c46257c4b18199069a094414e43af9cbe0ea42928e391c762a7c26a83d11c5a2bac56d823d09b6342c3c183af0dc9149672f8e0f18de09646a68d631426385c5748f2d16fa136c2ff8b27047a122c7168d0b14da388c248834d13d60eb2217cae900860d344f58cb31662161c30f84dd0c6223a21d7c491169d0eb63c18a6e853b044c318829c86eb31bc1578d451e5a2bb473087f707522b8467a8a3b04b23bc46a6861b170e2ec41b98d631cea3d643ba8a130d1e385c2788a590fde231c4a283359d323a0c152cb7d15b606a654f8e2c823b1a7c515847d145e0d6c08e8ae900862bac0d483bb0e2106a64298ae905a216f443588690fda2534572824711ce05b40bf82850c3e18c4616411d95d21a7c23e8aeb09aa214c6a28c6f0cb20354606867d18ba361459a82711c1e219c7128371172621a4515835b005e3a8457282af1ab6091c67a82591a9a358c50985ff12d20a9434f8a2f0b7a11f45758a2b06b62ba408e8329077610ba08ecae90d3e11f457584d51b0a214c6a28c6f0cb203546068b351c1e38941b88ae5055e356c67a82591a9a358c50985ff12d219f462e827110ce2e4c19a886b10d21fb44a6863115c228ac08e835b005e3a8406d82471e5a239c1ba8f59075a1c5c0d4861b09b50eb606d886b005e2ba443487ed129a1a7c515835b023a11f45758ae1066a2b94318885311ce0dd47ac84d51b0a3514637865901aa303459a8e0f1c4a0dc41578d5b19ea09646a68d63142617fc4b4867d18ba09c44338b9309a61a447508f2d075a39a472f831d1cea0de47418e99128a0e941d742a595da39847348e8518761a6c4a283a50c362e1c7ac83af05490f2e4f58586875f3cb40438373192a1fba1d6ce851d423d642a44375848e1ea453a849d0af217cc3c580b30ef60a744c6875103362b8c3df8636866b1a7c23e8aeb10a62b94515835b048e187c19a8a670c3e2ba434f847d15d613546c288531a8a31bc32c80d5181a2cd47078e2506e22b941578d5b19ea09646a68d63142617fc4b4867d18ba09c44338b93145e16f443588690fda28ac08e835b129a00bc7508247075a1c5c1ba81a90552239c3ba86911cea0f2c74181091d3225141d283af152a14921d7caed014610321d6c61f15d62ba438883bb11ce10440c1816c866b2ec44f5816c854b2ba4576888f11ce06a438b831d06f1041e0838b67075d00be123885b054a2b8c57282e311820cd40178aeb13b623640cc848110b6217439a81c7005e2bac600831f1b0a214c6a28731190a313406a8c0d166a2b941578d5b0e4a31bc5d082a515c633946a68d631426388c5c5867d18ba09c434389651cea28ac20387e11e5a00643ba83ad10b621744b28735038e30543708ae8875b3bc42ab8431150212ec25b8f5915d2383c50b8e17172638b43478b2712d23a0c74c826b0fde231c1498e95166639fc67a83ac8903239c15180b312450eb67358665090100be1528ae310b621744b28735038e0cd402e802f10b621744b28735038e2ba45158407069a27aa017cae515c60b8c51485bd10a6091c473816d18620634108802f160a1042152c8531a8a1cc46428c4d01aa303433e8c5d1b0a2cd4138885b10ba259439a81c7145216f43928c6f17421f8406d8ae5055e356c123823d19b22bac71281d11a9a358c5098b8b054a34241718e7515d217fc26a896917263a0c34d86e1182a3bc43368ae9008606c40b683ad0de119b667a866514da24047358e7f1d3609ac50580190cda1492505c8e702da2ef40cc82a115de251c318466d8eea2e32292cf2d1de20dcc65e88c7096e3d643f743ad95d628ac2038a290b7a2ba45da8307097632f2152c85d10b61cd40e3823d15d60a941a68ae8854b1c9463787311cea36144298d45190a313406a8c0d166a216c42e8735038e08f47128ae5055e356c5d08cd91a9a358c5098b8b0cfa317413881d115d625943f088c100020cd406d82471e5a0eb400680130e5a0374177845315da397c7ac84d307521a3c57485ff09aa0f6c4b48ae119ea3a0c60a85190cda0a921d6c1c7047a2bac24a8965145216f457283ad17da016439c8cbc875b071c11e8aeb092a25945158407145216f457288e7178a18c430f8411075a01640be8168875b187c1d6832f0a4a05b446f8a0b13c52f164ca816c94ab199c3db49eb95d20eec5e24133983e09f206fc0df026525f658e87e90cc1245e0e387128a4f0ca42938525122d1cbe25a8b4d086205b40c8892711d2))) (q (q (ReplayFast.packedGroup 6 0x2bb40518bc28917028c5e144259b0a2b9c0dd8ae1110235140df8cf510de330c6a68ae30a3234244448c6f092233a4252865d1c32007c00d8ae9084a1b942458b5489333bc44638f591df23c4c35d87bd0931122e2b284b503762b84576801f003a006c0108011001e05cc0068af1127a2b9c44482d9091628040e38a030e66236c24a8ae90536195c622448b95e224f456b89e31965120e2698e771cfd11164f18a1c88432b9c3988ab08267186c0518cb903060aa409943f9956e2bc21bbca3115d2101c624831706ee01e4035852e87eb115475043db9c2e288a1c9c7e118de32146c28ae10a3233d46ad8276849f093c57442f984ca08ba172c99502d9093e5728aeb07b62a5c12787d311b22bba127cae50c5616241ab84c70c9a000454b83930782093c263858915ca0e4c1e0862b0c9a00041728aeb098e16241c983c111e20d5c3268a53163218ac3b184c505de006c1bc42e595c60b9452286f30f45093e57082f91486093c3d143db8cd22bb21c9c58906ae15bc1bc803900021bcc31584c70c9a182463e849e82e3003c379817086eb386424542e586ba06fc2e040cb95de02b406582c083bf077c57442c78e1e2bc214ec5bb00ba12545f0428580322bac1a68495194d0a060b482bb12d909461ab8468845b210c57484d515d5083e50b8ae883a72ba41ab86da83832e4c0d4868c82271d3c2f0402f805e2bba05dc259198633da043c31d06b2240a017cd8501b6214c6a2867d18ba2b941578d5b10ba216c1238f2d005e3a84043871910be1c746428001189a03546068b3504e22ba4707886701762b8467a81191a9a358c5098e1714b2044c0e08ae9005e044c4298ae5055e36146ad8d45010e1c6464280bb19ea04646a68d631426313406a8c0d166a383c70b8a5915c219f462e827110ce217c75080db048e3cb451d8bc1182a19545758e250bfe0d6c24a84d51c5a296c4e88467172639d47ac8e830d36074c5728ae9152a177c61641d39cc239a461d8e7f128a186c07a868283833bc430d837303820374030823d08fa1bbc51485bd03460d6402b842683832bac71285ff092a13541a68e2d14b6228c2338b931cea3a0c7ac80f51675068e0b4873902fa08b202bcae300ae006c44d41439c1e385c5748ea115d638942ff84951c5a296c73488a31eb20a72089cae5010e02ec5708ae910be091c576811314762f0460a8a950caa0d6c2ef8c2c8227214c6a280870e32321462680d5181a19f462e8d85166a09c470788671cbe0ea457684d315ca0abc6ad80bb19ea04646a68d631426385c52c8ae910b61c744a6885f005e3a8406d885d048e3cb477883730346018411e88d90dde28a43168ae30b7a30e40cc8e750d1e13c40a1894d11b21f4c572849512220174095843101662a0449181130a4e239c4c98cce8287388c7168adb1d063a644a288c70fde3d64315814283470dcc7788c4d01aa303433e8c5d166a09c470788671cbe0ea47828ae5055e356c08c8d4d1ac6284c70b8a591e5a38942ff8e2d14b639a43488e8509e23a643588945118e3c447928489034606941c98483041e3be44848e951cea39fa0a1c4b70841047628c8b8114dd03d6745877507ea030e1548280817702ec5758c1915d22b9406180dd0b360614375861b063a1ce42898430818702ec7128e0f10a62b941578d851ab635140438719190a091c06d802f10b61c740008ae901ea2bac57283c9018503d61d78d4d1ac6284c70b8e2d189a03546068b3506e217fc52d8aeb09aa19f462e827110ce2e4c24a8c191d422bb472f84d31cd21a4474287a91e5a3d642a440c395d612545728ac90332308c2938736817702ec043885b0e3a217c42e806108fa284436640bb95d2216c043871d129a000442f8ae510ba091c2cd8185017608f446c8ae30fa630e4564865303322c2c504816915da0b1c0618815160a1bfa061c54d03320b1a05dcae910a6021c38c8c851b0a383c017885b0e3a217c75080db048e2b94575875f09aa125471281850b36253421880c300320ca405d8319126216f42838a09021228a430f80f48187351462680d5181a19f462e8b3504e2219c1b88b931de22b94061816d15da397c49384d316fa3d6428240c3830a111406e8c1b13fe07040e98365159d02ee00c82330c9d024e11b842e810f04743f08c8510a63514637865901aa303433e8c5d1b0a2cd41388e0f10ce2ba40178ea101b62b941578d5b10ba216c1238f2d06e6021c778828506ea3cb4123885301b63614017811d190a021c778828515d22b9442e885b00860b945f280a501262ba42cd804310ba216c030886b15ca0d343af82511966245c529819103620fe405d863881270f6c571809314d608f2049caed126e217442d806110d62b8c11e891714a6280405d80930286030a1bacae119ea09643328d4d14da358c5098e1714b2122c34686e514b60dd41718e751d06136c7ac8a79096e2114377896e86eb3cb45718d09047a146453c822f06e9149657480430b3632ca26dc69b09e20dcc79684db0fde32e446387750f010dd67ac837487b72ba42cd83db0086194c0d88a248a0b1a4427883731e5a1fbc46389451d3239d474143af9a12320a142c3730fc23514637865901aa303433e8c5d166a09c4707886715d23a8457282af1ab62bac71284d5069a2c3c1b88b931eb2) (ReplayFast.packedGroup 6 0x1b6a276c17115c213b42a4884f10a2259439444ed95de1aec2768ae9161d15264408603117626fc399845f158913b60b88ae515d62b845e088e087e30fc441f854886d32bb41ef8353081e28120b8caef02e2193435d42eb823e119a0b8c1710d762bba0b8c4bd15ca16b4175817106d2291427687d686d309142fc41718b5a18ac0cc874b06d60da42fc82ef09ca05c22fcc5ad05d618ac27985f88ef71e6c5dc8c6485d32204301421995ca06641744215842a08642de8c268cdb0d2c44b4051869605a4028866c8e532b9457786bb0c56066459685bd15c2220456284d113f227ec251806f11822be44588aac84cb388c7168c6f15d62ba439482648ebb0d3423342f785ee2f1a37fc6cb189e23dc59644038da61bfc201421b8b7630fc221819907921b7c0da821a8ea32ba418e8cb68e9f31bc60443ad875a29b22fdc5fb191d1cbe404863285630ac4155469b8f6a212c34d41a992d206a452d470f94a62cb237fc84f15fd1bee1a986fa845b18241168c368c03166c30046fb8086166c189837889f30d6c36d44e589ca13e234bca03038e018434b46eb86e63bc479686870d9a0ea459b46e59c3238b437246e98c122ea2116c60913c506060218181196502be00c820e815b02b4057822c8db3152c25a879b00dd1b3670782a48d772bc44298c7a8d572f2412c469b938a1e0a341c79b0a65150e38086e90a8519be4428a39120d105617784148cdb0c44652466995d2010c18e86db16c22a8a313c6271ac504be446812e8cb712dc52285ad0b120f0220ac41517b9195e177887287a70f4c00f46558bb639a231ccd1319c918de4298af08043356c0108ae48c4f19843b98b1c8c431be448d45ff99ae073459a866e8ba72c7466545c193b623d447645238a460f240b445b39cc22df22d1cb2714b5160e06d86028af32edc5fc457786a61bea24fcae516b227ec24f456585aa0914422446d96da11b22afc01f0cc2358a2a4c54907e1103e5768099081d0a9670b82a4882f1054178420795da105c1034021963a00822adcb1d07a5152642089988a5f3534654450d833216ec0e54505973e2bc2152ca590549136e5378a5487a3292451b8a2c84cb383c5748c8519ea2c9c4198e391c76099432d83d10f05131626a8b7e893f091448e44999b0a284a20bcaed063a181c20b440f95da0c74303840e891714fc25b81910c5614ba23dcae511ce204a212c4d10aee28a220cc4d10abe101c23e43978b362ba21c9cae102d21cf43f3433995c62b2c23d43358b12101c51542f98c36106207bc5bd0b5628a2079c0f301ee13ba172c4310fb10a6e6848ae3075e12ac4be4295952e2a1a014c17f005107ce5728d5b055e2d3a0eacb81037f227c64241bb96fa1f5456d4155855e21d20a0c519163a36145728d5b0043358c00fc2af1425006e2be801b001e12f419c8ae48037006c577401d87262b9200dcae5001e18ac57381730036091c1a8824f05260b9200dc00f0c56193425e801b087e1d8a00dc00f097a18ac57381bf15c6129400d8aeb13b6093c11889470c9a06ec570801f003a05cc1da813f027a10c4010816d000a0504007855b0b462b6418c8ae882833194299832f00ca066c0aa8a73028206b414d812b052a1b6457681f3030e1e2439981d50cae180c16c828e83e712f45f985830a7214320aacae30af21e2c14d8b1a829f189c3108afa8283155446d81f30fca16ca010c00f046218ac25e81910a66156c2d185fb13c5006e474829302d9003e00f801d00420044007800d15e2053c57282f90aaa180c00d8aeb15de251c2d589b7092a116c14d8bed02da0cbc2bc879b096a23a200dc173029e0be45738af1037e2b8c0dd8ae1173215545778603136226dc4de87331132228400f801b00422ba42b281c7072e0dec2b48547084e28dc0aa8aa915da079457e875d0ba605043fc42f9837e2b8c0dd8ae115ce2bc40b9835110ba0be421288ef06691096007800d15ce2bc40088aef02e60d4417c84250b5627f442d885d11f6122c010801b063e15941bc448b91be0cbc24a845a884b2b9c57881bf03762b8c570817310ba0be4575835111de0cd65298c8085f305cc5788ae706a22b9417c8aeb15d216244a984310fb21f4c1978c8c85f32b9c5788ae50b560d444a9885d038e1cba149c5ab1699053e57381bb15c206fc00f801b004200440078173001a0b644458881111221f4149886505f22bbc5768ae315e22b941a8895310b62174123833511de276c46c8ae90b1231143888cb306f202940018bb1063e187c0a7878f169629c417a88710d561e641b6433595e22bac19a879b096a16ac4748cbd02d90cd6574858912a6280458289a719650a4e0dd8ae1003e006c149833515ce028c5e1433595822bb217cc0a317850a4e00d801f03762b84573849f03762b84573801f00360a4c2458e5e85272bbc2698e75084a361457381bb15c222046a281bf19ea21bc6618d4d15c61464684888918de1244674869d0bda2cd4252865d1c3229647348e7f1d2a0cd47788d85037633d44378ae1037e330c34e8ae7110235142f68b3515ba353457185191a122224637849119d21a1c252865d1c3229640e08aef09a639d4347826b0526126413c86c115ce06ec570888115ca0abc44481bf15c612946c28cf51a1214646428c6f1a8a383c6ad82f8893f)) (q (ReplayFast.packedGroup 6 0x9a633e867e84cb3d6435e423f9eb219ca112cf5b0d79086e7ad867484333d6c33940cb816a032a10bc52715c9081e4a08ae6813f027c5734201869a0a720e9c3dd0aed072e14c8ae481cb039457241c18242198a0dac4bb18f9048612c866080c704845788063173e1b84574414395da1064574831d010e050a0d4c77b0a6505ae576859b15920c740a18a8080c72b940cc812115e2214c577816b096a16b40d4806303a605aa0d4caed03c624dc54c879b0db20cca0b5cae902422bc4577816b126e252c17f81c100c600b4572819902422bc4577816b126e2d8c0f1879b0ece034c63784310a6616e40d48e5f1b0a06d20e0c8831402214c4ad41b5990a31345d086ab19ae326c0908aef005a134c03182251eb23a8459a81b5041208043e541b59a1630240108e750dd506a630086150c1e102c418416b95d2018c0168aed063a166c504414395da134439c8c9707c23142031c06315ca04840b5814315d105ae2d684b503322bc44298aef03c624dc54c879b0db20c0c29f816c82872bb40168063096a0c742c48c54812b2bc45778937012904ee40e8280818314cc6608ccc80c732146268cf50232335c5708d5b0fc22b940908af11eb200b45778d85115a2cd40e68219190a313467a81191b0a073466b8b3502422bc4570888110a60cec4568f2d1ab62b940cc82e301a61f8401680c107c6018c2dd849500ba10c45b580951cc22ba4707834d053a219c0b683a902761d0c075842708ba2024670413b95d20c7470783731de207d470b8a590286186c0c182171751018e0608e7507ba0f8c6428c4d19ea04646c281cd19ae2cd40908af115c222b47968d5b15ca0664016837305c61f847ac8ea11de22bbc7118ae91c1e219c1b8806309a6078c4a58b630f36217c0fa81b51c2e342c0e0868f09e21fbc46389451d323a0c0d481cb0275018e7078ae91c462bac73a83e107ba32146268cf5023236140e68cd7166a2bc4570888110a60cec4568f2d1ab60dcc78287e11eb23a847788e6102d607d442f87430aea25fc23e86ef15262a345558a3700c6061c31980f113322c042ff844b040d08665768e5f126e252c42f81f509a63a8473a86ea842f1064283409595de078c5b1879b0129081e3e681a283eb321467a811918de157a060c0c10a522972060cc8519ea04646c2812115e22b844408853067622b47968d5b15ca00b43f08f591de22bbc70781f503c624dc17f894b16c6217c63786611ac6007c70b81b51a16205c404879b15d23cb40cc80d3039610d46428c4d19ea04646c281cd19ae2cd470788671c460dc40e084d315d22b84456837305c63a840608017027606a434884f10fde231c4a28e991cea3a0a0facc5715d1072e01c8c5908620824299413b9c5a2c9c057845108f503065758a53126e0c745d1881d02d21b9c196832f00c2287c2e580c703da117409d833d01820bb20dacc85189a33d408c81cd19ae2cd470788671c460dc46ad87e118de19846b1801f1c2e070426983731d4209940d4869109e21fbc46389451d3239d474141718cd22b820b5cf2d1cc2219c1d48e2315d60dcc7828ef10d9a1bac70b8c3d1d163a34716899e82432b94574802d096e18245d4824505c621141348846813b12dc574859b14d210c204ac5bb0af1014611f8b2e805b13b457786bb00a207d44418ae5040e2dc401686d30e322aec201809506b60bac575826d08ce15042dd8199035a072c1d0821a812b2bbc35d84ed15ca07d40288207005a100c5b881990c56048457585bb04da2ba4021834d08ce025449a809d096e22aa04ac71915de1b4c0b58095043104860fa802d0e3205c457786bb09da014444186ff16120482016caef0d762b9431584ed00a207d40da82e315d61b2c01688f70f3a127a016c17109da01440fa8ae515de1aec10381b515d22bac387826116e200b2103caef03ea0144103840315de1aec02882070da6085c57281f509da1c641758aeb15d21be41b4859f08290bae57786cb11ee05aa103c21706b62b940cc8aef0d7613b40fa8051036a034c3ef8aeb04c211cc574820707d60fa439b421795ca07d402884ed15de1aec17581b50e32085c4ef88ec842f0bac572826d042d0bae575805115de07d41308ae915ca1aec27680d315921a2420b416b8dee220c5528aef0d761e740b5860b0f9206b42b241b586d21be40da852284db2bbc27686bb06d2167c3ab421b8b7612dc18042198446215c32881ad0a1a0e3c388421795de1aec27686210ed906d606981b4842b07943c741f595d213b457280d315de1aec0cc862b042900b656482190dc60b8c06981990c5607d40e5806f042e05b40d9802d08720baa10ac24517ca09b44584207899a133c20a41e187521a42028c4ed15da19a402841b5899e086a028cae915de05c435d84ed15ca06d45758b5311e6276c564840f15da0d2c37182e3033218ac57583b300a216f410387e306ee101c36f81e1042a05b419788b480a30d2c37182e3033218ac0288216836b06d44fb84d115da2a14572440f89a227dc5428aec836b13b40da866915d90da6266844280a306643158050840f010c0d981f50e1619b459440518366014423e41b595de05c435d84ed06d2190c3248aeb07662ba457683df0db6166c207820706a620740da85c886d32bbc35d84ed15ca2ba4576859f06d2) (ReplayFast.packedGroup 6 0x188203cc07902d91e263998735038d1e0664283af1a122b8c60486218c421fa43dc4483875e34245718ae119ea14645c087b885d72cac24182ea8ef70cac5ef42cb95da18ac16585ee87ab108c39e817685db0bb41ea47719c462e2c38243ad80c22c62162c0af058a0eb205ace5f083639fc05a47238e460d443b8400b8ffa002a3bcc3770ff9172e0c184310b951dce2ad801f19a2200a162c0af05891db66518d0a8ebb39d426d46278f0a183c269862689b71af43078e7f18e102d672f80b485331e1414c8e8b1d1a39fc4d5877909b6232a3a6c7850cbd1d2e3c58c6a84330e9410c47059c461bec70787b68d1b388c58887048cbf13c44a2840e87ab1b1c1b982b0856b356c57285a30cbe1c1210dc6fb0d1e1edc1ea8905056a284a076c5a3053a086c2788e610d62134c076447386ea195220ec4a913c21a32207ca7b065a103a05ac41d016a11ca39dc83713521a1220dce230835103e132804b081d107672f8aed12161074239ce2308e62baa39bc4b70595174e57585a5077e0eda256c65900a21a742f68d5b04ce18842e984ad17391ca673a8e7e8e0f263c4c588e310711c1670785da8dcf383c373421b8b46232c12f860f043518e670786548c4f398446544fd914a1e7a1e9c0510c4d095e33884ff04ad097e73a868c844b156c12f421b89e2251410d421996a21ae411281a504320dcc02540ed8f0a08944a280ed03490e866a283d2843729ec196821b00960e82076ca7b00960862003c0ed10da3864003418195d213f40c043b38cb20ecc05d4377875e313431c421b9e4a086a025cf2506ed012602580488d8f3be436346ff9c32296227fcf2d09fd0896796822484cb3cb413246719e5a19c214ecb9305391a36346829c87530ea414e468f97261a3a37dc68d0d1d1a465c9869089531a343484121824212a2375cb1d0951176e2ed8a5a8dcf176c73546bd964e39aa2bfc2d90c050f4e35e83d282770c5c09d44e98afe13a2065c0cb15d91b962bf816c8dc7338c3d04227844e2b9a004c9e90011041e0838aea85d328f417446d98df62ba235ec0510e090da613883688d6f2cd456e83688d572a245548a86843b08744a24693974a0aaa2a6caf115122aa42a6452d946a292c56f407b8a5a01ec2064689993a0cd440787c312c9197e32f82768d032bc44a689fd07cd19fe57686f703da1a64160463d8b7618f230ecba70bdd0a6e14d861c8cfb23bc39d436186220d82028c051017510162cd84048cef2bc44fb8c8b058d19d644c8afc8cc32bc433085688ce72bc44fb85688cdb1c9c15d421d97ce1e120c6c18d0439198e57182e301ba147402d46619756152a1b0c3dd06c1197e05787828c672df415280af047200822a4c65904b21a7409084a9166a0a945be8549117d18860908d628c3b358c4e946158d862da2307c65f05d508760bf821c8253182409485588c17166c510446b857611aa300caed063a026a2ffc79b03950ec615d8466844f216c301421795ca0664575834d0b76017424a83b1130a080410b8c7302da147c312862f03062ea430b82268903120457245f985761d720d9c1b30369172e00c8c21153517262c482e48b4330ac575459f9a8a33d40e0874d14250be615d82f889bf091c1f9412989be04a2293c5270a0d137e0c184df199915fe5748589069e0c641dd85a0881314b45ba852a870f1b341c38b7c8187186c5fb8409018515e649b8aee8aef2df40dd80af058a284a291cd090a462b8a2b2c59b15d1157e30d8706870f351405782c504720e1a2a4c0af0471097e5ce8ce704bd149e18e8e5e8a472b8467a851919a5106e20d8e688a1b28ec43044ed93ee126a266c3cd05910ac679282b0851b3bec146449f94a627dc4798485947628ca1e9cae5090a0f4c3f481c0893728ec51744899c1e08ba242c01f15c911ce6198b150d81026e57683e1013510d653d84348177196405d444b928a39fc53d890b0869110e3fe85ec886b3c9477c8f0d05630cb454e422790160ac41134087810e2ba2213c9f718290026555800888371b94574409d95da11f464b809c882f0cac298441581662e3a207c23f0349100e09e880a87670ecc12c43779e5a1222174c9c7112615fa0a1c41b083e2bea04eca3b080e113204ac6c104f1018e5788aa903c500b604e8143012a018c04e8aef02862f345758ae905d2010c13080d3005a1344139838e85d302740318aef1266050c5e68af114020bfc460885305d22b820a1c14315ca167c0cc8376871f166c242437795d21bec585416b8c0e22ca0a1c14300c62bbc04e893316c62b944938c3f02d9050e5758ae515c22bbc04e806311e624cc5b188e108062afc2518430813b0274577885302862b840168ae902d610c204ecaf102862b84576802d0139050e1bb8b9f15da0ddc429806308062b940a1840f097612e45748063069a0e3c29183350f99103e2dd8c9f0861050e575840f06ee2bac57788530285103e1bb806315d200b43778aef128e214c576861d063a1444218440b8b12126a201c853117622b439981c687671dcc53043a184320692028c1190ee601421c7c9bf18d10dde5788b8715d10bb677c82ec86d3383c43342799d2a09e2146c28d1e250cb646386b685db231c78942eb9d0a3a6a14ece830d250a667418e9a850319f4340426d8cee19fa005c00b0cfd))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c570804315ce036c0168ae3113e214c2aa82d9014e216411d869f152e2a6400486db0b3632cc30e870707fd02f605e80bf01ca0c2205fc099017a2bbc73a843b056a036c23080bf0611039615a835b15ce2ba404c8b0f15d600b457187130b3610e4387817b18ce133c31587630ba20ffc0b640bf89a62ba40218ae7005a2c3c5758e23190a0ebc7828ea11936383c6848d85022617442cd84b1017e2ba402184b117820ffc0b640bf99ee2e0405f8ae7005a2ba45718aeb0b362cc418f804310a621646318a971532036c62989f714721c1c36d82d10f1d02fe77883ff0db60dcc72f82390886008459a83db0f6e1b3443386fb0f0a13c44a286b114f6012c33881a509fe3c843d5890b1cfe232c10740bd856a2b9c0168ae315d202645878aeb14a610ec57080bd06b610e45cd837d07a2065c51e80e504dd02f61848ae901322c3c7118e0f1b0a2b9c0168d09190a1de41d78cf517022b8c57085190dd62cd41b8843b15de134c15a80db07ca356c2418c9b10ce190c3248e750436119c24e801f11022bac52987e11e0a3a845e081130ba23bc41b984f10d6202f45738aeb17823bc46c2802d1a121de41d78b8115c614643758b351c1e2ba418e8e5f0d9a1e144a28a7b009619c40d284ff1e421eac05a8277070a31ba05ec305080e32741be81ed017a08fc05f8187199a10c2072cae7110200b45718a5310a62a5c19d87a7035a2bbc612841501c90f965738881005a2b8c5878aeb14a618ac230846508d2326421c849d15de214c54b8a2d06761e9c1e88a3d035a309460980e4856b034c574809906ae118415a843b0c9a2bc454c8ae710a615ac2b98c030f62019c29242b5887602643268af115322b9c429856b0ae600b45718f0515d20d5c7508c9b1c1e34246c28ae119ea14645cf867710de29846ad8443190a3bc459a87e114ba300c00f837310ce388c5778e7512960f6c3db84d30f622b1c37d806718de13c44128277056a2c1c3c286bd08950e163a384768697006c01942cb8072006c0684099861210ec04c82cb15de0bf65738853153224cc167879516c623a43f442cf95ce2a64429879515c20c1c453894b096e26fc3b242cb95de2ba404c82cb03ae2bc2165cae90596010c573843b0132214c54c8795096a23a446742cb95d2026416581d715e10b2e5738ae1087624cc04c8ae9060e252c0ebc64d195902665778099087605ac184403d807a076a0d5c2cf03ae17ea0b5cae7005a2b8c575826101a62d4c65184d115d20c1c57080430f9102661848ae906ae10ec0b5809903562ba4021896b049b05e4396839283572a64573893d10a60c1c2a3409995d20d5c5778ae7005a2b8c429843b127a2ba45c281ab013205ac2c8804315322bac4ed824d15d6276c3268ae90b222b9c0168ae314a610ec49e84b500860264399873511e61d545e7837b063e05b421b87690f0e0ffc17a816f0bae0b2a126cb7306f603e4052861d11e61da43f682f4835705ac21d8aeb01322bbc573802d15c627dc52988f3146628d442988590cde24f454c8c630d561d6c53b417197fe26520b5cae7087624f44298ae1114e22ec3998b650c9a21ca04cc16b15e22ba404c83e5069609320b5c43b15322b9c429809915de05c40b58099035619a457041718aea0c1c0b841ab95ce2ba40168ae3186a229c18384270e66249c25b86070d1230da0b5c16b15e202642d587de82d72b9c42980990b562ba421d81ff0fbe19da04ccae902d606ac36d809915e22db458f41ab95d205ac021855282d72b9c0168ae315c22bac0d5816b06122b9c570843b10a6229c45d87330c1a0bf20b5cca309a232bc203830715e218ac1c2845902d50c1e5738789114d06ae573802d15c62bac5a981ab15c210ec5738aeb10a6229c5e0893d11761ccc30683f8849b249c58f82ab049a1bcc1838820884f2b9c4298c35114e31d4213880f078a2d72234caf108da11a221dcc5715d106ae57884c70c5619340d5409995ce00b45718aeb16a62bac573802d15c6214c5748caf1946101c5008a03010e034c4608537114e10ec57080990db2281a31acb11043b11cc31a88ca815b0dc41b98f050f6e08740568626843b3984366821c900709ac5c6878a8fdf24dc57747ed800632ca3e1c945056a1e121cfc60f073d1d765f18b7d0f8508761d484f1043a1e2a04ecaed192e2ba411986ef047a021c0cf82bb18a21ce404e439f84d61d743c5439987320e7c29847e995d2010c1a68aa68e572ba413a80430e551e1e3c381c711b223c431647e795d2164c589476591d22ba41a6879d02da16f45a489ea8a8712744ed8134847f2bbc17a8a9714e6071c3b28b8f018e150a034c23f06e6012a033c53f19210126024806900cd1f9615d89188fc70b6463b47b587ee333a0ffc5ab096a07fc30f87b4890f151437a420d91a2121c10647df8c5612dc3ce47d7932e0c4c49447cd97c60a943e1c4f10f0a1f0a3e4c273071d1f0e4a2878b9e0a0dcc207465f96fa1e2a313c5a304be189c32f46f58f5e1c0c0c88bda86830d04575411d95c233d408e42cb8dea0b2a3dec35b13d5066e0cd892e803f356c5728483003d1ed63ca879c8f3f2e043b940758b16061403a82048f17097c465878a8f3b23a45fc479986e63c1415281e109e2103c4a28e750f091e2e307865e8c4302ec6848ae30956) (q (ReplayFast.packedGroup 6 0x1ecc4a7803d005a2b8c5758a530b3600ac27c831d010e0aec5cd817b039210040b6409995da02640b5894b05fe2d8c6378ea1140202ec42b8443166a0392053cae5014e238204cc03d15ce00b45718ae90b362b1c04c82331661029e00483df15de0fb4574803d0bce17542cd80a715ce00b4571885310b22bac631803d15d2166c5768a9901a600ac021870f18a62ca451a8a39063e0794168878e814f0ffc61b402b95ca2b9c01e802b15e200243d980a715da252c5638ae9129e12d42c8804306ae034c05a40a795d200f4021855280572ba4004803d0b22290c0158ae9007a010c0a3409995da2a6404c8a1a80572bbc00480a715da24ec573888115d200f42c8804300562bc44a5894f10a61344563858306ae02d613989e30a4900ae470800916e22ba41ab80d3016a118c01e8cc514862b9c440804310a60cec2ee85eb035a283417780d1023e00aa05acaeb15d200245b880d30a8600f425e80a715da2b9c0168ae314a623cc05a8aeb11e62b9c4408ae9007a010c0168ae314a60024365849f090a27ec31588c1159a044a05acae90b22010c1ab837b14862bac3ff82ef05960e54197848b1965029e574803d0086154a01ecae1007a2e7c4708ae4807b2b9c0168d0919ea21bc5718ae10a3229843fe8e230012326c7078d85190a1f845c086eb166a219c1b880a7017a2bc43d9894b1e0a0c1c00f83731d421edc01e8aef014e2ba42c484d31cea2b9c05e8af110a6029c57086771de200b457180090f66252c1838ea119ea1f846848d5b0a322b946428d85158e31bc13b8e231c1e21bc53087fd17021bac59a8371003e1edc2ed8ae91936219c20e84f106e63c143c2894514f60ac43d580b507ba0f8404381a2817b02f44708ae4817b029c00480c515de134c1ef8e5f1c1e2b9c5748c9b1b0a00b46848cf510de2b8c570851914c21ff46428b810dd62cd44338e7517c62dc47508e2315d61774782801f06e61edc1528785128a0e9435880bd1de229ec0928aeb014e031405e800915d2179c2c48ae90459049602582571e421eac4858e7f119638e471d81710d7d02f600485dd15ce214c57780d316e22ba4570802d15c6294c4438a3b0d9631d405e8bae818b03144708ae48227113c65f85f0818b2b9c0168ae315d600245708ae9014e0ba4479888114a6214c24f833b0bce17544568a99060e216445087330d122f2c1f683df089e26c457781e503fa113205ec13515ce00b45718ae5008a2a943e788810d9214dc0d688010e86279c06282450c260b54086829e814f388c7078d8515ce00b46848cf510de2b8c570851914c21ff46428b810dd62cd45748c9b10ce002457683e3014e253c778801f02262bb47118e0f1b0a2b9c0168d0919ea21bc5718ae10a3229843fe8c8517021bac59a83711cc2029c578801f054a326c43387b704be2204429833b1142216400483e3129e3bc45758a5311e60c1c5c288611796151c00e8a3d151a11cc580860f160e09ac36180bc82273a841ee83e115de39d405685890ea2068a05ecaef1cea266426d86c11e0a09e41b98434814f2bb41ef800881331d1c3ee400980122b92031c04305a2156430481db06323224287400995ce00b4571809915d200245788853014e2ba404c8063069a2972031cae7087600245788a9910a6018c34f857515dd029e25380a700c72b9c15a800915e22ba405e802d15c62bac5298e2300c633dc21d8f0501323a846848d85190a1f843bc811306b608cc3878b9b158e31bc0908b3501c9044e573802d190a0ebc3f0806319ee02f421d800915e22a6415a88531e0a02647508c9b1c1e34246c28aef1cea134c35d857508863bc45638b3506e61b6c637886706e2397c2a480be81cb388c707837115ce2ba464d886706e631bc778802d0fc236145778e7509a6356c3c089d30f6e1c14278840f128a1e1436685a31cbe38e471d840508e102fe5f1874c80c7026457480a71c1e2b9c5748c9b1b0a0ad40048af1005a2b8c6848b9f190a0ebc2218b3510ce214c21d867706e602f4440833b11423bc428c8f0501322bac7118a5306e202fc1ad8233145a2b1c51e8c6f181200843db8ae7005a2b8c578885310b23a845778e7500c62c0431340bf9c1e2b9c64d8d85056a0024578802d1a122e7c64283af08862cd44338853087619dc1b98ef115323c1404c8ea10db62bbc73a8e5f09a615d45f18ac709e231bc2078c09128a18cc3c240bd81322ba40538ae7005a361415a800915e22b845cf8c8515c6007c7078d0919ea21bc28c8a6108862cd41ed8c9b10ce10ec1b987e11e0a02647508e230f6e00f2053c34d14b900f65738af110a619dc7788b9f190a2a646c28aef1cea134c2ba8705158e13c463787c3081d002600480a7007a0394184403d8132002405380bd01a618ac233830915d2166c598804315ce034c32881ad10a614dc5b9844719660604086803c817b2ba402182b515ce00b45718099161e2bac069865111422264315843b1102229c2348537159a190c324884f10a208f403084d106fa1c3c1e885f1080e1fcc51e861f0c0e1acc5df81250246046c05e8439141a2bbc0e78214817b2ba402180d3161e119c388849d091e2bbc1b681e507b206ac3c740a795c2229c184400986122b9c05e802d15c6036c15a8ae9013210ec34f823308c2044c2e88aef15d2) (ReplayFast.packedGroup 6 0x114c39682d100861914325833b15e22bbc4a380d315da2a540bc816f06ce1dec5ef84c906aa1c0c2a2804d01f905be5768aef05a2034c19d8af1152a251c3ad82fd132226340218591006e19143258305036e2b8c57589db0cfa33141bd83ad10e21fec4d789c906da2e5c0b6832f12ea1514001854b07ce05bc1a884d10d4616bc6324105998a315c054824710a6040c5cb8515027a05b415a82370aa21f2c39e83130bc5040e578885d10b6214c12389470e4a27242e08aeb042902a666284b501522e6401e85c881530b440698b9702da1514174830703221a0a026c0a9020900de19d8af115de251c0698305036e2b8c5728037072a0b441cf8aed0eb62a5417e8991009a2bac4ed8ae9198a1644021837b10e20eb43fd89af06da25d43fa403795de06e41ec830507c62bbc0dc830515d612d45728aef01a6098416881a704860f940088037112a0ba44ab825b02050f9636c845087c71b6c57643d980122b943d282d1198a2bb41c2809714fd0eb65788ae900860b444a380d317ca05b44088c4b139211e44028c06809b05e41b38ae904ea16440218cad009a10b45ef8451012e0b4a1cfc179060a0e7c16880dd036e2b8c57482750622127c39e872a873f2bac1b387e4872b1aec577438595d62bbc13081a705a212d4069830515d21b645cb82e911290d260c289728373162c18284b515ca0d9c3f581b90fca2bb41a4845106561c0c21843498b5612d4572833b15e2251c1c2839513b610c41a4879c872b16ac25a8ae506762bc44a3830510a608545748c2d086226b41a4438585262bc41c2861f1532161a1c2c5ab096a2bc44a387b10f390d265a181a886772b94122821b198a05b218ac8890e4500c6168803086131cb45ab4307835e255a182c35715d10bfe1238586836f0b440db8ae9198a164402186df03ce05fc0b642fd988e1e3a174c99d0c22255a10ac2930b160b4410a8a7f05ca0b5630f8c6c859f19344398ae4853f32143f08050823f047c14f89a5106d0afe28c8ae1030a2ba40218ab5057d0b2e277827d0c3e091c2a542bf8a322b84574859b18f21e0c466831906b62a8c5b085f515d6294c21242bb95d2166c021818518f2025c3c188cd063200942fa8aa2856b06140d383c6853f047c39d417186e205c20f7cae902d2207401c84b083d307a40f7853084f7101c5108ae884f311f4218840714762a0418c8ae884ef16ec65e4239880e08e45744273926e273a137c94715e109962c48c36847f1464571423b8b7a294c575879c84730d344f5422595d2162401c8cb2806b00d40c18ccc84372b943158994843326bc51642138426123c13d42158526161a0ffcaf112aa21742b4418195ca0abc6ad8d45189a0354606818083fb17b435b41f595e22a541d68b1910ba250c48741ed95d2383c26a82630d15078e08c8ae31a1214643cf41cf928a39fc1d2890b00d106ae16c833a83030464297417b80322eb415f41719cbe1d72034cb510d72099403481a482d71e1473f8802828f2bb418a86dc8283351462680d5075e17b46848ae315c233d428c8b810449044e12c876b0f7235140898490824b013c684411f9342268c34240bd817602f41d7411d81a603fa089c02d1a11039602186f1007903162488b81017b31bc5bc8c84816b2ba4053c6ef045901063048790806b00d4020409d97f210c42de870b0936144204cc0a305ae1864141402d805a2b9a01ecae105a2010c3a0402b8d1e1f5437d401f9a120474571400995ca2bbc0158ae7007a002457887b3003e19a457681e316c61e6c47487e8803f029c0158ae7007a002457887b3129e02645748ea11de2326c707802d1a122b8c6c28ae119ea14645cf81c3190a007c2188443166a219c04e81e316c6134c3cd879d11d22d7c0b6831906921e641fb8e5e813b2b9c0168d85007a2bc45708b9f190a2b8c00f8e0f1a1233d428c81c308862cd41ed8ae91936219c3f08d5b014e026475080090f66253c1b98ef110a63c1401584d515da398418e865f0f6e0dd4712827718de2b1c04f809c814f00ac573803d00122bc43d98ae910a612d42d5879d0862102c3d8409995de2b9c0168ae3084232141d787e1007a002457887b3129e3bc4574802b09aa326c7078d091b0a2b94221809900562b9c01e84b5014e2b9c01e800915e21ecc4a7885300562ba41838bcd03fe2bb2053cae10cd22bb40f1879b11d21b9204ccb3510ce02643348aed05f902666ad8ae515e22e142108ae71c1e3614570801d03ea0c1c1ba83db179a328c2d18e611202097c32a839e807b2b94573802d15c62ba40048b71005633241ef8aed15de0fb41a6862b007a220c39289c9106a1bdc32888ed161a226445089d50e6e1f74541898f01322cc42b38ab90d25026657087770cfd00f604c803d15ce00b45718ae900122dc40158cc9084232143f08aef07be2bb42698e5f1cea0fb46848c6f0956029c49387e8814f2b9c5748c9b00561354712868b17c600b46848ae3084232143bc83af1e0a383c6c28ae1059e00742f6814106ea240432a8b35054a1b0c36082eb171209e410c4099805616ac3ef403d95ca2ba40048b7100563324573802d15c60d3401e802b0b561f7a01eccaf080e249c4f5816c80572bbc57380a700122bc43d9894f1e0a00ac01e802d15c634246c2809915d22b9c053800915e2))) (q (q (ReplayFast.packedGroup 6 0x5c326801300ca2e4409f848f07d604d4231836b00361b44127819f0e3a088c3fc83b50091019611882450c56131c3268065054e0ab43d181a707d61dbc2d48533032e1b4427a40658012091430484c70c5619343d183eb132e01340b486d10fb60892009c013048a18ac263864d15c205e43d1899707d60e4a00dc17906d60bbc18440138036065c0c88ae7046200443268ae906ae004c09a825105e22bdc4cb817300720194574864115ce094c30181ad11121fe40b6810d027a07bc311858515f5006e11882450c5622c457483570c8213d2008c62b048a00440cb88b104622ba41ab864109e90046008864d0cad004600b8ae300622b845758011093e006a008c01715ce008c5758aef15d200e406c836b002205cc0068ae300622b841228a53162e017c118834106a20c54129857f0436145430981ad02da04f40858623089207ba00bc64d0196004400b8656819706f432680cb001a195a065c02d048a06642d6862b098e19345d986d10b020c0c03788e70c1213aa009c00d0026035c3c940c9869e16ac2d0400f8e6606444ca8245048213ec228809f019e072c007803901a2042c3fc40a98626172201fc79b0c562492011cae500461cc4573402381520a4c0118ae7007e1cd403288e08153002401f86090fb605b2032c24f06a100fe0118ae715de1cd412389bf136e00c45708af106a2000401f8ae305c601940278aeb11b22ba41ab85890daa0af439680b1087e0bec096805f0b9a05b4574831910c61282032cae300022bb406e867b057900fe573873500462bc41a880090e4a032412389bd136226dc01f806515da02a45d889950c3e1e6c31880cb0236048c21581fb0bed02a601f816c80cb008c0048247197205b201fc0a90aae2bbc00c8775015e00c4570851915ce002477887e1190a1c946378d850b3e33d443781190d3a048459a82af1a8a29346ad86e314da1bfc13682710d0e3c1414984b50862388c3468b110d22019463285ad1a12122401f86e70c362cac5768e5f04d603843618a7b056239d407e403f815212d401f8ae881fb02543d54065815201942e48ae88153008c004824701522bb465c816d06361b7440d844f00ee2352054c02315ce2bc439a8aef06a22a5433e86810f3600ec054816c819b0d44578402380462ba2026c24117e1008e07e8aed063a03f457680cd01b601340118af115ca2b9c39287350e6608c425a83570f3626f42e486cf058e151c3848cab081a114c1ee81050b0a1634080841f0206050a082cae501ba2b9c39a873315e20d5c4df803115c232042de8581001e2ecc2288ae3093e30b2081c88d059a03fa080cae502da009c0c88451001e2c5c08081110216072a07ec02315ce1cd439989bd17ea17240118ae70e661cd44de8bf50b1212d4081804d00462b9c3998735137a2fd418c80fd0f3609544ca816c82072ea461b40fd834e033406d804d15ca2b9c39284b50f3603fc01f85c9027e04f430883190b52019c0b640cd80462b9c39a8733096a26f44d880a315da2fd401f82d50b91008e25e8ae70e6a1ccc066845f004503362c4822c80470b3c0188ae1137e013457387330e6a2bbc07e84c7190216f42c483c10c9a0d5c3cd89bd087e0fa41f5865b15c6294c06688c90c5a0cbc455802308b5033646080cd033e195c57240fd8c9a013457684c70f36239457240e18d86254204acaed1cbe134c04a404d809a238457240cd95d60164019856f056e2b945f68245185d02a643d8ae8809b26f457387330e6a013406680a9059e0f7c5778aed1076038457389bd0e661cd402681c7019a02a41678aef07be2bb441d84c7137e2b9433d89f515d2101c11640e195d60d2c57440cd87d20b3a054c9bd15ce1ccc39a804d098e071c543861f137e02a41ef85dd05de2bbc576819f1182093c0be85ab01c2237c455819715c902a659084c70c9a1f1c572404d92562bc201fcba904c900c65738030806f002465f8586806300fc5788009006200fc01b861f147e2b92018caed07be00c457240378eb60c145778ae90b22010c1bd804d007e2bc405480d3006e06dc57180fd15d623cc57589db11da2f9452380cd12ee30a207ec64d03ae290c46b40a9808626c43fd88108123061416888e7059500fe57780090b160c1401f8ae90086233201fcae5030a25cc168810501fa034c0268037003200fc54a875b05fa25e413a86610a060bfa01fc019030a2b9460d8237007e1cb416884b501221914325858b020a03f406983ff0c2222345748b97020602a2048cae5007e03f40db8ae302de2bac36c824d0e5a127c1c2408d8122023416f416f807e32b4574403f801212d418280fd08a6069c572818512e605bc0dc858b05a22ba436c804317f61cf41bd81e7119a00fc11a82050c2216c41c241b985a2041407e80d3009a00dc54a875b05fa2bbc4bc87f482df2b941688243012e331453f410595ca04142ea8009060a2ba42c88ae900861f6c466410595ca12f4182864d0012061416d86090ec6321c31484f481fb002457682d101462a84572404d809a251c577404d95e22bbc00488ff126600c4572403b848e265201bcae515d2010c01b864508a6192c19d8af115de034c168872d020a00dc229872d05a21644069833b15e20c1402680a30fee09d46628179062205b40b4873d18962e6401d404d806e) (ReplayFast.packedGroup 6 0x7dc30f854a83ef2ea40fb8bf684772ba465f871117620aaa119c71909bd08b62f68add19b5078e67a81e2844f342457184ab074108966858ae3005a3514110421b98ce2bc210cc27315e108563f78af0841313f457842058c7a2bc2101c22715e107ee2bc8af083cf127c57841d78d2e2bc20eacc4315e1071e6298af0805f00bc57841bd922e2bc204fc09f15e1038e0718af083730c8457841b797822bc20d2c66b15e1067e1618af0832b31d457841938bd22bc20bbcb1915e105be53e8af0829f0044470414380222a1209acac315e104a652b8af082470f1457841218d3e2bc208dc7d315e1044645e8af0821b20b4578410b90be2bc2082c74915e1040e23a8af082030cf457840fd86862bc207dcaa915e103465008af0819f2a2c57840c795222bc205ccaab15e102d642e8af0814f24f4578409d93ee2bc2047ca8f15e1020e5018af080ff216c57840759196016a032c65919ae303405d80d5005a3512031cae301760ebc6378c8501060cda02dc0cf15dd012e57381d50189012657483570b1227ac0048ae105a21d5401e8097048629fa020c24102ed00d617982f6804b186c424401195d2009453c8035008200d45738011004a29e442d885d00c21c4c5718ae5048e2f045708043018e28ac20384b10c56066447388b0808312dc053403595d62b9c0128ae514f2214c12380110c122ec40b6823916461f7a012c009009200445738609004a1b84020888907e611fc42f8063161e12dc5758bc1006a02740b640418092009402d80d300c61ea42f080410bb2190c3248ae503321d9c572848f15e901061b98f050022012401286e100ca2f047788ea100b6034c4bd8e5f0f5239d45c380630c122bbc26980411a1631bc1d98d851a8a08842f685e100ea1adc5f184f10d62388c01a820f166a2b946ad82af0ed6284c3668785128a29ec02582571e421eac4858e7f1196383c3db4075874e0e8c1808ae480cb01245758b0e80b7004401286e101720d6c62184b70dd21824069822d108e0dbc0be80fb012e2072020c011004a1b84020835b069a310c25b8aeb06fa101c116404181a600943708609017201243d4804102fa012406985e100c600943048b87032a171c1048431199a14cc3cd805a8083019404b804116f60fac047818700fe2b9c444807480ff03fc086406580920194177803901a600942ee85e113de082410187ba80eb0fcc47587430e5d0196024801101a611842ec85e1004a1b845878aeb17821ba4218816d07f60c34035898080c701242f5824b016900960248063012e034c01285eb0169009625b8063012e00945738ae300ca129c34f823300fe01d4575406586e612dc00880630146397c57180250a323514684822100922e1c05c8d851d42321458783af15d6388c2f68bc1166a1adc77886e91c1e0dc41078b7d01a2280450189f318de3024094877319ea1edc32e88cb083a2c1c17584f10d862bbc73a8945012a134c03240d1802200940248b0f15d62f0425b80a6816b09242f28b8280eb12dc0088b8700ea016c63a879b04762b9203ac4b70dd201d203fc011178202d2031c02500222b8c30484b700fe12dc03180250c1202e457385eb07d609fc141817d188a22241f9874315ca0d142038a3b12dd01fe03f835b069a310c57586e906fa101c61b407f896e018c01280490022182405c8ae5048a18ac439827f0506190c324818702fa0f343ab8b6f00fe27dc51d8bc116462bac3ce407f896e2b9c05c807f11121c4438b840712dd01fe15382ad01fe01fc4ae896e80c70094261899706a6018c18686e902d9018e4cb801117820c2c575402595c60344570859b030a010405c8ab501fa009403140fd95ca2b84021859b0c1209145d888cc81a32b84021859b0c1227dc1198ae5048a2ec446640c78872133c1ad834d08722bac0c9870f15c502e605c8a97170d02e606380d10172061c07e8011178218245ad84190a161ba429e816c81fb00445e084b70459031e1688ae08173004402480d117822e1c30482cd05ae0b4416c80b9002203445e08407096e08b205cc47d0e2e163c33584d114f229cc50189f30afe11fc3fc80b90dd204fc0b681c7186e14f4423819d018e164c0be825d029e20743d48b8f116e125a068c04915d62c3a067ce7509a62b4a024c049170e2ba2065c0f70e161ef2024c0cb009226fc573873300221cd40e380cf15c6328c5158aeb047205b2067c16d009226fc00880cf18861b8457440cf80922b9c3998735038e12dc574809d814e0a12024cae515d22bbc54b801100922bac00486090fb623cc25b89db138205b4218831915a22b84621827b043232bc2de84a315c50126574834d0091019636086c500c9012625b8011009223cc04e85bb01ee2b8c4fb837d080e08b204ec0cb096e2b9465e816c8093032c2d087d7092a12dc0048609002216f457287db0c56012418c83bb0a7a0cc456888c500b22b840b48c7504f602740ce89611459032e00486090fb62b9203ac2ab0c121f5c4108bef108d0196196828d0d8e012c790867109fe0692008c01115c9016e54a89f7052901261228026803f2b8416880748037070c6848ae31b0a2b9c0f18773190a227c062401799ea04646a28d091702156c3338d5b003d004e571851d05c6016a008c011001209143048bb10dc90046069801115ce)) (q (ReplayFast.packedGroup 6 0x3c575829300622b8412280a30c36239c03d8c1f04fa060c0b6407b852632e40b64067808a2f0a00ec2af1de239d40568d851425005e5768317065201ea007caef003a00240078ae501162b8412380170012003c57288f311ce022c570824704de276c44e8c31019e0664164848102da02cc46c80030af603c4066401795c6005c44f8587157a2cf44178c1a803b23cc574800900ce003c6ad8ae5011633d45708ef1016a091c6a28e0f04c6276c137801906321dd421885c9003a03f4479806701162b840078ae515d20c6421885c9003a02d407184d109761c4c0498ae30136098404040e391e6019c0458ae1001e2b9457483190862172400e80b504e609e41be80e301022b8a07ecc8501a6060443380fb012605f425d8855032e33340e48025168e09cc13c86170b262134576837d18be16f41308ae301fa066444e804511e6324c02f816d0862288413985970b261f442df890d0a661e6c3178625025d03f629981a9113a1fe431780b3092e20a207dcc8502321dac3f082af0136037473a82611cbe2f8c63786650cce0a943c2826b0f162e3473f84731b0a29b200ec4b9064e319413985bd1459005e5748e0f04c600240078ae5055e35140458cf510de03546068d5b15c2330c3b58b9d10ce2b8c28c8d0900ce239c778824704de32143f0801707b603ec0d6820718fe361431d801d18de2f9c003822f05b2176c37384ef0b0e12a459580a50146187c0b6826b15da397c00182f501c217bc3c5831f0b9103ee004800f15ca23cc473808b15c202d4123826f13b6033c16480b302da000c5d884290c3e1e6c1f3857b18be03c635282f4819f2bb465c816c81032ba4033800f15ca02d4004824701e223cc218808b15c20f440078ae50332082405a8009048e276c13789c11386271c04088f313b609bc4e089c7138610c40458ae107a22b9410486fd01fa2bf40f280cf0be60f9c19784d118ca09cc2df408182da239c5d881830b86187c308861704520204572800d012e29fc16c863b0dfa06b407e81e5082a2992040c08109762c0c0f581e9065e1202078caed0c02315c18e8cb9089e206c0b68381012610640be802481032ba43ab8169103a05cc01c882118be1fe404082dd17d1024e57481ef02d21bbc0b98c5e8117019c00780b50012091c479803103722bb41308ae90db22b9421880430e3e166c0c282d10c26145409e808b0ca60772045cae314a61c4c0de8b9b043605cc666896f02da306c0b483830c2e024c458406795d2019c570803116a61b845714067801e2ba404e826f0a9a091c47989db1382145c5248a4f00ce0b6443e82f301e200e404540f191e6276c13789c1013a153428b8a49149e019c43e82f315da154c0db406791e6003c57481e7036e2b8c51d824713b609bc4e08067036e23cc0078ae503ce2b8c2a081ad0332027428b85bd14762ba412389db04de27044e3815715da09545f480a301e200e438b88e7030e19b410f40f184de23cc4ed89c1138e2bb42a981b680cf019c4e18aed0aa600e438b81870e4e3042033c1b711e6003c5728541013a145c5278a4915d20d5c018826f0a9a0024123817715fa011407886470462069c65f84f50821003e007826f00ce03ec56b809d15d20a3207dcae500ce003c479826f029a2b0457480fb02961064142414d80ce09142bf8aed01462ba407d89710d5d03ee069817d030e0534033857f02a2003c56080fb096a162461b415195da09ec3008c1101460c742808a3b103a248441140fb84de03ec47989db1382270c033800f07a205445278b9b145a05b429e827282a3273430140fb819e03ec2a5414d80ce003c0188185036e2ba42cd814b00ce00c40db8ae9001e0a320a5c87702d9019e570818511e600c40078ae90dc2166c5718713043605b2007cae911e6276c13789c1030605345708ae5055205442ba84d10f6223a403385bd050e0cbc2e7814b013a152c13d8295138e186c0074151848a15fc30f827d026a0a54574414d91e600c40c1853f13b609bc4e08ae503622b8c529871306fa2d4c5cd839702b20ffc19f861f035e2bb43d889c3050e23a457489f1001f02e407d815115ca13443cd8287065e019c2de88e9029a0d5c02980a915c61c6c62f800f15e1053605c80fb029a2734301415195c21b840188ae302a22264129429591e6276c13789c104f6270c5d484d1096a305c4f68713019e02e457186e107a22734301428d91e609bc59e8ad709a22b94142c43102da28841398589145a0df42de8ae30332030213dc57f15da180462b831d0146186c2af845507ba2b841f98823188a1ce40be8bf7108d05de5708177013a209c5248a4f0a9a337a076ccf710dd02362698aee8117002457680a315d22acc60840898116022404640c981922baa008c627002203b2139ca3b04f5086610c8aee84cb12b40c0425d89da2bc2015c02b0e09095e31585df15e10956315893e84a30f4c310424f986a2bc2126cac715e1092e50c8af0843b087420d42498c6a106a122c8ad15e100f65748ae1007a09d20fbc0a305f1014e5768019183a013c48f85ad031e12d429f83330a621e6c0fb84b50b5a063c29f8531065e00b40c1817b00320ccc5768c1d009e2bac48f82470e4e2b9460d862f176208a430282e3027e0a8c24080b1093a279406986d10c7e0ed40298c0a83ef) (ReplayFast.packedGroup 6 0x284c528882b101a0fc42918a6d0f0a2c4410e81ce8117053c5724081800e0042031c0d101062304002405f95da002416880a315422b9201acae9062e077c65281c715d5009e6c28a1280432ae41948c64801f28b45968b9b167d00160188ef1000a2b94013800f1c4a2bac1578035183e0b446c280091ab62b8467a8d45050221bc06a8c0d166a09c40e88aef1cea017c469851901a632140e184950ed605b45098cb917162bb472f857709a60ea40108a4d170203bc6028d0880bf0014572800f15d600d416c8541035a239c16b8c1f15c616ec0cc82a10c5e18940318ae5000a003c5758081006a15fc05a82d90a8206b44738c1f03320a84312862f08f616ec16480b315de09bc16682d713be2704240857b065e2ba41a6880b0e220c940838045087e017c62b810512b20952031c49501a601740b68c050a362232010cd85004207cc366824902d500d60408031000a2b94013800f15d62ba400488e7006a029c03180cf001e2bac0138ae5000a00c40408ae900c6032467a800911ce00d40538ef10c3e186c05b82470482090c12d84df15ae152c62284d106562bbc73a820501162b8a05bc063001e2bac5728ae9001200144738035069a13bc04b816d0862000c0c880e3014a00c430886170c36187c0538ae901022b94007879b0c5e09543ca8aef01a2033405b82f50582291c4d681390e96083410540e38f5e1ce426e84d711b9033e2c382470c06094c445887d02da2ea426881930a8e28ac0ae8153146e0bcc1ce8aee816f2bac1a686a10d2a02dc24a80d300be0ed4201833081932ba41a680090086061436c859b0e220de41df83bd01c6185c26e80cf02da032460d40e38b0e091c30187f1071e134451540cf8482096c26f87571671018e0078aeb15ca00c45748009000a239c01a8d45069a135471281ed1c1e0abc778802715c233dc3708ab5030a1b6c4378ae31a12397c06a8063001e2bac574834d15c2010c38883bd077e06142cd81db06f20024040800515ca009c30f861709ba033c0408ae5004e003c57582470f2a1d92067c0c902d9018e2c3827d048e361403180ce81931d9411a842e810303240048d45010233dc43780d506b600c457086db1cbe2ba43708d0915c6061447e88fb019a15fc55a800f15d62b9400288e7006a0abc26a8e2503da383c778802704fa361403180cf894a356c60682bb190a1dac59a8b811cea284c1b8838703e60a641d489010492026613580e10f150206004800f15d60d6c0028ae50192161c04081850db2114460d81c5028902060048d4519ea21bc06a800f15d62b940188ae9000a239c47e88fb019a15fc01a82af09aa38940f68e0f1de2009c2c384df1b0a31bc12c85ed166a0dc404080a30f06397c5be8d5b0ed6284c3db88cb083a0bac135878b01c224040f9849101322932064c8fd11f603344dd800515ca003c575861f15ae1e5426888e902d902662528d0a8103239c13e818302d900d657686010146186c550835f09de01340408ae0806300145728027013a2ba400480310132003c572800515d600d204ccae103aa28ec06986a711f626ec209861f129204d403d828311cd01ee576824109be208c01bc71508a100d65748043069a1b6c01b8aed048e2b02018c02705b215fc1688203016a2b844b281d4800b00240078aeb000a13440658ae5097200645758ae9069a0c641dd864f13d61f9c410848d0926135c2cb84d908a2266c208400595de09bc73a853d001e2bac194801915ca009c13b8cbd15c616f4065809d010603447788ae90fd20d341dd8ccf14422b8467a8711104204242038045145a23f44da8965019a0674002879b0f5e065c09d808a800b2b845778005003206bc2bd88470e02061c3df859c804f009c01a8ae2804f01ec04e800f15d600c45708ae915ca009c122809901460d84577826f0a9a037443d809b0a82180c10188991142091c05a8c730a5a09540478afc813300c4570807b147602740138aed014e2b0403f80b515be14b452880990a9a2bba04dc2d911123114219816c8133273452086750a8101ee0188ae1048a003c5758ae915ca0abc67a886f1a8a03546068d5b09aa38940f68e0f1e0a3bc41b9803519862bbc73a876b00f62e745768e5f06e2134c5f18b7d0f0a09ac04acaed09a6383c7128ae5055e21bc06a8c0d1ab6330c3b58b9d06e22bac57484d51cbe2df43c28d090a323614025801b03e6240412486c301c2025421a408b95da134c5758e2503da397c5f18e0f048a2b94157886f1a8a03546068d5b19861dac5ce837115d213545be878504d6342428c8d850096006c1f984a703e631bc642890104921f8439480e1012a0764176402795ca009c5748589096a05940b1815f02ce2bbc13789d500f62bb417989c111fa23ec51380cd15ae2ea461b403595d216240078aeb00622b840278aed0c022b941b087510579009e04e816502c606840b0816715d200c45708245001e2bac1b18ae5006a2bb40518aef04de2754045800f15d21e6c04d800f15d600c4570803515ca091457680a315d20d842bf861b01ba21ec01382410101022e2b487f503fe091c03f861f05ee052440f808b092a08c443d86250ba6239c04c8bd4813700ec064408b848e2bac2d583631859020626f8c44806b05940b1816102be059c0538ac100fe02d401a8aee80f7)))) (q (q (ReplayFast.packedGroup 6 0x187c66681870e2e018c1bf408d8bfe152a03dc06915d22d042dc85a7002a28840b680030306278c0bd861f0c22185c302807b04661c6457282e308f610a4577821904ae06bc35480b503ad01ee2dc85a701a6223424781f915362b92031cae509be1332007c00f0862134457281b102da182c57440518f362fac299400f95d2010c0c28431001e0634572400f95d211f42038015086205b443b83190c3e2ca400785bd15ca095c0cc8322804f009c03d800500c600bc06d8ae5012e01446518ae3036206cc574881d0a49014600a807b00c60024002872518de029c0328ae5055e35146ad82810e6232143f080510ed62e7413880f5004e00bc06d80a31cbe061404b80a5182e031c30f85690f3626c44df8ef115d638940e8875f092a03dc2b284310f3a28a4046850709761ce40ad86cd063e1e5c37c8059020605145f68d851a121e8408f8e7518362bbc53683a9038a134c1248cf70f0a122404c408f802a2bbc73a84d3017d02363f080511b0a0072013ce0f15d2098c67a800901ea01ec002808f190a06044338d5b15ca018c0178015014e2b5c0138d451de226fc515833502da30dc0468319047212ec25c8aeb03de03ec577402781ea00240c1878d18f22ba470782631a8a33d4778801500f610c40028063014e023c392802f15ae32145268c6f1ab606043f081c1004e219c1ed8d8503e60dd42ed841d01fa101c283831d1cbe1954175826b0f160384480876d045d03f64df8a2a81eb01ec00a8005005e2b02078cd85001235146ad82c481c70dcc5748e0f188a0d7c73a8e2300cd006e11f801a818b2b845718519113e34242828d4519ea03140f940db802a018c053894b002a018c0538ad7015a2b92067c015123e00b431b894b0da62b8c33c8c5e80cf2e2c03340c99b0a351400e40b989a62dda05bc2a503c100ae01b8a9f005500de5778e75006d02b60c282d112e222ba047c7310009022e1d489e103c101ee0a78ae480ef1e6c5fe40759cbe01d2034c6e115d1019e3db801080bf31bc1a38c8480ab01946068c6f068e0892025cd85005a0a6a01bc68f053a134c2d9403595c233d4025401d95ca356c0aa40178ed6009a00ac01d15c600b457680150c362b9400b817d048205d425d8024802f2bb400a8ae9063a206c300861b002e2bac608881d010e208420c8ba9115100766c28aed00be2b8400a801715d60024574831d0dba00d473a8aef19ea21bc6a280d504d22b941578e0f0a3200747118ef11ab6303459a8369015a284c0e1876a806b186c574831d1d420fd465789d9089e114c21f840702fa021c235401d95da12dc0a18ae4802f005c00e8009002a2ba4576831d0c36028c01a818315ca32e45ec82470c062ea429f8507137e2ae201ac01d006e00d45748ae7000a26fc19a89eb02d900de00e8ae9089e315a01ac01d00c62b9a00ec01d18ae2ba200ecae700be33d443780091a8a0354576801515d20c7440d8e0f04c60d345708aef07be00c4069861b01463a845728d5b181a00dc12384511b0a021c4108039166a01dc5e18867006a1dac00e816d1c4a10645d4403795ca0abc02f8cf510de00246a280d5181a356c5748e0f04c600545708aed1cea2bbc1ef861b1d423bc47308cb901ea00dc3b58b9d10ce1f346c28a12806f21bc661820102d900d608c8939190900c657683dd028d005e5c38ae8802b022c57480150d5a315a00ac05f011600c45718aed005a028c0348ae915c207541ad8ae5002a036400b861b15d9005e01b8cb918ae10f4653401595da186c00a806915d62ba40188ae3005a022c02f8ae515da2b840ea835b002e023c0188ae3005a2ba4573808b00be2bb4051806900aa2b9400a801715d62b840ea835b14760b6416b857f006a022c00a80310afe017c570824714762b8c0168ae5038e0754575835b15d200e411d403580ce124c246807b15d200d418b87170fce272a03dc03115c600b457488e7082205f46084067895e0444653401780be2b8457680a3183e01ea00ac06915d62ba40188ae3005a022c04e8ae700be2b9457680a315c228ec2da802f0cc2151c384879b0332005c00a8719172a06ac41188e7006e0a0a00acae303322b840ea835b15d628ec04e85b5005a0f24171805d002a1684108809b0456019a01bc241006d019e50a859480ab2b840ca81d51476001406d89b9005e2d7433981230f8a2bbc05c80550b2a019c2ce408f8146186c4ee8501079501a6045805f036e2b82018c08b013a017c5708a3b08fa017c570808b011e091457282af19ea21bc6a280d5181a356c0188519038500c63b58b9d1cc22bac57484d51c4a383c1b88b7d03da017c570808b011e091457282af00623a846a2851919ea2b9c6c281951426292c5288f050f6e097c465860f128a0e940348aef0c2a24040f9804b1a12206431d887d111626644858e751cfd00c6045808f00622b9a047c05f15c2022c04e8a3b145626fc02f8ae10116097404787450e86209c4038ae7005e23aa047c08b013a017c5708a3b1cc22bb475080db08fa2bbc73a800901462b946ad82af19ea21bc6a280d5181a14646378113173a09a413881d1011e2b9c0178a150ae9023e570851919ea31bc0898009055e351404e8a3b08fa3894782825d15ce00bc2ba808f1b0a284c36683a9016e16743f18594816f2b8428c8cf50226) (q (ReplayFast.packedGroup 6 0x3982002c0050046009a0adc3190b9103960728ae082b305f4260887e82af1144169809707aa05a20aac6390d9a183a0a9cae7111218ea032cc0d00ca03546378c4d07de3212008c0990021009604c802480db0264036408f8132023a062c0990189033e04c80ce812b026404a40538132014a002c0990009034604c80d082a302640fa414f81320b2a048c0990121053604c86d6829702643ae414981321f320a3c0990f15051604c8204828702640fd413b81320ac209cc0990d7500be04c802e813f026404f413581321412097c099037104a604c81b6824b02640cf4123813205ba090c0990825047e04c8574823702641f341138132093a088c09905c1043604c8be88217026449241098132252a083c0990251041604c824a8207026409041018132046a07ec0990d5903ee04c810a81ef026436b40f581323102070c0990201033604c80cc81b7026462f40b5813202d206cc099123d027604c809c81af02644a4407f813201fa064c0990c6d031e2038c4906f502ee05d840c806f219c1ed8036817f2bb472f82a5014901d603a8aec817b2ba4575834f1769005e6a28ae51ab60abc00b40bb955e144a021caeb1c4a010a05cc7e1190a099c604812519ed010e5748e0f098900a6168859100861cf4014816c815f0d7401c8378814f2514052c0b915dd01de3d680770bf9012e6ad804a80bf21bc32c8c4d00be33da03cc535136601e41db4099829e2b92046c1e315c1020e67b886f15c2342457180bb14c20ebc22b8c6e80f708c4069849500b21bd42a283b480d7108c43f81d317dd018e02c812c80a32b8c6848377037e02f2022c4e900990046572834d0b7600b400a819915de247c008804508de2b5c3cd840906520cac02884bb16ea1d5c0b688e703062ec403585c280a316ec0cc8015008a11bc3cd840906522bbc48f8ad70dae2ea40b64045802a2bbc48f86d7033216ec2688cbd00f5004600a8aef123e1b5c0cc85bb0022134465e807a80230054577891f0dae3bc40128e75033213542dd802d1a8a009c2378ad70f361024194832b0f0600440288aef005a036406b84510e722ec402240518b7601442dd8719172a06ac03140518afe014403140119ab60abc112883d1a1638941b98f051d4232143af83771b0a33d459a822d003a2e045c581f31622004203dc43102da060c0604063802a11bc3cd8027042a2b940cc840906522bbc0128e25055e00b46a28c6f0cb203546ad86d71de2019456b83731e0a3a840318015042a2b9456b834d005a0ca4195807b030614fc5d8806b153501ee194816c80c7342c0b688e70766060c3b5827d1b0a2e74051822d00c501ae22881f1007224b2031c01d1cbe2e2c0dd808e80a30fcc3704045804a2bac2dd8ae5197a05b2012cae508621b840db802509a2018c022818900a100967078263086239d437081b7001e33d47788015123e134c0168d450dde0094057820f0f06060c035824715ae149c036406b804a083c3778e0f04c639d437080991cbe06dc0078cf51de20054269802d1a8a31e403640258dde01ec70782631cea1b840db800f19ea3bc400a84d3005a3514022808d09721e0c0418e750862383c13186e1036e0d6401c8821004a383c131801509a61b840db800f19ea3bc40168d4518f201ac72f806c804b083c0b682ab0962388c20c868b0049020e22880991cbe01b203dce0f04c61a2c0168d450dc206dc0078cf510de035400a8c0d0dde383c73a8ef109a6009c75080a5005a351437081b7001e33d443780d5002a30347078e751de2134c0138ea1001a090c03d8083197205c2052c0a51c1e3bc400a891f09a6009c750824715ae361459a83710eba397c04387390889029604c8e5f0eba0dc46c28b3481331b840db802d1972021c03dcae5041e383c131816d011a1a2c0b680091a8a003c67a886f01aa39d400a84d31de2083c70780271d4201ec268873908fa303411c8e2301060dc43ae8e5f01b902367118045069a10644f540839b0a2cd203dc431008a0092036c86f01aa009c7508d85038617b459a8867003a1f32035c31d0c36021c20c8bf680a301ac7078ae904c6005448f806300a201b46428cd513122b940598a0f05c61a2c012818305f6091c060406d80d6018c73a85331c1e2ba4131801509a6003c67a802d1de2009c750806d048e2b940c0862f0c4a219c1b88025030605ec5d48cb90c2e397c48a875c80db00b46a2800f19ea21bc06a85ed00c601447078ae904c606bc03d8ba910ce0092035c19915c90116218806300a2005448f8e2300d605b40c7853107320cbc1c58ae917521c440d78b05008a091c05a802f02da063c0138a5d1306018444e810512261202035ce2304ee2b92012c02d1a8a003c67a808315d239d4107801509a63bc40138ea1011a05b4031802502fa0264035806d03ee0d64410409998ca2b92046ce5f0eba0dc46c28b34810721bc06a8c0c80f7361459a4063805a35140078cf510de035477883731e0a009c75085bb1c462ba4707826300c631bc12c85ed15ca356c157876b173a219c1b88aef00f6009c5a085b91de20dcc7828ea103062ea40bd86110c36185c48a8e5f16fa023a03dc20f1cea0324033406380d22ba45a085b9002a222403d840716b6165c37781a50ada16fc041810b11ee018408680cd10f21bb40d680b3011a) (ReplayFast.packedGroup 6 0x94414f8c4d19ae005c1578b9d190a31340018c6f053e1a741368cd704e21a1c00a80190aae3bc4782800a80432b9402b8015003210c400181ab005a397c1af861b0146047409e813f00961114203805d06b60d942b6802108a20a2202ec00515ca111424a80d314ba118c1fb83fd010a2fdc0b68cbd02c2139a025cae51cbe000c05180dd06be12ec6228ae8805b361400a80190aae32140018c6f053e1f8402580150032155c6428c4d000631bc14f869d005a35142f68add166a0074020404b95c6017464d811315c233dc132804b00810176626869d18de351411385ed15ba2cd40204057800a2b946428c4d000631bc14f869d04da335c06482af1ab635143b58b9d04e2005400c802f02ce091c2ab8ef11e0a12540698d850c76007434380571b0a2b940b780c9055e000c637829f190a313466b8d5b1a8a1dac5ce869d04da09c400e8687048e005400c85571de23c1406987e115de01741e4806900da05bc572801500323bc478280031972028c650820f01c501b672f86cd011d0176572816f1cea2bbc06482af1ab635141238f051a121e8453686ff0016397c0978cb915c233d410785190101015e57183c900d216ec0058e5f0146328407c879700ae12ba020c16f1de23c1434386cd011d002e0b786cd011d000e5728c85189a000c0d682e31b0a0ebc0448003035a23ac5728005092a034c1b1800b08c631841f083dd0082000c59282e7048e0324051861b00da239c145831b011a19141b1849501be01742a785610ae21442046c4af084605f42e385610a11022600a88eb0032335c0e680c9005e3bc459a8d4502a6155c00e8ae10d0e05c472f816f1e0a1b34047406d95ca1254026828302d203bc06f400b95ca05bc642800305c60ebc684800b0ef22b8c0d6804100da022428c80a9006a1bac6c28b3504e233d43908e5f15da3bc41b18f0505260dcc0a18aef1cea134c0898d4511ce02343438be309e22ba42c488eb012a091c06688d9020203cc1bc40a9800606b40448367022605d2044cae5009101b60368883020901b600181ad02a62b841b3817480832bbc0028ae501a612541b1808900ba01b463083e1095e2ba4211804105562352036c08915da0364036409182f22b92036c363000606b4048815311d601fc036409195d22b8445c8bcf02fe05b2044c00506c615f452f406d95da035c39f874715e50176572849501a601641da80eb0b89010e19c8ae480332b940a180d701ee027412b8247016a01fc01d813715ca05b419484950032027411e8ae9055630b40638b2280332b8c02e85bb0332259c1dc400395ca024457080d3092a022405880cb15ca39d457780b100062b9405884310aae321400c832900860a4c572404380122ba410082ab199e05041a6800515ca05bc707826310ce3c1400a849501a62974410871107ee1ce40758e5f197a02ac1da83ab013a010c778808e800705b4036800515ca0d8c57085cb030612540698ae9020e3324001857d1476132c01980a902d101b65728ae10b96060c28c8cf5002a00240a184d31a8a383c1318003080e28ec778806d010e27fa036ce5f00d9032e571805d0b760ed407380ef01962b940028ae3092a034c009804f198e298a065c015028603ec26880cb04022ba2065cae5005a239c065861f021903ee572802d0f3a09dc14b8a7e81132b9407d808909a2034c09880eb092a04ac65e839b07221c42001cae50012000c57088890d3211743a187610eb204cc26f8bbd058103ee572808901a604c407780e701222b8400480fb09be29fa044c09101a604c407780e701d61254031810915ca034c098813f092a0224218861b0c2e184457684e702862c143cd81cb032205b41948c6509ba135c29483788213042457284b908a200242c3827f0a5208e40c384e309b22482084c0090156032e57288e717a205b2055cae5019632f2048cae502de0abc0698c85189a05dc00a81430ebe04246a2817101aa397c1368aef09a605ec6ad8c0d01222b940bd817715de00540a1810905a21254058814b0c3e2b5c12b803b02da0ca406584090f3a02ac096414b95ca02c40a181090862061424a80d3015a039c1da80590e72052c2cc870b029d052e28780d7029a095c01d87e8812332ec09883af01ce1dac0568b9d0c3e185c3088ad704e2095c04880b500fe00ec270823d041e3bc471281d11cea052c00b8b8a82f7134404e817b15ca05bc0bb809d1de2134400a8aef09a6321462681430212351406a826d02e2397c06982af092a185c3088d5b181a39d4048814f0b6e16ec2d283af111a1dac1da838d173a0eac71c82711c4a07440a58b8b1b0a284a0bdc38f15d1053e57280b30862050c0c282d1092a034c3ce8c65197a1e6c3178291052e0cbc0b68c1b029e0f5c11b823501ce264c1e383b5071212ca048cae501a61254044813101ce04fc273879d197a1e6c048410982120264126417780120d9c0bacae50526058c0b6412d95ca034c1da812d01ce0a3a0b8c34915c905be7508005800a2b9a0a3c4f1128a034677881468157016439c40a181560284068823c81cb03942e4416b813a14320b3c2d90a8105966c28b3482c716ac25a8157032214fc20b40278c36028c013816c82c31894187415f86be03740b4415d95c214646a28d85006a07ca013c8e717a1008e5f18771009e))) (q (q (ReplayFast.packedGroup 6 0x2cd436680a5128a0dcc6ad828106d239d4269802309e229ec09d87ab00a6083c03a8e0f0f6d001600c8d85000a0074013400595ce00640098ae5002a16b425a8011190a279406c819900ee000402980691b0a1a6c0028cf503860072002c58b0009009e573802b0025004600c8d85004e007457283af0b1606c4002cae50b5a12d41728bd702d900060048171000a00b45748001190a009a002cae915ce004c00280250012006400b800302de00546c2817119ea21bc06a85ed166a2e2c0028ae31c1e07f4684803506e63c142698ef11cea004403384f101e2034434680a6805b00240098ae7003205c467a8ae1003600945744005800a00545728ae9063a16240ac835701a603740d3861b04621f6429c80af03ee0ec403581a313261274247832f0a42011c070876f133602cc2ae400195ca001457380dd01a6028c1ab8159000216243a84001895e05a40938117000200b42208122805b00145728ae3097e07dc2c4831d0fb214e429d8357034e0acc257807d0afa1c32015c05101050056572801515da037401586d1006205a4576801515d200e4448402b80122b9457680a3002a186c260804d02fa2ba42c4831d0175008660680210449009e00c8cf50232361400e40218032303403280ed01a9007e1578ae4803300246a240178006388a009caeb00072b9c00140119cea00aa001caef0006004c5728aef01b2005c008809d01ee02d403f8021025208f466e4011802e0064577801115d1004e5768015002600141b18a5f0ac615f42b9861b003e04d4572800506c612540698045010e12ba009c00518c20f741f0802d000a2b9409c80a306c6297c2b18c6107ba0f840018013000a2b9463083dd07c202d403f8061004e2b840b586628027004c44f893903562ba4447809b00e500b60198247004e00145728ae106c6297c2b5857d0ae631841ee83e10006004c44f83ef005e00141b18a5f0ae600b2017c00518c203f41ee83e1005e05b40b3877f0efa2b9424a8191174a062c0d4851f08b500ce0028ae501460d8c52f85730c8a3184069875307ba0f8400181250026227c47581ab01fe121a017cae501460474087811500e1009e0488bde80432b9406c80f7013a035c12a803b026e2ba42d082ab018e261a008c0250022091c10b401982de2b9400b8ae300062bbc067889f003200bc0b382bf1a8a34241108c0d016a091c7078ae904c613541b98ef11e0a134c73a8d8500be2cd45308867003a052472f80dd01460d7c033813302da2acc7128099012500665728e0f15d2098c0018aef002e033c6a28d0904422b8c44f837303560afc6c2805f094e23ac5308c0d020600740b280411cbe03740518027079e1ce40554017800a05bc57280171de20d8c24a80d300062ba470780090092135466482631a8a013c2be8f051b0a01440da803306e6015400e85f9166a00dc72f80bf09e2251453d813b0f56016c23980c502c6149200bc36315de036424a800302161e6c2d58043113e12d400b8019065e14ac0a2819b00f10066577856301b2042c3cd80f700fe02d412380d7013a006435a89e514a61b2c03082230786048200cc0bd185d005e0028a5e8007006425a8002800f2b945708393030a090c5e9400382de00145728019190a31340018c6f053e1a7413687e1055e3c140108aed1cbe02e40258ef106e62bbc73a84d31ab6335c1288b9d04e200246a280170dc61a1c5f186cd09e202944a28a7b02761eac02d805702de2b940108aed0032012c7788f05055e000c637829f190a313466b87e10172356c1288b9d0012005c72f8d450dc61b34052894515de134c73a869d04da09c43438be309e20dcc53d813b0f56016c149804301a615f46c28a6d08e6087470680e50066013c28c8d09000e33d40b1816c80af332470684731b0a29b2025c02115da035c0a1804b0f36027408d404b95ca006421886f48043006400180090096001457280d3092a000c00c802d11ce00241b1846318c20f7406e80210f36049412380b500ae01740028ae5092a034c1b1846318c203f40b9805901ea0ed44eb80e90afa171202ec1690afa062a02bc003003200b40b6404b95ca034c24a802d11ce08c430d8027009a0b340af805900420ed40b68625027e1f044f1402d800a2b9424a80d306c6118c32280a304620ca4381854504260b3408e4021800a2b9424a80d306c6118c3228c6107ba03742d5802102d211440cb806f11ce22c2010cae500f5006602b8ae5009600b472f8021035a005400c814311d21e6c0888ae5092a0d7c0618451052e018a02bc02d1cbe0054218816d0652015c574404b800a2b9424a80d3002a006425d802d1cbe050c5b1815f00b20ed402e8c85189a000c637829f0d3a09b45778cd702e233d40c082710d0e037465a83fd1cea1e5c21885571e0a012c074806d02de186c77881830a0e10647128e0f11f2019a036c1df02d900b657280150032155c0a18c85189a000c637829f0d3a09b40168b631a8a356c66b82af0ed62e74138805d008100b657280150032155c0a18c85189a000c637829f0d3a09b401682b911d21e6c0888d450bda356c3b58b9d04e21264020405d95ca000c637829f002a050c5b18d451ab61dac1578d85142500b6572816d04ee3424004802c80af00141a687b514b900b6572800318de32143f08d5b0e9e) (ReplayFast.packedGroup 4 0x240008097000e02b42818274800f00540098ae315de03645708a53000b000400a801315ce053403f81508007000406b801480032bbc00a8ae70032005c009816f09a63bc46c280011cbe000c0028ae119ea21bc06a8ae9004a007c00d85ed03fa2c447078b35016e05540a3400580260064001800f004e361400e80190026000c0078d851a1208842f68b3503fa0dcc78280011cbe3bc40054003803200540b7800915ca000472f8d851de200140088d09044217b40fe8b350d9a022c278800305a205e4574815b000e05bc00a80190022000472f80051b0a342411085ed166a3bc40fe86cd011613c400186d902de006400a8ae50002397c00280111b0a342411085ed166a3bc40fe86cd011613c4001817915d2056c006816902e6255c30f802102de006400a8ae715ca004406c80011cbe00146c28d09044217b459a8ef103fa1b3404584f1000605e4574815b0eae003421884b5030a0b440d380b5013e00a406082e9172d008606d825715ca05e40b4817312ae05b406d861f0076047a003c0070b160c4c1724007800e239a006c00915ca00340ab816c8007005c00a816f00063bc47828373003e2c4420d8155128a29ec09d805b0f55007e0048ae31a120572008c019003e05bc00b8ae7002a00140008e5f1de23c146c280690042)) (q (ReplayFast.packedGroup 2 0x1c3898012800300043704003800e000a005c8f70025000600280010252004a001c00302422b9a004c0d90029001e04e8000800b2b94000801515de036401f814d048e0004572800915d216241ab80050b5a066425a88c309ca13dc2798ad5082100160098ae314a6005457780d9000e001401e400795ca) (ReplayFast.packedGroup 1 0x60004574400395c6001c002800b000600245774005800a02840094007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000010000040040000000000000000a01840000004200000a1010000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000010000040040000000000000000a01840000004200000a1010000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000010000040040000000000000000a01840000004200000a1010000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [16, 24, 29, 31, 53, 58, 86, 91, 92, 101, 103, 170, 182, 204, 230, 235, 250] 0x4000840000010000040040000000000000000a01840000004200000a1010000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 8 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 7) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 7 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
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
