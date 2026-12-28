import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1408d0)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xb613c2684b) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1fa1f43685d) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1822e45b899)) (.fork (leaf 0xde1b435863) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13a25449885) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e86c)) (leaf 0x1822c454891)) (.fork (leaf 0xee17c2b853) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c698cb)) (.fork (leaf 0x15224444885) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21d432855) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x150e9a28c)) (leaf 0x3543a85d0ae1562884502a)) (.fork (leaf 0xe214427849) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1b634c49853)) (.fork (leaf 0x2022043c841) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1c43786b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10f1ed)) (.fork (leaf 0x1422644a819) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x15687c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744888d) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x2023f47687d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 45 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x103103) (leaf 0x145683286)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0xda1342280d) (leaf 0xf3))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1a233464851)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe21b43284d) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x152874)) (leaf 0x16a2cc51893)) (.fork (leaf 0xf61742d853) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fe3846f89f)) (.fork (leaf 0x13623c4688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c23045089d) (leaf 0x128649490)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x15b6af55c)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1a615429813) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ae34c63897)) (.fork (leaf 0x18a29446885) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822fc5c841)) (.fork (leaf 0x1021c437831) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23bc74871)) (.fork (leaf 0x1762744d81b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2b9)) (leaf 0x16e2cc53897)) (.fork (leaf 0x1c61ac33863) (leaf 0x119802))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1622444788d) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1a2334658c5)) (.fork (leaf 0x102a03) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fe3dc778df)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 1 (by decide)),(inc h 42 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(up h 38 [34, 54, 6] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 48 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x13f6774ec)) (leaf 0x1622a452829)) (.fork (leaf 0x19616c2784b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x620a413809) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc3783f) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2744a885) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1706d95b0)) (leaf 0x1101b1)) (.fork (leaf 0xb215424819) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a448889) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19231442845)) (.fork (leaf 0xfe1e43b857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x148860)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x2a03403005109c13024010) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14621441803) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1de1c43784f) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x18c711620)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x10e18d) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16a2a452885) (leaf 0x12fe584ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 40 7 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨(up h 37 [39, 45, 101] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 54 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 62 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14585a)) (leaf 0x1762b45588b)) (.fork (leaf 0xa213c2380f) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e238468851)) (.fork (leaf 0x1021fc3c871) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1b43282d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1548f8)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a23445885) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1021e43b875) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1c62cc528a3) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1626bd296)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xea1742a853) (leaf 0x620b414825))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646a899)) (.fork (leaf 0x14e23c44887) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045c841)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23a468871)) (.fork (leaf 0x1422744d88d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1da344668c5)) (.fork (leaf 0x1fa2043e86d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xb214424845) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2a453827) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x13be70280)) (leaf 0x1622a453829)) (.fork (leaf 0x19616c2684b) (leaf 0x42004))) (.fork (.fork (leaf 0x107127) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1722d454899)) (.fork (leaf 0xde1ac3184b) (leaf 0x11b886))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f86e)) (leaf 0x1e22c454831)) (.fork (leaf 0xf21642b849) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1922a444885) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32462885)) (.fork (leaf 0xea1942a835) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x153ea028e)) (leaf 0x1622b45582d)) (.fork (leaf 0xe214426811) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea354698c5)) (.fork (leaf 0x14622c42883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1de1c437867) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b226444819) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x15787e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x108133) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b446885) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a29451885) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 39 7 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨(up h 37 [38, 45, 101] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(bitC h 18 0 3 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 46 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1448d8)) (leaf 0x3a05c0b015229852088)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234464891)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1da1f43886d) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x153876)) (leaf 0x1722d4598a5)) (.fork (leaf 0xbe16c2981b) (leaf 0x19231444885))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ce32463847)) (.fork (leaf 0x105177) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10f1fb)) (.fork (leaf 0x1c230450891) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15eeb6294)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xba1642a853) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646b899)) (.fork (leaf 0x3105208c11021441004) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045f841)) (.fork (leaf 0x1e220438831) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b474871)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x63e)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xda19431825) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a626c4a893) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1da334658c5)) (.fork (leaf 0x1fa2043e87b) (leaf 0x12681c))) (.fork (.fork (leaf 0x104147) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(finish h)⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x14267d284)) (leaf 0x1622a444829)) (.fork (leaf 0xba14426845) (leaf 0x64048))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e2384688cf)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1b43584d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1aa2d44a885) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x173ee05be)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b216424819) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xf21dc33837) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822844e899) (leaf 0x126e4648a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1576a754c)) (leaf 0x1da2b45288d)) (.fork (leaf 0x107151) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be35c698c7)) (.fork (leaf 0x18a25442883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101bf)) (.fork (leaf 0x10716f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x13a26c4981b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x18ff1862e)) (leaf 0x1722dc53897)) (.fork (leaf 0x10aa13) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea394718c5)) (.fork (leaf 0x11718d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16a2b452885) (leaf 0x130e5a4b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 41 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 38 [40, 34, 46] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 55 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 47 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(bitC h 39 0 3 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x14d69328a)) (leaf 0x1762bc558a3)) (.fork (leaf 0xde13c2380f) (leaf 0x5209404805))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635469853)) (.fork (leaf 0x1021f43c871) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1da1b42682d) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422644b895) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x15587a)) (leaf 0x1722d452895)) (.fork (leaf 0xfa1742a84d) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1d234464849)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x14d86a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c236464859)) (.fork (leaf 0x15222443885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xfa1e43a865) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1822e45b8b5)) (.fork (leaf 0xee19c31847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x19a3144684d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e29c51827) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 44 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x13ae6e280)) (leaf 0x1622a453889)) (.fork (leaf 0xd616c2684b) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1822e45a8a9)) (.fork (leaf 0xda1ac3182b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1111e9)) (.fork (leaf 0x16a25449885) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x1822c454831)) (.fork (leaf 0xae14c23817) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6989b)) (.fork (leaf 0x19226444885) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21d42a835) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1478de)) (leaf 0x1622b45588d)) (.fork (leaf 0xa213424811) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x14621c42883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1161ed)) (.fork (leaf 0x1b22644a819) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x188f0a2ac)) (leaf 0x16a2944a835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a27446885) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x360680c918c31044048)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15229451885) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 39 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 40 [38, 36, 8] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x146685286)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7f07e))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1c234466851)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1c43684d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e2644b887) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x17a6ed2a4)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c4f85f)) (.fork (leaf 0x19623c4688b) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae32463847)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x18220420821) (leaf 0x10d1fb)) (.fork (leaf 0x1c22844e821) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x14a8e4)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1a615c29813) (leaf 0x14226410819))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3105209411821441004) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1822fc58841)) (.fork (leaf 0x1e22043886d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1e23bc58871)) (.fork (leaf 0x17626c4981b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2bd)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1c61ac31823) (leaf 0xb0559232))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c718a7)) (.fork (leaf 0x340580a012223044010) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a23346588d)) (.fork (leaf 0x104a07) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15229c51887) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 42 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1428d4)) (leaf 0x1d22a452829)) (.fork (leaf 0xba1442684b) (leaf 0x43))) (.fork (.fork (leaf 0x1520c414825) (leaf 0x1c2344678cd)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe21b43584d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a25442815) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1736df2a0)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf216424819) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ca33462885)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x156ea6290)) (leaf 0x1622b44682d)) (.fork (leaf 0x104151) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x12a23442883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc458123c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13a26c4988b) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x158900)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x10415f) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x11318d) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2a452825) (leaf 0x1306594b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨(up h 38 [37, 40, 46] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 47 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x14c69128a)) (leaf 0x1762b45582b)) (.fork (leaf 0xde1442780f) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1151d1)) (.fork (leaf 0x1021fc38841) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1b42682d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b47286d)) (.fork (leaf 0x16e25c43817) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x181efc2a8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xba16c2681d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c2364688a1)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1b232462889)) (.fork (leaf 0x1021e43b859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1656c3298)) (leaf 0x1822c4568a9)) (.fork (leaf 0xaa14c22815) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235464899)) (.fork (leaf 0x14e23c43883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1822c450841)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e234458871)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xde19c31847) (leaf 0x11a884))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da3446684d)) (.fork (leaf 0x1fa2043e83d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19214424809) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15229c43827) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 59 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x13e6754e8)) (leaf 0x1622a452889)) (.fork (leaf 0x1961ac2684b) (leaf 0x54028))) (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3783f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf61ac3182b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2644a885) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x16fed829e)) (leaf 0x1e230458831)) (.fork (leaf 0xf21642b819) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19222442809) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa32462885)) (.fork (leaf 0x108175) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17e27c4d88f) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1546a128e)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe214424811) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea35469895)) (.fork (leaf 0x14624c42883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe1c43782f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18bf102ae)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d639c71863)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e3346584b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15a2a452885) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 40 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 37 [38, 53, 101] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 46 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 62 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14968b288)) (leaf 0x1762b4558a3)) (.fork (leaf 0x3303605c0a013425044) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234464851)) (.fork (leaf 0x1021fc3e871) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1da1c43684d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e25c49887) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x17def42a6)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xb614c2581b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x15626c4788b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b2324638c5)) (.fork (leaf 0x108177) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1141fb)) (.fork (leaf 0x1c629c528a3) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14b8e6)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215429815) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c64899)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023045c8b1)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23b468871)) (.fork (leaf 0x11519b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346584d)) (.fork (leaf 0x1fa1f43d875) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x109147) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x143856)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0xba1442680d) (leaf 0x70060))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1e2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11c888))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x115195) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x176ee62a2)) (leaf 0x1762d459893)) (.fork (leaf 0xbe1742d853) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x113189) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21dc2b837) (leaf 0x123816))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x157ea854e)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1a615c2a853) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c69897)) (.fork (leaf 0x14a23444885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1021c43786d) (leaf 0xc6585308))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2b5)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b4b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 47 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(start h 2 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14fe9828c)) (leaf 0x1762ac5182b)) (.fork (leaf 0xa213c26849) (leaf 0x11221404805))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f438841) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d83f)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x13225c4a819) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x184f022aa)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742a81d) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x400708de1b834050060)) (.fork (leaf 0x19a24446885) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x168eca29a)) (leaf 0x1e2304588ad)) (.fork (leaf 0xee1642b853) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x15226444887) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfa1e43a835) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d45a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1722dc5a899)) (.fork (leaf 0xce18c23827) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023fc788c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 45 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13a66d280)) (leaf 0x15229c52829)) (.fork (leaf 0x19613c2684b) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1fa1f43683d) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1722dc54899)) (.fork (leaf 0xf61b435863) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x16a2744a893) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e8ec)) (leaf 0x1e2304588a9)) (.fork (leaf 0xbe15c29817) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15226444885) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21d432835) (leaf 0xced96242))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x14785e)) (leaf 0x1131ab)) (.fork (leaf 0xe214426849) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b2354698c5)) (.fork (leaf 0x12621c42883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfe1c437867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1121ed)) (.fork (leaf 0x1b22644a889) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1887092ac)) (leaf 0x1ea2d452895)) (.fork (leaf 0x10315d) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15a27446885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d6534a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨(up h 37 [38, 39, 101] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 46 0 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x145e84286)) (leaf 0x3a0580a914c29044028)) (.fork (leaf 0x19a1742680d) (leaf 0x7c078))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e2384688cd)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21b43282d) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b47586d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1528f4)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2981b) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x15623c4688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae32463887)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18220420831) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x14a864)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1a616c2b853) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee35c69897)) (.fork (leaf 0x3105209411822042804) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21bc28831) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc68871)) (.fork (leaf 0x1b62744d81b) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x2bb)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1c619c31823) (leaf 0x119882))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a22444788d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1da344668cb)) (.fork (leaf 0x10317b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 42 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 126, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(start h 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x142854)) (leaf 0x15229444829)) (.fork (leaf 0x19616c2580b) (leaf 0x60040))) (.fork (.fork (leaf 0x1520a413809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfa1c43686b) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2744a885) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1508f0)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1922a44c889) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1aa33462885)) (.fork (leaf 0xfe1e43b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1488e0)) (leaf 0x1da2c45688d)) (.fork (leaf 0x102151) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c698c7)) (.fork (leaf 0x12621c41803) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1de1c43782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x158880)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x10f18d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨(up h 37 [45, 5, 101] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 84] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(bitC h 39 0 0 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [67, 73, 1] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1458da)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xbe1442780f) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x1021fc3c841) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xda1942682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1816fb2a8)) (leaf 0x1ea2d459895)) (.fork (leaf 0xfa1742d84d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a23445885) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d2364648c5)) (.fork (leaf 0xf21dc3a859) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14c868)) (leaf 0x1e2304588af)) (.fork (leaf 0xea15429845) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646a859)) (.fork (leaf 0x18e23c44887) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x202304588a1)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1e23a458871)) (.fork (leaf 0x1422744d81d) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1bc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc4b893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3446688d)) (.fork (leaf 0x1fa2043e85d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2a453887) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 59 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x13be704de)) (leaf 0x1d22a453829)) (.fork (leaf 0xd61342580b) (leaf 0x4e01c))) (.fork (.fork (leaf 0x10b127) (leaf 0x1de3446788f)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1822e454899)) (.fork (leaf 0xde1ac3182b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x14f8ee)) (leaf 0x1e230458891)) (.fork (leaf 0xb215c24819) (leaf 0xa213424845))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6989b)) (.fork (leaf 0x15222442809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32462845)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1be2844f88f) (leaf 0x124641274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x153ea053e)) (leaf 0x1da2b45588d)) (.fork (leaf 0x1a21c42884d) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1aa34c62895)) (.fork (leaf 0x11621441803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe1c43784f) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1b22e44c819) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1578fe)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1be1fc2f857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ca38c51863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1f43d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 39 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 37 [38, 53, 5] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(bitC h 18 0 5 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(prev h 46 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x148e8a288)) (leaf 0x1762bc568ab)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234464851)) (.fork (leaf 0x1021fc3e879) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe21b42682d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x16e2644b817) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1538f6)) (leaf 0x1722d459895)) (.fork (leaf 0xf616c2984b) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x116a2b)) (.fork (leaf 0x19623c45883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x19231c43847)) (.fork (leaf 0x106a0b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x110a1f)) (.fork (leaf 0x1c230450821) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14b866)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xea1642a853) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23646b859)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822e4588a1)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc958b240))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4688b1)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xea19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a625449883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12689c))) (.fork (.fork (leaf 0x105147) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x142e7e284)) (leaf 0x1d22c454829)) (.fork (leaf 0xa21342280d) (leaf 0x6604c))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c2344668c9)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x11c808))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x151872)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21e42c819) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1c237c6b85f)) (.fork (leaf 0x110189) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1181c5)) (.fork (leaf 0x1ee1e43b867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844e899) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x157ea8290)) (leaf 0x15a2944682d)) (.fork (leaf 0x10c151) (leaf 0x420740c815))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x12a23444885) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x118a2f)) (.fork (leaf 0x108a0f) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2b3)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1c619c32863) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x11e22c4380f) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1b633c6584b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 41 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [60, 12, 108] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 47 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(bitC h 39 0 5 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(start h 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1468dc)) (leaf 0x1762bc5582b)) (.fork (leaf 0xde17c2780f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1021f43c841) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe1c43786b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644b895) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1558fa)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xba1542681d) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13a24446885) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d236464889)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62ac51883) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x14d8ea)) (leaf 0x1822c456891)) (.fork (leaf 0xbe1642b853) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23644c859)) (.fork (leaf 0x19222443885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfa1e43a855) (leaf 0xccd92242))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xee19c31827) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d42e83d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023fc788e1)) (.fork (leaf 0x16e29c43827) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x13b66f280)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xb61342580b) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45a899)) (.fork (leaf 0xf61bc35863) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a885) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x1e22c454891)) (.fork (leaf 0xee15c29817) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f636c698cb)) (.fork (leaf 0x13222442809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ea1e43a835) (leaf 0x122814))) (.fork (.fork (leaf 0x10ca17) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x15369f28e)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x1a214426849) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235469895)) (.fork (leaf 0x12622c42883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21bc3382f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x14226444819) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x188f0a612)) (leaf 0x1ea2d452835)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x101133) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2344280d) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de544a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 46 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 61 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x144858)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1c43682d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ae2644b887) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x17aeee2a4)) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x15229444885))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13623c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1ce32463887)) (.fork (leaf 0x101177) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10ea1b)) (.fork (leaf 0x1c230450899) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x15e6b5294)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1a616c29813) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3105209411021441004) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822fc50841)) (.fork (leaf 0x1e21c436831) (leaf 0x120810))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x2bf)) (leaf 0x17e2dc53837)) (.fork (leaf 0xea1b432863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a625c4a893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346584d)) (.fork (leaf 0x10a17b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15229c51827) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x141e7c284)) (leaf 0x1d22c454889)) (.fork (leaf 0x9a12c2280d) (leaf 0xc3))) (.fork (.fork (leaf 0x1520a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe21b43582d) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x173ee02a0)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b21e42c849) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1922a444809) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19a31442845)) (.fork (leaf 0xf21dc33857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c23045089f) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1576a7290)) (leaf 0x1da2c45682d)) (.fork (leaf 0x106151) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c69897)) (.fork (leaf 0x18a23442883) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x18ff182b0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x10915f) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da394718a5)) (.fork (leaf 0x11518d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2a452885) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 41 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 38 [37, 34, 6] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 47 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(bitC h 39 0 2 (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 63 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x14ce9228a)) (leaf 0x1d62b45582b)) (.fork (leaf 0xde13c2580f) (leaf 0x3205404805))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f871) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1da1f43682d) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x181efc5f6)) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b234464889)) (.fork (leaf 0x1021e43a859) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c629c51883) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x165ec4298)) (leaf 0x1622b454891)) (.fork (leaf 0xea15429815) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c236464899)) (.fork (leaf 0x18e23c43883) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x20230458841)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xde19c31827) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a62cc4d893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1d43685d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ce2a453827) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 44 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 59 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x13ee764ea)) (leaf 0x1d22c4548a5)) (.fork (leaf 0x1961342580b) (leaf 0x5b036))) (.fork (.fork (leaf 0x1520a413825) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd618c2582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1706d929e)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xf21642a849) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15226448889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca32462885)) (.fork (leaf 0xfe1e43b867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x124e42482)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1546a1540)) (leaf 0x1da2b45582d)) (.fork (leaf 0x1a21c428849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12621441803) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1de1fc3886f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13e2744d893) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x18c7112ae)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce38c51863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 40 6 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨(up h 37 [38, 5, 101] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 46 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 62 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x149e8c288)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xa213c2580f) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1e238468891)) (.fork (leaf 0x1021fc3e841) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1da1c43682d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16e25c49817) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x17e6f52a6)) (leaf 0x1722d459835)) (.fork (leaf 0xf616c2981b) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1962ac4788b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1d2344648c5)) (.fork (leaf 0x10a177) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1161fb)) (.fork (leaf 0x1c62ac528a3) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x161ebc296)) (leaf 0x1822c4578a9)) (.fork (leaf 0xba15429845) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x12e23c44887) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822e450841)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1e23b458871)) (.fork (leaf 0x1422744d895) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xca18c22825) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a626c4b893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19a32c4684d)) (.fork (leaf 0x1fa2043e875) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa212423845) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 39 [40, 37, 7] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1438d6)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0xda17426845) (leaf 0x73))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1a233464891)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1c436865) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13225c49887) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1776e72a2)) (leaf 0x1762d459833)) (.fork (leaf 0xba16c2984b) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6785f)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e32463847)) (.fork (leaf 0x1ee1e43b837) (leaf 0x123896))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c22844e891) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x15aeae55a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1a616c2a853) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18a25444885) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xe21bc36851) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23bc76871)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x2b7)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1c619431823) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1151cb)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1ca2d452885) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 38 [34, 46, 54] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 48 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(start h 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x15069928c)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xe21442784d) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1021e438841) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21bc3582f) (leaf 0xc057923a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1b22844c895) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1857032aa)) (leaf 0x1722d44a835)) (.fork (leaf 0xfa1742681d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x400708de1b836050060)) (.fork (leaf 0x15a2744888d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2023f47a87d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1696cb29a)) (leaf 0x1822c456831)) (.fork (leaf 0xb215c29817) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1151d9)) (.fork (leaf 0x1922a444887) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1ea1f43c875) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d2394648a9)) (.fork (leaf 0x16a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc708c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6611280198032365a112c225045708646c04225844a08ae0db8d70844b0884112c2251ac1005610b80148443085c110c2211a9d085e10b822b836a34ea10bc217045706cc115c21304573494115cd270457346c115cd1d04573434115ccf9045733cc115cc3d19e9005600a822b844208ae112822b803208ae10c822b836e08ae6f3822b81ba08ae6e3822b9bca08ae6e8822b9a9e08ae6b0822b9ae208ae6c0822b9b2e08ae6d8822b9b2208ae6c9822b9b1208ae6bf822b9ade08ae6af822b9a9a08ae6a3877481bb006406ec21701bb06d406ec22101bb089406ec1b701bb086406ec02501bb0374115c21504573654115cd25045736bc115cd3b04573724115cd4f045736ac115cd6104573644115cd711b01006600c822b8432360a00cc019045706dc6b94019844a006600c8d62844b0884112c2251aa50886110822b836a34f2110c2170443088469542178366085e10b8d0e8367341c0d9c1b31a11085610a8db6802b0054115c219045706dc115c01904570894115c1b504570884115cdcb04573734115cdb704570094115cdaf04570374115cd950457360c115cd730457358c115cd53045734f4115cd29042b346c10acc471a3903766db80dd9b0e037662e8d88804b36dc012cd9d004b31846cf4015804a005611280158032005610c8015836e00560da8015842e00566d980159b6a00566ce80159b3e005606e80159a7a00566a980159ac600566b980159b0600566ca80159b2e00566c380159b0200566b880159ac200566a780159a76005600a82159a1e0856692821581fe346a00acd07002b005468440dd8442037610b80dd9a52037669580dd9a3a037668780dd81ba3422012c215004b0864012c1b7004b0064012c225004b06d4012c221004b085c012c213004b3664012cd9b004b361c012cd83004b35cc012cd63004b3544012cd53004b3514012cd3d004b34a4012cd2b004b346c012cd11004b0094115ccf319f108960da8225845634fa0dacd33036b06d469a42158432085610a8d84843335dc10cc0031af108560db8215842a35d20dbcd67036f06dc6b442158032085610a8d64803308c400cc22b0033355400ccd570033351400ccd3f003334cc00cc0191a69085610a82198462356210ac219042b08546a14219844a086610c8d30844b08bc112c2251a3108be11c822f845e341211cd0e7047343946784231842a08c61158d40842b086410ac2151a5d086611282198432345a112c22f044b0894681422fa1ca08be8718cee84570854115c2211a59085610c8215842a345210cc225043308646804225a1c608968708cec84430854110c2171a25085610c8215842a33fa10cd0e10433437c6754217842a085e1098cfc842b437c10ad0dd19d1084e86e8213a1b6339a108d09f0423307c84d400b80163e12101c00b1f0508060058f8083ff002c7bf41fd80163df20fdcf7b001730547bc40098012002e64e800a83c700240f1cc9b0015001e00480079932002a002c005000f325c00341cb800a072e64a8006837f00140dfcc93000d06f600481bd98de002a001c0050007316400340018002000e62a8002837700040ddcc53000506e600081b998a2000a0dbc001036f313c00141b5800206d66248002836700040d9cc43000506c661081b1982e30c20d7cc1f035f305461741ad982e06b66108c2c835730540d5cc1f1855069658a800a83472c240054195960e002a0c9caef00150646573800a831f2b8c005418d95a6002a0c5c00b03172b3c0044189801606265638008830b2a2c0034183950a001a0c0ca83000d05fe540800682fb298c003417b94c2001a0baca5d000d05ce52c800682e3295c003416b94a2001a0afca4d000d0566523800682af29140034151800e05465208004829b001c0a6ca3f000905260038149947a00120a2c007028b28ec0024143800e050e51c8004827b282c00141399412000a09ac863000504ce3de800a824f1ec4005411d8f22000a08ac6f9000d043637b800682171bd400341098dde001a07bc6ed000d03c6375800681df1ba400340e78dce001a071c6e300050386355800281bf1a8400140dd8cde000a06dc50f001103662868008819f142c00440c78a120022062c507001102ee28280088173140400440b789fa002205ac4fb001102ce27c8008816313dc00440af89ea0022056c4f3001102ae2778008815313b400440a789d60022052c4e90011028e273800881430024050c4e50015027e004809f89c6002a04ec009013b1384005409b8012026e26e800a8133002404cc4db0015025e2578004812b12a4002408d89420012044c4870009020e242800480f7120c002407988fa001203bc475000901d6239800480e711c4002407188d60012037c00500df118c003406d800a01b6230800680d70014035c45f000d018621c800080af10d4000405588660002027c42f00010136145800080970a240004049850e0002023c285000101161418000808706dc0044041836a002201fc1b3001100f60d78008807706b400440398356002201bc195000100ce0c68000805b02cc0024029815e0012013c0ab0001008e05480008043029c000401f80f2000200ec0770001006e0398000803301bc000401780da000200ac0470001004e0218000802300fc000400f80720002006c0370001) (ReplayFast.packedGroup 6 0xc1c60744ad928612b660784ad85820c1a255c5bb184512a644984a991320cba121c1cf0485129e43e84a7911a129e0e78274894b016410d44a394de128e53381ac89431e04250ccab0efd02ee13a80bb84fe02ee01f80bb817606ba24fc52b04e9127610d849d83a20f6224cc0cd093302fc0d5418b8f92062e44d88d68313062c0c4c1890933153c24cc483184912466128491971a124649d849197f22fba1fbc3f71831122e31d848b86a60e9a244cb4909132d1c0d844878afa121e2bf88ca860b0c1460744858f4a12163d0835489072d4c241cb570361120619c848186ca0eb223fc41908ff06b423fc7570f0111f6153821c87071f8c1c1447b8d6a11ee35f8c2888ef289c23bca2b0ad511d66098475980e11d643e897888e73074239cab908e73364560447190da11c643d8c2888df3024237c6c508df2624331446d888615aa234c1cd08d111ae150846b8a4e11ae31e856a88d3073c234c1d308d33024233c7111195119620d857288c70714231c1d90835118638884618fa2235222fc35308bf0a8422fc52704e9117624c8c1886070c0c607402f981200be620802f805e302222cc7a10ef5098e60d82639832098e4c58262887710ec8104439887241ba22bc43b2045111e21d9024888b10e4838443ba03a10ee0e5901e887341ac21cc1e320d910de20c8437835a10de44b88d4885f303c217c36d085d0fd61fa9034886b0fd481b443387ea40e2218d0890863153c845442f8b260c0a211c77b08471dfc211c15f084703bc0d6442198261086320842185420eb220fc2a10759107600384f08837150c20dc53b035d106638184198e2e06b2185c30b181d105e61284178c3e105e1f784178a8606ba20acc13082b1e644bc43fd87fa3062209ca1b15710fee1fd8c1888231244208c48b0355103e4a1897e88071e644bc43ff800e0ffe29984f087eb40c41fac00520650fce3d383f3921625e21f7c61f07df031431143ed855a0fb619f82da87d72ce45e243e983a60fa616c88ca87cf2a6c0d643e597da30921f1c89311a50f860458c0887bf224c46943d984360f6610e83d980720f4605881ae879f1b144fe405d80ba0f3e3458c08879b019c10d43c596760f162968c1a877702ec1ddc0cf0ae50e8e2b983a3992215b21cec0e703590e6e607839b91e60e6e476839b912e0e660ba81ac87132a3c0d64385981e0e1644a83858ff223ca16bc0d505af074c16bc2d711950e0e3f781b086e72e2c5f6437186be0dc61be825c86b70a742b5435587520d5664383a6869f19ac60443439456307219aca1b18350c9e02c832781a2047a192c57d064b161c5e64323957630720f0c1e104e90c7613e831b845a0c6e11a81ae8633024c60d43158c4a3092189c62318490c3e3e8830d8e1a232a17ec1f30611068660981a1834225e217bc97918250bce1ff8c1885db304c176c2a707590bae86b90e8800300047fe42e180023fea16ec0011ff10b360008ff681bb037475d42cb81ba3ae2164c0dd1d6d0b1e06e8eb4858b037475942c381ba3ac200ac0151c9103f607e8e34857f03f471942bb81fa38c215bc0fd1c5d0ace07e8e2c845708ac70742b184563832152c22b1c150a8e1158e08852b08ac7034019803237f2149c0191bf508961128dde852308946ee4221844236a2146c2211b4d09061208d8c851709046c54219843235f2144c2191af506de0db8d6c850f06dc6b54217842e3572118c2311a950a161188d48836b06d469c4283836a34da0d9c1b31a1909ce0d98d0a8427084c67d4271842633e2136d0db19c909ae60f85a484cf307c2c54263982a0f42130cc15079d097e55c8c1c84bb25fc6094035806a302212dc593181d09661848c0e84af1f2c4654255944e3072129c7e104a71fac0d842519832094651182519462094660d824b876e0fda124cb8d179109165968245965e09160e68243853209d211cc0ed0473014c09541bb8a8206ee2a481ae80033fcc000c0011fe9037675680dd83763aba00cc2250033378c00cc01901b908961108225844a08e200cc225003300646d84221848208861108d8e844b0884112c2251b2509066c382419b12035638a80d581aa302211ccdad0473370c11ccdc5047300946d34221844208e610c8d7e8443088411cc1b71add088610b82218442357a10bc231042f085c6a642319a8a08c66a380918d8e02460488c08802b03f400ac0151c6d03f671480fd837a38aa00ac01501fb006407ec22501fb389407ece1301fb08f407ec23101fb371c07ecdaf01fb36c407ecd9d01fb364407ec0fd1b0d08c61158231802a08c610b8231844208c60db8231844a08c610c82319c4a08c611e82319c4e08c67078231847608c66fd82319bc208c611882399a9a08e66af8239847209066b782419afe364a11ece15047b384c11ecc651b6d08ee70a823b9c2608ee6f48c6c8473085c11cc221047306dc11cc2190473385411ccde10473378c11ccdd10473370c11ccdad047308c411ccd4d0473357c11ccd6f047335fc11ccd8f047336243b742319ba208c670a82319a8e1dc200ac22b002b0054708422b9c0608ae0dc8e04802b0054115c22504570064115cdff04573804115cde9045708ac118cd91046336c4118c0dd04633784117cdcf045f31a46e840dd81ba371a115cde90457361c115cc5f1b11)) (q (ReplayFast.packedGroup 6 0x158c13541b99406306a0cbc1b9032d187630e8c248c4f189c61246b5938e3062358c00715b919963328c0887530ea460943af875e304a1d6c3ad182516f62de8c228b83170461143a7874e304a1d5c3ab182519b63368c088cd319a460444298852306a23cc1bf08f11abe55c8c1c805700ac60446ad938a3062355c9bf18311aa64de8c188d4f1e843c046a585421a9629182748d473074351c21315711a861a586a183b609d234fcc130d3f1e844be469d93fa306a34dc0d10d37016c08f4699944e2dda34bcaff0d2f2be40d8469581ca1a5607981aa8d2306fc527424b9832092e24a824b8886092e02d824a8b2b308c2cac6330b2b164c2df45638b2a158a347c893095d06ce0d98d208b37166c760468b8b363b0a340c59b1d8919fe78c8f1c8cfb3c6478f46799e323c6a33bcf411e8919d67a08f468ce73d047a145978b2e3d52338c5971ead19be2cb8f528b1b163480b466ba07640f22c5c58b20cd199e83990748b13162483e46638b363b1a330c59b1d91197e78c8f208cb73c6479146599e323c9232bcf411e9119567a08f4a8ca73d047a646518b2e3d62326c5971eb5192e2c690188c93163480d4645a07640fa320d03b208118d62c590688c4b41cc83b46238b1241fa310c59b1d95187e2cb8f5c8aff15fc85f40198032391a2b3c567214d14de29b90ae802b0054730461b90fa186e43f856a8c3307cc111431996620c6230bc5bb0c2f232c30bc719035918560e1861583ae06ba309c0890c2701e409245958b2a308a306c2330c1b020413b460b8122182e049860b8116182e60d860b9812182e4c489fc8c072cbc301cb2b0c070c6413a460180ce180603489bc8bef024c2fbc53504e917d607985f585de17ce09b832e8bd703542f5c7110bd7047c2f3c0591811178e0d485e3983a178e66a85e38946167e60e859f97ee167a2efc7d10bbf1f2c2efcc090bbf022c0f045db8fa230222dfc5bf184517563ef85d58f9206c22e7ca7918390f863ea83e18fa20f861f0845e8b9b032408f45c38b72308a2ddc8d30b7703dc46545b78d1e16de33e8c288b5702442d5c0930ef516a606b81aa8b4f30742d3cabd0b4b1dec2d2c77f0b4b060c20c45a38436168e0eb83d88b430d7c1d6459f951e2af2260cc250b95101e26084078c162fc2200cc250803130427b436f91262352149c3b7183509c63ab82718ebe06b211ec667181108ee1b7823b92aa303a118c5b9184508ae5fb8bc8842b100410ac407184d084e3d082138f4a0e9a0daca25036b288c23540fd979e03f65e280fd971e1812012c0251b7d005600a801981fa00661098019844200661208019843200660db8019842e00661188019836a00660d980199a42006668d80198032085671082159c260856146821582063672109c213042b089410ac019042b388410ac23d1b7d084e00c82139c46084e15882139c42084e11d8df6804b084c012c025042b0a346e04213842a084e0d982139a42084e0da82138462084e10b8213836e084e10c82138482084e0128da2836706cc109c213045709b4115cce304573384115c271045733cc115cc3519e90066115801980320a4e14882939ba20a4e6e782938526167e6f48c688b373af42cdc29f1d7d165e2cb859b9826166e7a8859b86ce3d3a2cbcf510b2f136c7a7458da02616360df90148b17418c2c5c00720c9162683c8589801241ea2bfd0bb0aff131485c4567a142159e5be90a28a6f42a429bd0ab0a6f14dc2b1c4c1184914de29b8c228ac3106c18a455f802e157e0088c2683df07dc0f7c1ef184d15767c3855d93163e222acc0590435155e074855781da309a2aac1e70439154e4788c0e8aa31a24604417b82f606b22a7c8990a9f0b046074537a15214de2ca90aa8a5b0724296c1df083514a686590ce8a17164c2e043dd98460f762cc85bc83d3032c28541e583d207960f28c2683f30f7461341eb83d607e60fc81ae8a230a74288c1cd04f9143e725850f8fe23932286c7ed1851139e273827c8a17019c08f45098cc63022283cc250a0f1304280450587f2141661d82f28a0706d4118450197de309227fc6830cc513f67c384fd932e3e2227ac989181113ce27a84f289f71c8427dc729035909de13b84fb98fa09fa27cc09109f3024c27944f797e2309227acc1b09eb32b450244f39402306a277cbeb1849136e1be84da89db161c276c57d179513ae60e84eb980e13a65138ab8885b306c216c429085b310421644e7987e09e2272c94309cb0ab460744e3981e138e47984e3997223aa233c7d108cd138660e84e1942e137e54e8abc826f04dc26fc13f0355079e0f981e783ce06ba26ec5930b750e061568381858223521bac37507030e0426ecc1309b72514607414b9806052e5968bc4828f051c0a5c14b035505ae60e816b957a05ae0b58ab887ab0f5426dc55b0b19135e0f684d783e2309a26ac93b12f9134e60484d38cda134e654866481830164060c0c10245130626084d39706303a107c20f09e10c26607830985820c22212c4251835134660484d1806213461fe84d18086134605b81ae899b241412b44cb9846132e07984cb81ca132e0d584cb8af6132e24985be88b3024422cc08b08b1131e06084c781a606aa262cb8f098b176c61244c38af616e2213c427183513062cf8c22895f303c257c2c1060f) (ReplayFast.packedGroup 6 0xf5e60483d781220f5e04983d78a120f5e4cb8c1a83f30f5c0fc4389952e0e2237fc1bd09051bee05681ae8df3374437cc1411b9d0e6608483988def079c18146f598121bd611e86f5995a19b2379c04107a119be048866e8ddf0244377c0930ddf022c37746f1839a09d2377c5090ddf262460d46ed839a0b6a375d08b0dd72d3c84446e9853a1ba613e86e98cc2088a373c3bf07ed1b961df841c83df122427741e583ca07be0f781ae8dc70a641d846e18e3e06b233fcfcb0cff274c7e4467d9f5a19f67d4867d8cfa19fa345c623181d19fe7e0867f9f7a19fe7eb867f9fa619fe333867f8cc619fe803867fa00a19fe33f868b8ce21a2e82b84328d03167425544c192861302337c85b04e9198601f8661835e198605885728c47079c111461f8b3a16fa2f2c0670435178624685bc8b4f304c2d3c63d074d168606383d88b2f125c611458988ee159e2278c188ab7306c2adca250d3914de1dd85378a2e09f2151cf8d1f3d07ee0fd8fa4852b3e347d241ff852a07fa10bc2a3042d140e14a821689b33bac311428b9dd60a2a141c2831da509ce1398ed288b739a474142b39c7e3942120ce3f1cad088611082408433086412041fd8b2e07ee0fd81fd83fa0a8e15982a38b120a8e2b382a38ab60a0e14182a38a6e0a8e28182a38546136215bc16b0b4d0a8e22d82a3856e088611082a2836f168460941b3836606da146c1b3051900960d980248b3706cc3374597836619820fdc1b303f507f60d981fc856706cc15945898366187a2b3c1b30b35156e0d98596850706cc141453783661622281c1b30acd13660d9853688b706cc28142b783660ada151c1b3054508860d9822087a72aac51a4387870e116a07dc4d901f508262ad8208844b17941e942078bc2081a012c025044919be0128dd8851b0a3433741b7836e3752337c1b71bb508860db82208aff15fc8624211a11e084221cd08f0cdd10ce21c908687eb10cc1fa467f88664132000cfdd000119ae7ee866a8cfb3f6c33546799f623f1232fcfb11f8d002e0058f968c97197c7cb42c98c960b2232ac64b0ca9192632486548cef3b8c77d44579dc63bf206ece9301b9005600a8e7a8563005473c429185220ac2112c22508ad06de0db8dba8ceb4324867426d99e609b221dccf3087519ce67a843a886b10d484243f587ea413a338c3f520910b2e1659046836f06dc6d14025836e00922bfd0b50afd084684c82108cdf425c1084439a0b610e2219d00b086500067f880008cd73fbc00042e19fda0b82333cfeb05c10b767f482dc8cc73f9c16e42cd9fc60b32330c6611f4107ee0fd8f8e8cc307ec7c5400b9eee002a32fcf750015080e7b982028cb73dc410142019ede080232ccf6d040107fe7b581fe8caf3da40ff41fd8cae07f210bcf6503f907ee10b81fa8caf085c7b342c99e7e0b2232acf3d05910b1e79d82c68ca73ce416342c59e6e0b12328cf3505890b0e79982c28c9b3cc416142b38c9a0aca14acf2d0565085e10b82948c9b085c797464b9e2e1962324cf150cb11916789865a8c833c4432d46359e1e197a312cf0d0cbd188e785867c8c433c2433e461f8c3e19fa145cf050cfd085e10b828a8c3f3c1c10bc2171dd1166e7768217842e3b422cbc2171da9037675580dc85133a9c144458d9d4a0a22143cea3050d162e7508286850b3a7414242838b160a0a139ce990505085e10b82728b173a6c10bc2171d0116267428217842e399a2b3ce6b042f085c72745379ca6085e10b8e3c8a07085c72042bf9c3e0afa15dce1d05750ade28182b68483386415b4217842e0902281c2171c350ac66fc82b088af37dc15842a59bea0a92223cdf305490a8e22382a2843337bc1514217842e0862223cdf1042f085c6e94221842e375a012c22100490a361468024842f36e410bc2171b4106ce0d9850285d7434c1754445a1aa0baa136cce104d910ee671826c842314dc108c2110acd10e621c8622886b10d42c444398872189221ac4350ccd10e621d8444886b10d421c443ba0c218d221ad05f0b1510ce219864087eb0fd432242cb859619aa219c44708650fd621d843485970b2c1fa4447888e40ba21dc43b20590b2e165902a888f165c223443b8b1a115a165c2cb0875165e80886488b1b403c32542cba01a16320fdcf6303f50b26329861e858f195432642c58cae1942161c6750ce10ace33b8596852b19bc14acf2b0ce50a2e781867881bb0374310428985961982143c2c90cc50a16163868085070b1434542738b3609ce74b82c28483385c15942199bda0a520dbc1b70481085e10b828a836f06dc10c421784e60a220dbc217036d09ce14382739ab609ce14282739a3e0a0a136c27304db09b467b46df8b9e30622fac2e30be9129647d84a48843301421045a1866e16821f0c7cb07c117ae38485ea8c072cb4301420f800e083a36ec4d5182512b626d84ac8917122c60944818902304a278c00709e10fce1f98c1284a3289c12845b98b72308a203cb8f080d00be017803487df0fbc61244b1800a12c205ec00301791b6e4be8c128db3260460946d792f6304a215c42b18350fe61fc8c188dab16e461146d397d23092018c03118111b464768c0e8d9f23ac60746cd91ea303a363c8f3181d1b064778c0e8d7f2b0460e46bd957a307235ccac318391ade55f8c1c84d7))) (q (q (ReplayFast.packedGroup 6 0x2265c58089981e02262708089954202262f180898112075620c81d5912e2332044cc0901130164044cb390113306c044c77d01131e3c044c1d50113048c044c02f0113094c044c2270113004c044c0890413010c104444f9826113e3db844f9846113e227875b8eb61d960d487658f721d9660e876588f61d9614c8765878a1d9631f876588ee1d963b287b18f621fee35187fb82d61fee0c187fb83a61fee24d87fb89461fee20c87fb8daa1fee08687fb96fa23323dccc130f731d6c3dcc44f0f731edc3dccc230f73107c3dcc1cd0f7306a43dcc3930f6330743d8c47b0f630a643d8c3c50f6311dc3d8c2750f631a8c3d8c0910fd91d6e3d68c228a73074c29cc7b908d1113e3db844f9846113e60c844f8ff6113e227841e83f307e41fd444f9826113e0d4844f892a113e033844f8532113e1c9844f8ffe113e2278539843a14e610d8539838214e60e7853983a214e660485398e2214e63bd8539812214e63628539983614e629c875b84f21d6e11a875b89561d6e05a81ae889f304c227c393089f06a4227c495089f0a64227c44f0eb71d6c3d8c1cf0f6330243d8c7b110032df436a47ff98261ffe0d487ff85321ffe0e687ff879a1ffe3ad844e8ff71eb461147f98c6630923fbcbc90fef2f143fbcb7b0fef2de43fbc35f0fef0bcc3fbcc0f0fef0e0c3fbc8fb0fef1fcc3fbcc2506c91fce0c087f397aa1fce5ed839a8fcb08b43f2c1c704fd11ee60e847b8d7a11ee66a86b684a72ccc129cb2104a7094c23dc47b0fcb1f943f9c7f30edd1fd61af8c0e81df1dec077c0ef0efd1fc636187f189421fc63bd87f183061c023f6c77b0fdb1dfc3f6c0ef0fdb060c25147b188ce1ec61af87b08fd71c042d547e7811e1a823f0c6c30fc31c443bd47d58ad61f562b687d58a461f5628b86fa8e87163c255441f9826107e31f841e889f304c227c63f089f0a84227c3ad089f113c3a1c7e71849113e150844f8c7e113e3f4844f9836113e0d4844f878a113e2b5844f889e1d0e0b58743892a1d0e2cf87438faa1d0e60487438e861f8615b87e188321f862e187e181221f865be87e183c21f861af87e18f62232a3a1c2a10e8706a43a1c63f0fc10af615e87428fd3110c3f4c52b0ad51f9e24a87e7878a1f9e2b987e78c2212aa3f0c3c50fc315ac3f0c44f0fc3110c3f0c2b70fc3306c3f0c0910fc31b143f0c6a118111f5636287d48fb710e43ebd08b0faf1bfc84447d58e021dea37fc6ff03751f3e11a83308f9b3e743e6cc8d1f351cf67c3873d87963e2202ec05d0e7b1a2439ec73d023d1f1e3e188d48f8b16642de47619ba21d863b08dce81eb367407ac0f51b3d193e7e5864f991e3f2221dc3890d7902161198085810a09e2136c43b04db193c13647c198261f0614c87c18c7e0e9a364cc1b0d931b2434e47bf8d3a30723decf870f7b26447c445ad95f616b64c786b081073064041c06701070484041c08307f70fe41fdcc8b07f508261358209840a082610485ac8f6b14f43da47bb983a1eee1c487bb89461ae23cec0670f391ee666488cc832313bc0c8c19107c91ede60987b7833e1ede3d68c228f6b04dc0c347b38b3a0c1a1edcf9d07b70f6c7cd47b191f6303a3d7c64318511eb660987ad8c7e1eb615083a68f5731a40c347a9826e0caa3cfc6890f3f01743cfcc190f3b125408f453d896a14f625d81aa85e72e243aa40658fa601963e181b080a7019402940619832018622080618ae2018629e806180c20bce05582f28f2f02443bd440d9f9610362068fc88f23188432647638ec61e423cacb8d17951a7660d869d94361a723c9c7d918111e460a387918eb21e460e581ac8f1f07542ac478d931a1a423c5c0670f17104408f478982160e223c1d0430f072a8c822477d81aa1df6068877d8ef61dde3618c088eeb0e241f24773828e0cba3b8cc130ee30ebc3b8cc7f07551dbe590876f966606c211dc23b18491d9e3fe8766866b0cd4305476d8bca3062204cfcb081310247e4476b93221aa2380c7010ed71c4c0d6476998361da610a8769809e1da664584268733060c1cc47678ff206c234ec9890d391d9625087658efe1d9660487658122090a027cc1b009f10a4027c425009f0ecc10a401d884e0076212801d803a013e0278c268ebb2e345e5421581da08560748215842a1a523adcb2b0eb72cbc3adcc1b0eb709d43adc08f0eb716ac3abc71118111d5661283648bb702442edc6c50bb7127c60d4545819215162ed88ca8a7b151429ec53d035d1d4e0928753988a04a23a8c10d0f011d3e138874f835a1d3e156874f8eb20cba3a3c7630e8f1d640d6405380a6309a15ac2b50e8708b419847418a56306a39fcf870e7f0ee47c442379cfe08de11b8e7c81ef225407bc7c311a5039e07b80e68e7b0344604450d8fd21432073c0e70aa51cee1be83088e73139439cc37d04b11cde0e8873783ce0872282c50518311cd622185708e673074399c3890d6d1cc6383877a8e5b3074396c3890d6d1cae257872b895a1cae1ba8c248e5302b4394c4070e531bfc0d7472598321c9622183f68aab30e42aac1d90aa900a60148725811206aa391c3a105ed1c7e68d871f80d2347238ececd0e3b153c767471ba1161c6e0dd908883eb39340fac1f51c951c360e6870d83a61c360e7870d91961c363868c088e2b08b438ac2bd0665) (ReplayFast.packedGroup 6 0x2f1240dca27183914962928c1a902f24d440bc93b102f303c40bc59318492056290856a902715b4409c56b1027148420d471f811e302233ec3c50ad516be01f83d08b1305fc35c456186ea15861b686da857f289c60e41fd8b1207f62d7867c81bb158406ec71f03f9005600a80dc83671c7c0d9428d8e3e0a32120c5610481088638f8220804b009415f459b8e3e166a0fdc56103f71c7c0fd43f58b5e0fd2159c561056510ce2c48432886b162421a46718b5e19c2165c5af0595085e38f82178ac2085a141c71f05071584141480f8ac2390a406c5611c89006600c8e5e90170e0c405c35f181d1a36344868d8d1a086a24bc4970dbd104e2098c1c900f2cb4403cb2f04e9161e2c38c22900b016410d480380b2086a1b8c37506e330941b8c94306e3303c1b846fb818a1bea400cc0f10031664400c0b104b11ffe60987ff920a1b723fdca1d0ff728842b547f7983a1fde50d86be8f7f017c10d47bd811e090a01bc03700a51dae60c876b8d121daa1e8c0cf07a11ee63968c248f6f1f2c0f0475b81221d6e36582748e7f1c04604472f8d9230220dcc5430ae505fe0bf81b88d470704351c1d1035d193e4c28690856300ec0d74291972a2f22117c781045f0e6435b40158032005615880159cca005600a822f9c9608be63a8e4c804b1c7c012c025045f37a4117c22f0521184e7ef86138c9e3f822d7d0270b5f16bc309cc190c27165c81445afa04e16be2e790288b13420c2c4c3c52101006600c85619c7215860e98e3a802b397400a42918b360a42297c73f0a5f1ef460c449b892a12aa00ec0ed003b03a400ec695003b01d400e40478542011a1e0cf8707830f047c4436b892a1b52135c561184903e660d80f9835603e629e80f9880a10a2078c66901e303c42844047808e03e61a687b0808f09ac023c0f9008f011c1b5c34d06d72cf41b5cb3906d7306c1b5c36b09370e9c211cc1d08471e9c1b4436b983a0dae53b836b88da3062135c0f904d70d34135c26b0761003e0078c2684d714bc135c0f904d7011c135c34d04d73074135c26b06d730941b5cc2306d71eb41b5c7a706d70da41b5ca7b06d715cc1b5c611095509ae07c826b808e09ae1a6826b984609ae3d6826b8a5e09ae60e826b8f4e09ae1b4826b8a5e09ae135836b86be0dae607836b983a0dae3d3836b84760dae53d836b94e20dae2b5836b89560dae2c4836b8ac60dae35e836b8b3e0dae1c4836b89f60dae44b855286d30bcc2b5431194f61b52135c34d04d7242c135c90104d7303c135c1cd04d70da4135c36b04d709d4135c22304d715ac135c57304d7021c135c08104d707c43ad40f98c7e308a023c0cb008f0d34023cc23008f18fc023c3b1008f011c07ccb2d01f32cf407ccb3901f3306c07cc56b01f315cc07cc44b01f30c4407cc42301f313b407cc0f904d71844135c4ab04d7126c35140f9983a03e61d880f9984a03e65c580f986c603e607c86a281f7308c07dc61301f7123425540f9981e03e661180f98f3a03e660c80f9893603e625180f9824a03e608f80f9895603e600180f98e5e03e602880f98c2603e605680f984d603e607c80fb81f616ba211cc1d0847108c109431187620d7a023c34d008f308c023c63f008f0ec4023c0cb008f0734023c603008f14bc023c511008f09d4023c3bb008f15ac023c573008f021c023c081008f015c023c04706230d8c188c3110f6f309c3dbc2db0f6f01443dbc5830f6f079411347b1839a180a3b2c7670d8d1d6e02b8c268847308c211c5c30847108c2b546cf8c2a178e0568258897b000c25eca8f094508ee1ba823a88fb12dc23ec4bd0d29108e24d82f286cf166412c42f3983a0bce2c486ae8113304c044c2990111082624a823081131edc044c20901130224179cc1305e7308c179cbc505e72f24179cb7d05e72dec179cb7905e7178c179c1a905e71f84179cc0905e70164179c75b05e711ec179c47d05e70604179c41905e706b4179c78105e70424179c10d05e7304c179c63f05e70bb4179c5c105e70d7c179c2f306cf0d9c211c7f70847158c211cc0f0847108c367475b98321d6e24a875b8c7e1b522f1cc130bc718fc1d3447d88f611f660e847d982611f654b847d984a11f6319847d86ca0bb2211c76708f9082604482098f6e082660982099846082614c82098f5a08262f18209983208261048423984a108e31984808413304c104cc1d04132f24104c1a9041311ec104c18104132f14104c29904132a5c104c42304130244104c2090eb709fc3adc2350eb708b43adcc130eb71a943adc75b035d082660982098352082660e820988f608265e28209979208260c08209952e082621182098122082614c8209838208260e7820983a20826604820984121d962278765835e1d6e609875b978a1d6e5be875b8c7e1d6e20f875b8daa1d6e2e0875b8fee1d6e08b875b816a08722f1cbc50bc72df42f1c4950bc718fc118444f8a3a094e11a82788413306c104c6c50f7d02263db80899826022661180898532022622780898f82022659c8089965a022631f8089967a02260d48089983602261d68089983a02262368089983202262b9808988f6022623b8089809a0226357808982d6022624d80898fda02263f880898daa0226255808990b202265be80898c2202260568089979602261af8089984a)) (q (ReplayFast.packedGroup 6 0xcde60c8337889620ea184cb7d0b810aee6e882bb9b9e051a107c1af041f163c2e041bda0aa06f621a908c80ff0aec407402f833e00be0d4877e80232cb4008cb3900232cf4008c1d50023308c008c011005f23ec017cc0f005f25c4017c63f005f306c017c07f005f12ac017c5c1005f3074017cbf7005f3094017c36d005f0a84017c56b005f15cc017c827005f0ea4017c43f005f1124017c54d005f1e94017c19b005f0414017c10f005f045c017c7e1005f10bc017c307005f0104017c02f083501fe607807f8b2601fe612807f97ee3072017c0a9005f029c017c02f00ff157c0154011965a004659c80119642004659e801183aa00465de80119846004631f801198360046008807f80fe06f63e581bd91a606f660e81bd980a06f65fb81bd984a06f615381bd88da06f660c81bd8d2e06f607b81bd981e06f62c981bd86da06f625581bd895e06f608283a880ff01fc0decc25037b2fdc60e407f984601fe008807f965a01fe59c807f964201fe59e807f83aa01fe31f807f80fe06f618481bd8b0606f620d81bd837a083e34b820e8613308c184cb2d061318fc184cb3d06131704184c07f06131844184c43318390bb66028c1c841f306c107c63f041f3064107c2a108d901fe2b982a6802f0c24469401183aa004660e8011965a00465fb8011984a004661180118c7e004660280119672004659e8011977a004660d801180fe00461538011905e00460dc801188da00462b98011887e004622580118892004629d80118022005e30a8017802e083e20d820f837a083e3b7820f841e0bb61a587c0841f3064107c2a7041f1e94107c19f041f0bb4107c6ab041f1afc107c3c9041f2684107c7f1041f083c19bcc09066f016411342ed8c7e0bb641c82ed8c220bb6176833687931aa41e4c76b078f0f2c60440178c7e005e2c180178daa005e20e8017892e005e1e486a880231534008c53b00230a9c008c2570023200c008c0d500231e94008c19b0023067c008c7e100233024008c0590023118c008c02f0023089c008c0430023004400bc1af002f309c00bc3c7002f005c015407f983a01fe5fb807f984a01fe602807f965a01fe59c807f967a01fe0ea807f977a01fe611807f8c7e01fe60d807f80d201fe153807f905e01fe0dc807f88da01fe2b9807f887e01fe224807f983201fe29d807f8a9a01fe344807f981201fe367807f88c601fe017807f844e01fe021807f802201fe0d7807f878e01fe015807f80fe20f6401883d8336309a219c34b08410fd680383f587ea10ce338843290070a84401c3a906c91b3e06a86cf81a2095a107cc09041f118c107c059041f0344107c02f041f010c107c41b041f160c10745a388da306223fc70b0359075659681d5967a07560ea847f905e308a1e8c1c307a3075c1e8c0cf07a30f4436742af981e0abe29d82af88360abe0f382af855e09620eac1d508ff18fc61141d588fe075660781d5965a075660e81d5854e075659e81d58ae607560ea85a3977a168e5fb85a3984a168e2d188038e7a200e604880388c6200e02c821a8e7b1f6439ec7110e7b200c39eccc9119514be39e852f8a5e30222d1cb2d0b4730742d1c1d50b472fdc2d1cc250b472cf42d1cc050b470a9c2d1c5730b4720f42d1cc230b4718442d1c4ab0b4714ec2d1c5a3107f045c41fc34b0f8120f61a582ec8867415c21948378f420ea2419c21b106702a41ec47dd9c9a1f763b38e4a8eeb30943bacb8d0ee917363ee85cd8fb217362f3821a890b01642e641d583aa12161538485983a12122acc4630ab1200e3ec88038e2223320eacb3d03ab2cb40eac2a703ab15cc0eacb3903ab306c0eac44303ab30640eac44b03ab1abc0eac47b03ab05ac0eac5cf03ab20e40eac6d503ab2df40eac1d510073094401c611100720cc401c7f110073024401c463100520ce1538833833e20ce1d8833a83ab2ce40eacc1b03ab110c0eacc1903ab30740eac44b03ab1abc0eaca6f03ab05ac0eac47b03ab11fc0eacc0f03ab0a9c0eac59f03ab0e240eac1d51067067c419c04710671064419c89710672334419c7dd10671f64419c805181107563f681d58fe2075642c81d5981207563c781d488ff2cb423fcb3908ff306c23fcc1d08ff110c23fcc1908ff112c23fc2a708ff2cf423fcc2308ff18fc23fc57308ff20cc23fc83708ff20ec23fcc2508ff20f423fc6af08ff11ec23fc16b08ff167c23fca6f08ff20e423fc7f108ff128c23fcc0908ff200c23fc05908ff155423fc21d08ff0eec23fc0c508ff11fc41fc419107f0bc441fc2e5107f0ca441fc7590f0120f6153883d984620f631f883d983a121241dcc1d1077164c41dc36d107720e441dc6af107720c441dc7a5075120e62e784aa906f2cb441bcc1d106f20cc41bcb3d106f0a9c41bcc23106f18fc41bc573106f301441bcbf7106f309441bc36d106f0ea441bc7a5106f1f8441bcc09106f118c41bc059043520d619d88249067308c419c35f10670a9c419c63f1067067c419c3b1067520c660e88318f421aba417c2a7105f18fc2b5452594361492416cbf7184910c68498431886210e2358caff0d632de4358482b981e20ae44986cc904f0eb4413cc6b075120961af83b09047022c411cc0910471f44377482187061b3240fc8c3103f1edc40fc3c5178920762c3881d8afa) (ReplayFast.packedGroup 6 0x23b65ff8c2491d723e41f14029823e00a6014812091d3308c474c4950955239e0ea8bc491cb15f461148e394461aba470cc1311c30a842d348df981e237e1af83ae91bb024446ec6cb08bd18a66128629814218a62e3826a812b1104613407b8e0a235a016c331005b0cbc016c5af005b18a4016c095005b01ec01645258a4a11da391c1a90e470a7c39148db913a235a46cc98311b31b6c46cc29f0761233e0a7832a86fb0a742f240378ea600de01b811e86eb0df41bac375119f303c467c9551849231e02f821a8723016408f41a1833e06821b8c39106e30a7c1b8c37104b9231638888c580b23022461c1a911870e5436d475781221d5e0498757811e1d5e3ab84108bc716bc2f1470781221c1e04987078e0e1dea387cc051791157e387864e8a97152c2af4129843e04a617181288acf01642b3c0670acd1cbe365877a8acf1cbc60c43438686159a45bc093093d22c63cc8982915f019c09148ad94f63072409c813115b106c456cc910ae522ae150849e91532df446548a7854e086a452cc1d114b3004274466582161992274c4e91839161e14f821a82ef02440bb439f983a0e7e357839f8a4a0da2088c39f022321c4088c8c90223231c088c8c10223161c088cb7b02230734088c111067d228e60282f682230444451cc1d11473014363489f811e306a088c8a302233064088c89f0223173c088c2230223086c088c05902232144088c111114b134c452cc1b114b3074452c2db114b3014452c041114b1e1c452c6af114b13ac452c10b114b0d0c452c72d114b3094452c6311025228e033821a913f086c44fc059113f176c60447658ac61d9640b87658b261d9611187658eca303a1cfc587073f0e7c36a4891853e224614c82f682ef05dc3bd4777863609fa1cfc587073f23041cfc8c9073f21c41cfcc1d073f22441cfc39f0eef228c3bbc63f0eef18c43bbc2f70eef1b6c3bbcc250eef1b743bbc9430eef13943bbc88f0eef303c3bbc37d0eef227c3bbc777114b076c452c615114b3024452c6c3114b1e1c452c14101b30ccc06cc0d9065d1dde3bb82da913f1f8444fc87918110e7e451839f85a60e7e1cf889f85ee227e14f889f8436227e1a0889f8fc2227e02c8c08912321c4448c8c91123224444fc89f067d228e5ff88a38c62309244fc5ab10fd224660d88919122227e3188c2491233074448cbff11230734448c87111232324448c8c711232304448c6c71123214410d40978662025e04b8332911f250c447cc0f111f308c447c5990b7922361ee81ae911302d411148879f6a221e3e68fb2910b13145e4488197162f2243fc29d10ff073424f487b816a02ea438c87110f721ec43fc34b182521ee60e87a090e321c443dc1a910f721ec43fcc1310ff0a841d3487b983a1e8243cc29f10f321d43c7487190e23072343c687043521c6611887190e21e8243bc31b066121c631f8c1289eb019c27ac4f5183121be14f886f8eb621be362886d83b6302227ac06909eb016427ac4f50a11180602c860189ea1802435c76310d70d7c199480d8a6a306a00cc0191ced1e8e00c8e74804b009440642c185821e8e15688cc83531e8c0d4c1a918250cde38b83368a73073429c473992861ce2394c0c50e51214602c88508c87190c61246478196191a3a1c6310e850176349805c8efb032c3be479f8d061e7a104c20918450f5e04583d68bb71b0c2ed473b91be1cea358c7d30d6119be0e9866e90d3153c19848679812219e362850890cb18fc219486396562f12430c2fb0b7921264248861983a21863d0886198260ce242dca1b0f75216610e885985f612aa151cfb905473eec151c2a31f692146034885180ce21462378c18909f16f4427c2fb043921362c985be90972cac425cbf5179116fe5be85be8c870dec321468998121a2638886898d1211ba424cc1b1093073c424cc091093210c1a24847908e304a358cb310d63261c35843e795260f9a423c883108b241417b48438e222106362877a907f073c604455d8a5e15762ae8c1a907b1e6441ec7090ef520ee3d086ae904f07341e6477781a21dde3bb880f81aa203e06584108f8319f43e040a38176028e05182749007289c401cc4b1007180c305461b820e0c12155c56b0557186c15547f196fa1fc62f687f1898a2f32155c2ab18251f062b587c196fa1f062fc8bc48f4b304c3d2c7a70f27304c3c9c9350db51dbe2628bca86273094189c37506251dae609876b92021dae4a186da8def0fac60d46cf811e09ea363c29f0d8f0a9c17b461d984a1876189861d993e1872354c6a90ad50e7637b8c0e82fb05f41cec39d0d991aa664f85708c8f0354323c0c90c8f1e4c46546438b260c52151cfb305471f34151455f8a9a309a24dcb391791125e170849787ea125e80282dd8cc60b7616e84978c263f3a238cc7910bd118e32384638c8611c2186c7d90619112e611844b892e1b5221ac52b06b50f3e60d83cf93120f3a016c02d0355063e24d8c22831b063c0c6c18d036110ce6118433892a170a0bec6c702fb05f4366442f94de10be0ab842f983210be23483cc88231e843bd43c98d2a0f262088120875301a409040798daa01e603c85c0866f307419bc703066f1e843964011965a0046008833796720cde59e8337984a0cde607833798360cde15083378c7e0cde23683378ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x23e436d49d793a2275e0cf89d7935a275e31889d7984a275e0d489d793ae277e0ac89df93be27624ebc9d713bf1c144efcc0913bf01644efc1cf0435275e4e889d7833e275e4d689d793ae277e38c89df9812277e02c89df839e086a4ebc1a913af18c44ebc72d18490c16181830599060c12185c21d0617040c185484f984a213e384884f833e213e4d6884f9826213e0d4884f81aa213e5be884f917a213e36d884f9286213e607884f93ae213e60c884f80ce213e24a884f909e22ba4ebc70913af067c4ebcc1313af30944ebc94313af303c4ebc15f13af2df44ebc1a913af03544ebc9d713bf11744efc5bd13bf27644efc70513bf30244eec05913bb26144edc2fb0245276660e89d9871211ea4ebc1a913af30944ebc15f13af275c4eccc0913b31c1439649d780b2275e0e7821a93ab000c39645e18b3a17820f8c05103e307c410e49d38ef2272a4e8c9d113a726b44e9c63f1845274661189d193a2274e22e85ea93a318c44e8cc2513a318fc4e8cc13066d100620085bc939f2ce438749cd984a273627789cd8da627365c589cd970206b20b9c98902e716240b9c6ad02e705cc0d644c39846130e4e084c3898604da4e5c70313971c5c4e4c38908f5271e27289c78a9e234a4e2c051138b048c4e2c0130439270e60c89c3937e270e03389c3876a0f624e0c48d1383124c09b49bf983226fe0338724937b15cc4dec3c511e126e64d581ac935b304c4d6cc0518391a5e10c89ac8c53026c31443c18d2e0f024dbc1e5044520a64148502936b09cc14549b183ce087a4d7c51308c926b628189ad856620a6414828a8ec31d840d9448f84320aca23cc48f08f126ae5c58bca80e31704038c071095526a660989a98f4e26a65ff876a88eb11d460949a79826269e603884688eb1e9c23a48a39146304a4d2c51d134b14cc31149a394ee3062015c0a700551dd6612877597ee1dd2456c8ad0955268605a85c0933f0a7c17b499d8392267611682768fef30743fbca770fed125e14a84979f7e125e15184979fb2125e00084968db3334436c455586360a02020c03f0083010419845298aaa188a0c9c5530327064c4154431886214a232cc65912d525fe53b897f94362b12451c7a7114525f6611897d8b260c2232bc6590caf3bbc32bc96b0caf188432bcfad0caf193432bc65f0caf195c4bf4285850a25f24cdcbf913372e345e549998b2612aa4cbc26b132f163c0d749938cae25ea4c8cc890c4d262e18d8868930f0c6c4c3c981130f072413b49858446261661c821c93030c6c4c0c1af1303145c13c497f92f607f249fc2c3127f0a2c49fc2371053116c1394733854219f20bec38302f91c7604582748cef308c33bc63f182513f660e84fd971613f627e873287830e0c41442a387820a8a03fc93f00fd037638e80dd927e03761e080dc844324fc1104219927e0862005c3c1001507ee38e81fb927e07ea14ac3c10529085e38e8217927e085a325c3c10c950a0e49f82838e3a0a0a139c71d04e5005600a86778e3a19da22bc71d08af005422b497d8e3a3b5a4bdc3c11f2124be4979002803300647474025804a396a4bcc0191d2125d638e8eda92e71c7476f496b87823e4a4b2c3c11f29256e497900492b324bc8034957804a39624aacb7d12ab15f446949479f7a251e7d189479fb2251a4a9c1c512a707640d743df96fa0f7e2be83de877f15e41dfc3bf12a714c44a9c1df083925460e7821a8cc71af4331c16b0cc706040d645a996561c3a21dca7b04610fd61fa8c1c807700ec21dc03d06610fd65fd843a8187030c2d441fd925e07f67d681fd9f5207f67e181fd9fae07f633381fd800207f61fa81fd83fa198e8028663910e198a4a7c1cd06392536153894d8c7e15ca1e9c3d31689252e60e894ba0a2252e3c18496928f3ee424b49458c62204a24bc92f092d250604982788f470d5c3d1c1cd116d15763d0855d980e260a24bcfd5092d14be596852f98022f22287c1b305750fee1fd8c18802b006400ac2370029006601280198032143e72c850f8a1e14be60781f48a1f0094287c0190a1f3964287c7a30a1f143c73243c18aba0f0660c83c18a5e0f061e08c1a802b3a3c00a44d589aa304a367c1d30d9f1b3c4a0c08f128331dc0f04025804a24fe70a893f8352384a1efc7cb07bd13f653481ac878313f41e0c3c1181104b609681aa927b0d0c35748ab811e22aa49cc709119510c6218857e926f2e4c5e4468998121a263e886888f9b410c3e6c3e7208919c611b8e8685973eb4165cfc105973f0c165cfb305971f347d341bd8ce206f616581bda0ae06f2499cc1d126729dc209475597161d523efc5330635147e5bc851f8fbe16b21e3c991078d144e289851f8a3e06ba498c0a11263026c498c675126315fc498c71b087124be800892f86863ffa496c3a7125b0ec4496c875125b08ec4c1492b8ac612aa494c7e11811249650d8c18924719f45e2491b96fa246e2be8bc492330d0c41749179106245e47f8982921b0d0c486c2a1121b14ac2b5490b8d8a2032481c5630b8123de60788f78d2a0e720d1cbc50347068c5e548db8fa2236e38288da91eb15e420e46639f46198e33188f59f7e3f4a479c29d11e714ec2b9423f8ae608fe2b5823f80ae08fe056823f984e08fe11f81ae88bb173c22e48f1980a2f12477c87d1305) (ReplayFast.packedGroup 6 0x10c4612490d96da24323c6ca2712191c6e38d878d835e1e363c6843892f3071c4bcc1dd037525d63d086d68caf3bcc32bce870caf194c32bc6250caf0a1432bc65b0caf194432b4973833e0ec205cc0b907b1105e61284178836105e4c8841692d70e8c4b5cc1912d712544b5c46d12d714544e1496596fa25962c18965883626f21f9c3f318250ac62ce82b18b320ac609b82b181b20ac6158833287e721d41f94959882630624abc3ff12af0f0c0d546df86861aba2cbc5970dbd23661b283b0837706ec46cc41b13ad1c3e1e2870e8b170c6c13b428992f20a2200cc0190b1516364bc858a804b009473942b3804a39c2120c9571ce1086610c82408443088415941ff83fe25ea170c2e112b1080e1018964840308044b54289851225ca2c5c58d12e50a1e1438974854b162c4ba407f854a01fa070cbf701c108fe1dd823e875723641d5439f89d20e7a0e1c9430385265e318899689fb337c27e499997a227924adc9d318390cde5fc8336907720ec60e47b38f66304a3d2c99918451cce59587328bc723f43d2455f94ea157a04cc0990bc521164228c128b0f21d42c346878d061a1a3f6caad0fd9251e1a18a3288a30d0c2284933878a2cfa1f4cb7d07d10bbe1778c12925f18fc6114305860a303a372c5230dc9147e593851e924b2df436a48c389b6230a3a1c7431845099e5be82668beb136c2fac7390beb17d418343db98320f6e7da83db87b6251a42dc1150de917762ee832a8f671e6436d47af9f821ebe1658fb48e43220c390c55d183913ce31b84f3971a2f22070c59f01c31af4070c4f301c306b4070caa101c32a74070c0e10f5d07be1c481ee89f72e2c5e44373984a0dce390837389f60dce1c483728ccf199c4ac465b8cb625923cdc933183509b61368c088f1b10340fe4789983a1e2653b87898f3622921e8c90107a10d9e607836783ce0d9e1b381ae87a3250c4c143c981e61eca0ebc06b03af019c0ebc9ad03af02fc1e441c383ae070e0e183d189ca0f4660783d189b60f461e8878986621e2637d89ec8cd71b0c335c47b0cd71e1c335c78909a5184e537878c800319ac000c0010c27184c7eb478b98361e2e7f089ee8cef316c205406d88ba1aba035c06b00db01b433bc0cd0f1518de31b86778cee309216ecbdb0d790b361bc8196837b0a540dec2a3037b3efc0decfd5037b3f3c0dec2dd037b0b340dec95b037b24bc0de472792861c9e3938c0e903f17742fa440f9826103e47c840e8a131b0c28447278b321c9e0f987388dc31c9c37047ff8f421de6361878682a71c240a946e79446198a0a9cc2302a718fc0a9469783661a5a1bacb1f06eb2cc40d842ef8dae0bbe66286da82a7280c0a9c67702a71de40a9c1a902a7054c177c9df181d054e50181538cee054e17781539826054e3bc8153868a054e60e81538352054e3ff8153920a054e0a9837598460dd606a83758e2e0dd60b3837593960dd619b83758e220dd638183758d3e0dd6391837587120dd660c837588ba0dd6604837586ea1b9e35e86e780b61b9e31c86e786861b9e09186e797961b9e40f86e787ee1b9e07986e7898a1b9e4e386e7877a17ca0afc85b1839054e3bc8153983a054e0d4815382be054e5be81539826054e61181539406054e33b815385de054e45e81538ffe054e4ef81538db6054e17b81538e46054e607815386ea054e43a8153868a054e0b3815382a61b9e4e586e7866e1b9e38886e78e061b9e38a86e798321b9e22e86e798121b9e1c486e780b61b9e2de86e78d7a1b9e2cc86e786861b9e37389808ef31de4492cc13124b280c492c677124b0354492c711124b3024492cc1d124b272c492c925066d28266098a0990ea0972503c8750341249622e89259832249602d811e8d73307435cc45d0d73125435cc9250d711b960ef86e48cef2fe433b45d78636175e0d785d78bae0cc238ec1db0e39004e0098c26940b0774502c1c71301280e6128a038c62308a500c443140314ac2b849ff971a2f3a4fdc9fb183927f6534872c93f729dc2744405880a12c24fcc29f0dad27de2ec85f28d6b17740f34447888e01fa355c6b50d5732a435549ef881207f24f6c73913db03140f349eb965623c24f4c4e518491b2660d86c996721b224dac45b136b125c4dac9b50a0525462e887ce90c301644a8443d835210f60cf86da8817218409141ed843a07b6638821e809f306c027c0ed009f308c027c495009f019c027c1ed009f0a3c027cc71009f087c027c2fb009f16f4027c533009f1da4027c04f08170ecc205c581081710f4205c4270817102c0f345338a6627a628e81e683db306c0f6c0ed03db019c0f6c21d03db279c0f6c1ed13d314744f4c76913d3013c4f4c3b313d310f44f4c4270817102c61349e7843a279e10d89e783a2079a3d8c3570f611dde351877693cb2f6c23d49e38cc62f2a4f0cc1b13c32cac30549d7984a27461c489cc85df0a7417749ad8ea626b6072878a85df0bbc4d6c63918450bbe1778c22909f0d0c33142ef8e120bbe4e882ef833e0bbe4d682ef83520bbe06a82ef8c620bbe61282ef909e0bbe4ef82ef981e0bbe4eb82ef98320bbe1e682ef80ce0bbe24a82ef915e0bbe10e82ef85c60bbe17d82ef85de27860f989e18b7a278605489e18f2a27865e589e1898a27861a2887693bf304c4efc94313bf)) (q (ReplayFast.packedGroup 6 0x28c409147798b9e1de60d487798b2e1de624a8779914a30622fbc5cf0bef06a42fbc0fb0bef165c2fbc4950bef229460c45cf88ea173e60185cf965a173e47c85cf981e173e1a285cf8b9e17de2fb877981aa1de606687798ef21f3e36a87cf89561f3e3d287cf984a1f3e3f887cf978a1f3e2bc87cf93fe28923bcc5970ef312543bccc19142517de2e785f788ea17de60185f7965a17de60e85f7920e17de1a285f78f3a17de60c85f78bee1de624287798daa1de6604877994061de6364877981261de63d587798bd61de63d087788bef11d42fbc9070bef1e742fbcc190bef165c50945cf81f6173e2cb85cf892a173e60c8a1288eb21f423acc0308eb068423ac5cf08eb17dc23ac34508eb11d43e7c4850f9f191c3e7cc090f9f1e743e7cc190f9f30743e7c6c90f9f024c3e7c7cf0fff1eac3ffc5eb0ffd1f3e25f814a88eb0d1423acc0308eb307423ac4750f9f1e9c3e7c8ef0f9f136c3e7c2a7076117de2e785f796fa16e22e7c4950b9f11742e7ca131831126624a8499983212662e78a12857f002415fc2bf18310df605186d486e300241b8cc19057f300c15fcc1d057f1e9c4fd40fb96fa1b52004c00901f70df461140099846002660c8009942e002622e8009857e002600480fb819203ee60480fb8a3e03ee06580fb81aa03ee60180fb8daa03ee25580fb96fa03ee07d837191f20dc6454837191a20dc60938371912e0dc61b884998b22126660e8499984a1266537839187120e464a18391891227321b8c49906e300141b8c4a3183903ee61180fb942e03ee22e80fb983203ee15f80fb801203ee07d8371819a0dc660783718f4a0dc6612837198060dc636a83718fe20dc65be837181aa0dc65e78371978a0dc65c68371853a28aa07dcc2301f7306407dca1701f7117407dc2bf01f7002407dc0cd01f7032c07dc0d501f7300c07dc6d501f712ac07dcb7d01f703ec1b8cc0f06e323e41b8c3e906e323441b8c60306e322641b8c89306e30a7c1b8c29906e30dc41c8c40f072330941c8c59113ed03ee50b80fb88ba03ee61180fb895603ee2cc80fa864b3024192c9b3064b26ec192caf5064b06c4192c5d5064b2334192c133047903ee59580fb983603ee04980fb878a03ee14e80fb8c0603ee4a080fb845a03ee0e8898080133064004ca1700131174004cc030013308c004c7cf00132c04004cafb00132bd4004c391001328cc004c92500133024004c00901f7303c07dc3cf01f70a742fb400988ba002625580099806002636a80098fe2002607d8009824a00263d2800985f600262cc800985ea00261748009853a00266128009844600260e980098d460026004832583620c9650a83248f9f300c3e7c7cf146b220c51aca33146b2ddc51aca17146b117451acc23146b0e4451ac6d5146b12ac51acc09146b28dc51ac7d1146b303c51aca3514731e9461247cf942e1f3e60187cf94661f3e3e78a37853a28de22e8a37983228de1c88a37981228de36a8a3796fa28de1e785f78bd617de29c85f68f9f285c3e7c45d0f9f303c3e7c6d50f9f285c3e7cc230f9f28cc3e745f78bee2f123e7cc030f9f1fc43e7c29d0f9f11743e7c1250f9f12ac3e7c7a50f9f158c3e7c2fb0f9f0bd43e7c2e90f9f16643e7cc250f9f088c3e7c6a30f9f074c3e7ca350f9f12443e74a358b3228d622e8a35824a28d61748a3585ea28d65be8a35980628d63f88a3581e628d660c8a35872228d66048a358a3e28d62448a35942a0c92519ca33146b303c51ac8f9146b285c51ac45d146b1b5451acb7d146b300c51ac5eb146b14e451ac603146b224451ac7a1183928ce50b8a3388ba28ce08f8a33965628ce60d8a33812628ce07d8a338daa28ce1e28a3380c628ce0928a3381ca28ce29e8a33830e007660d801d8126007609f801d803a28ce1478a338452250250bcc23142f285c1be49f793ee12621bec49506fb1e741bec8e906fb019c1bec1e906fb12141bec0d506fb1b541bec12106fb30241becb7d06fb28c41bec2d706fb232c1bec7d106f928c64828a3191f228c60f68a3185f6303a517c1d3145f1f4410d4a2d865a28b6641832a94571b54515c4ab145717e4515c57914571664515c31d14571ea4515c1d3058128a636a8a29895628a62fc8a298af228a62cc8a2984f20c6a512c2c10f5128863098a21943a06b250fc44f0d4528762ea8a1d8362287645088cc8d571aac60c4a179832206a192c5eb064b0c944664a15913628562f98a1590d228562c0831a864b160c192c585064b0c943d44a139806284e60e8a13944e20c240dcc031037206c4184a118a22284614e8a11809215ca507c067023d283665788d09417224c4684a038bfa2f12131c0a704c701d413149ef811627be60489ef81221a72192cb8d0649028e05a80a293db12ac4f6c6fb0ae5233e18d88cf919e26024f2c1d313cb078c18e49b583a60c723d4c5990f5316743d4c31b0f5110c621c8431844226d218fc605063f0c7c13e42eb88620baa498c93105d519d633a82ea93a715d44e9cc7d0ad9272e291841c888b0f14222cb2b009714dc374400f8446003e10d800f8096003a175c2eb088b18dc22249c39caa0092107c20f184526be2cb86de935b163c4d7499185ee26464c18991847625ca2e4c1e70439171e2e385c98b9223da4bdc34308e50a8e14a82a28863) (ReplayFast.packedGroup 6 0xdbe5bd836f96fa0dbe60d836f96560dbe207836f89e60dbe1b785bf910616fe43985bf911616fe43085bf981216fe2df85e3984a178e2f1869998321a661e6869980ce1a662de869983da1a663428699816a1a66607869987ca1a661cb89a88d0b0f74342c5dd07c9178e60d85e394ee178e4bf85e38d0a178e34e85e3951e178e55085e3953a178e3a685e38d66178e3708c288b7f308c2dfcca30b790dbe1b78c1c89e7165c47143e583a20f964c588c686df18fc45142918d461a620f7cc2303df07bc148c49501f507be06481ef868a0afa0f4c27503d3148c2c541c9839207a60ef81ae81cf300c073cc2301cf039c0f4c1a903d307a40f7c3a503df13540f7c631184907a660181e9984607a607381e9887a07a640b830881cf308c073cb7b01cf2de4073cb7d01cf3074073cc0301cf13cc073c0e703d330940f4c93b03d32e340f4c1ef03d30a440f4c49503d307a41b7c79d06df12141b7c5bd06df03541b7cc0906df141c1b7c8d506df1f24244429198060a4660e829196f20a465bd829181ce0a46612829192760a465c6829183de0a46611829189e60a46064829185220dbe2cb836f890a0dbe604836f86de0f9644883e58db60f961a883e580120f960a983e58c760f9646383e58c0609221b7c59706df30941b7c87106df2ab41b7c3e506df06441b7c4ef06df158c1b7cb4706df16fc1b7c5d506df054c46a429198320a462758291983a1e820bdcca30b79039e61180e78c62039e073817b8b2e03ea073cc2301cf18c4073cc2301cf13cc073c85f01cf300c073c0e702f71b6c0bdc8170611039e2f180e78192039e27980e78012039e1ae80e79846039e5bd80e7983a039e60180e792c6039e1b780e781aa039e45980e78f3a039e4be80e78612039e2b180e78eca039e2a980e781ce05ee0e7817b981205ee60c817b944e05ee5b7817b96e605ee148817b82f61aaa3b2c97d0ecb1d94607436f86120dbe4be836f981e0dbe1b7876591261d962f1876591061d9614f876581921d96279876580121d961ae876598461d965bc876598061d963b288a5963624da2f1c4f30bc7308c2f1c85f0bc7300c2f1c25d0bc7205c18444f3980613ce60e84f38f4e13ce2f184f3984a13ce26a84f386a213ce61184f38e1213ce5bc84f396f613ce49d84f3971a13ce0f784f3918e13ce44884f38c0613ce45284f38c7613ca463c1d3118f073446a48a5819222961a888a596fa229610482be8bc7308c2f1c6310bc7300c2f1cc1d0bc71e9c2f1c8910bc7178c452c351114b0ec41b2436f83a60dbe0e6836e8bc730742f1cc030bc7178c452c97d181d221626d86e283df30940f7c89b03df22740f7485f8192217e1a8885f8c6600223ffc35d0fff09d43ffc53101751fc60e887f18382175a3efc1cf118d1a661a2869885ff16f417fc2ff044517762de85dd85e207b209fc345027f0f3409fc06b027f019c09fc5bd027f074409fc1c1027f07b409fc029027f02d409fc31b027f06bc09fc13f0bb91f3e26d87cf872e09723bcc4c50ef3172c5e6469981261a6613f86998fbe09d215cc8cb0573235c15cc0cb0573073415cc2b905b515a6483856980ce15a62de856994620482064c0c918450c9616888d281930324192c7cb064b0c942b4c7d90ad330242b4c56910c117de44a8471912e11d21c8c87111a9032619280c98c7e032660180c981920e4643e8391983a0e4617b87a0819303241c8c63f0649032660180c9965a032619280c9872203264af80c9819211c66128471994611c63158471978a11c65be84718b7a11c62cb8471892a11c64528c1881930e44064c95f01930324238c59708e31254238c4eb183103261c880c992be032660180c9965a03260648471864a11c623885f796fa17de2de85f78b9e17de60c85f7933217de31c8bc88b9f241c2e7c0670b9f28c445744718c722f121c8cc1d072321f41c8cc0312e9056e207832e81933074064c3250193054c064cb2d019321f4064cc03019303240adcc0902b7056c1c8c7a107231b0c1c8c85f07231e1c1c8c921072324441c8c52f072318ec4ba436f91f20dba0adc0c902b730240adc32502b70d140adcb2d02b721f40adcc0302b70e440adcc0f02b71b0c0adc15b08e311c42e7c40f14591266641832c881f17a4442439181960e4660e8391864a0e460a9839198060e4647c83918c8e0e4646a839196f20e465bd8391912a0e4644b8391881e0e4631983918722309223ac48913a1103e192840f82a6103e47c840f9152103e43e840f9806103e2078475893211d66128475994616f21e4c3c9181d0c9623a8325920e0c96482832591f20c966078325864a173e0e985cf8fb2173e60485cf80b2173e06485cf843e173e2e785f793b612aa2e7c5970b9f12542e7cc1914250c9623a832598060c9660e832591f20c966078325920e0c961a2832590fa0c962e7832583520c960cf832598b60c9636b832589b60c962fb83258ef20c9636a832589560c963d283258b3a0c9640b8325984a0c963e78325864a1a6660c869980ce1a6651888ae864b3024192cb2d064b1fc4192c3250d330cb434cc6c308e10c9660483258a3e0c96513832589860c9609b8325979a0c9644083258b0a0c965c4832597b20c965ed83258d320c961918325864a1ffe38284a28f9f241c3e7c0590f9f))) (q (q (ReplayFast.packedGroup 6 0x6a4014c02905af307416bc19f05af211c16bc1cd05af1ec416bc3cd05af306416bc80305af09d416bc2d706470c8c1b7c5f117890c8e0e6832388960c8e2c1832390720c8e43d822285af02dc16bcc0305af0ae416bc1a905af067c16bc84705af073416bc72305af0f3416bc4eb18310afe5ed8c2484bf225c60740b7984602de60180b7857202de39180b7835202de01480b7983a02de06480b7816e097e0a9825f874a097e465825f908e097e0e9825f879a097e60c825f9006097e1a2825f8c06097e13a825f8be22f1205bcc03016f0ae405bc8c3016f1c8c05bc1a9016f00a405bcc1d016f032405bc19f016f316c05bc43d016f211c05bc2d7016f1c2405bc345016f218405bcc09016f32bc05bc719016f1c1405bc8d3016f097c05bc1d1016f070405bc2bf016f153c05bc0b70647165c191c32306df30641b7c06706df22bc1b7c21d06df0dbc1b9c0b506e70bec1b9c7f106e7303c1b8c9df18490dbe2cb84aa8647165c191c9d906473094191c5d70647163c25540b78a9e02de42380b790c202de60480b791c602de60d80b7812602de22780b7852202de1b380b783c602de4ef80b7912a02de61280b78b1e02de19180b7983202de24a80b780ce02de10e80b7816e0fea191cc250647289c191c51f06470c8c1b7c1b106df0f9c1b7cb1b06df1de418942bf98060afe15c82bf83520afe0cf82bf887a0afe46182bf8f260afe26a82bf857e0dbe607836f984a0dbe08287a484bf300c12fc2b904bf1c8c12fc0c904bf06a412fc19f04bf211c12fcc1d04bf0f3412fcc1904bf289c12fc80304bf086c12fc11704bf088c12fc25f06df0df441c42d798060b5e15c82d783520b5e0cf82d7908e0b5e39182d780520b5e60e82d781920b5e46582d783a60b5e1e682d798320b5e40182d7868a0b5e10d82d7822e0b5e11182d786fa12aa15fc8170d1d0ae661182b985720afe06482bf98060afe44882bf857e0b5e1ab82d7839a0b5e06582d786de0b5e16b8371879a0dc21b7cc0306df0afc1b7c2b906df22441b7c7b106df20741b7c1cd06df0d5c1b7c02906df0b6c1b7cbc506df18ec1b7c62b06df27a436d42bf98060afe15c82bf91220afe01482bf868a0afe15f836f82a60dbe465836f83a60dbe301836f86de0dce31d8bc486df00a41b7c2bf06df03241b7cc0306df0ae41b7c89106df0d141b7c15306df232c1b7c1d306df180c1b7cc1d06df211c1b7c3cd06df30641b7c80306df09d41b7c5f117890afe1a282bf81920afe60182bf85720afe44882bf80520afe00482bf85ae0afe38682bf879a0afa16bc88305af211c16bc88513050ae660e87a083df0ed41ff413f919604fe1ab82b881cf1e74073c2d70799038638c861280530324014cc0300532df4014cc23005300a4070c1a901c31c8c070c0e101cf039c09fc3a5027f1b6c09fc291027f04fc0f7c3dd03df303c0f7c94303df18c4612413f984604fe014813f835204fe2cb813f892a04fe2758c1881cf03ec073cc0301cf00a4073c72301cf0324073c0e101cf039c09fc291027f045c09fc309027f02d40f640e791060682070cc0301c300a4070c8c301c31c8c070c1a901c3039c070c34501c32dec070cb7d01c33074070cc1b01c32cac070c06f01c304fc070c15301c30e94070c40f01c3211c070c2f701c321cc070c88b01c32184070c0e103df30640f7c06703df0f340f7c5bd03df07b40f7c0b507c9038660e80e19836038651180e19656038660180e1908e03860a980e1819203861a280e18c1603861b980e193be038607081ef981e07be0e981ef8c321aaa09fcc03027f307409fc029027f306c09fc0fb00df06a4037c59711c500a60648029984600a65bd802996f200a65be8029983a00a6601802983de00a60a9802986de00a62fb8029912200a6014806f852201be037813f890a04fe1ee813f8b7a04fe604813f981e04fe651813f816a04fe612813f928604fe48b813f844604fe0e6813f918e04fe2df847080df165c037c49500df30645094029980600a660e8029984600a60f780298bee00a660d80298cf600a661280298d3200a6445802990e600a6441802986de00a62798029890a00a65958029881e00a6448802981ce00a65bd802996fa00a62de80298bc600a660c802980d600a60338029904e00a609f802980de00a22f1cc030bc730742f1cc1b0bc713cc2f1c5bd0bc7288c2f1cb2b0bc7054c2f1c0c90bc70d142f1c60b0bc703842f1c1d30bc7222435540e19836038660480e18d3a038635980e182d6038635e80e189c2038607085e39542178e2f18c288d57074c0f446998c7e0bda33dcc030cf7307433dc1ef0cf717dc33dc4f30cf7308c33dcb7d0cf7328c2de45f7983a1e8209fc067027f01ac09fc485027f302409fc153027f0d1409fca2f027f235409fc54f027f17cc09fc13f0bef220c3e745e38cf61bd22dfc8950b7f1f2446a437398460dce3188c2486df07bc1b7c0c906df308c1b7cb7b06df2de41b7cb7d06df30741b7cc0306df1e9c1b7c89106df0dbc1b9c5bf06e716f41b9c56306e7328c1b9cc2506e70a441b9c3dd06e7303c1b9c94306e70dcc2f1c5f70aa50a461a2829181260a4622782908b7f165c2dfc4950b7f206c60c436f98060dbe60e836f8f4e0dbe448836f83de0dbe0a9836f81ce0dbe1a2836f9846) (ReplayFast.packedGroup 6 0x13ce60284f38f4213ce42284f386a22642188c311053905f65c9817d972a05f225ac4930d290c4618884b58b2e03ea1f9c1df130d0c4618883f396fa0fce60e83f3980a0fce00483f388660fce60c83f388260fce1a68c1a87c3104c1f0cc1b069b14ac1b44311983a1e8215fc093057f306c15fcb1f13dd096e2b1825b913a096e449825b84b61dd20c6c08b031b15444114047983a011e023818d853e063615088a2808f3074023c7a7008f1c24023cc05008f0fcc023c34d008f0fcc023c009008f3074023c311008f165c023c7a7008f3014023c047031b1b540c6c8ad031b1f040c6c343031b1af40c6c43d031b30740c6c7a7031b1c240c6cc05031b205c0c6c127031b232c0c6c4ed031b12d415f412787c2049e0d1818c808f049c02343f386220fce2cb80fa86233074188c31107e70a7c1f9c2a111450d361f9834d899a0d36503834c86230c44279cc1d09e73014279c00909e7108c279c3c509e7149c47843b783ba2602188cc1d06230c441dbc29f076f0a844514311983a0c463d38311980a0c46004831181f60c462118311892a0c4629583118f36306212fcc1904bf017c12fc3b70e4902e62b580b98ada02e605280b8824f0024093cc1d024f3014093c7a7024f0f84093c527024f1c24093cc23024f121c093c3110845011e60e80478f4e011e3848047980a011e00480479846011e47880479796011e0d18047878a011e33e8047898a011e1b480478686011e4d7804794e2011e3318047824e011e1ab8047808e097e255825f8bbe097e36d825f902e097e279825f84be235a279c35709e713cc27fc2d109ff161427fc5830f510f4e4a383d387a624ca27ec51f09fb306427ec34509fb1c2427ec38909fb13f427fc6bd09ff08ac27fc34309ff27cc27fc3c509ff27c427fc57109ff13fc282c08b0a0b1b94282c5050a6702bc4c344ff89fe302228fc3450a3f063428fc5df0a3f2e2428fc3c5045513ce2cb85b88933166424cc7a909330c6c24c43e18a4e0f861ae83e187c213ce4cf85de897704cc25dc11f09771a6c25dc0690de90d361a6892c896b163c25ac591096b0d5c25ac2d1096b161425ac583096b04dc25ac31b096b0cac25ac609066511c619d897287ff0d140f443fb90b20482191c1d306471f64191c5e704350c3e198830f849a088a14dc29d0537218414dcc0905370d1414dc1d3053728bc14dc60d053714dc14dc063051f0a74147c9b7051f003c147c5230ae506361a2818d8f8606363e8818c824f0d14093c709024f232c093c8d1024f049c147c30f031b1f4c0c6c5df031b30240c6c1b1031b148c0c6c08b031b078c4c340c9831a1ab2014c89b0f8d002601480099846002648380098192002614d800986ba002614780099832002624a800986fa0026650800991d20026004832398b6173a147c0c9051f0a6c147c35d051f00a4147c905051f0a3c191c1d1064731c4191c8f90647303c191cc2306473074191c32307f70ffc1fdc5f107f717bc1fdc3fb04f10ffe06483ff983a0ffe19183ff86ba0ffe01483ff98e20ffe47c83ff981e0ffe61183ff94520ffe2cb8a1287f708d41fdc31b07f7279c1fdc1e707f716641fdc3dd06e7041c182431783820c5e0e88317862e0dce1908373846a0d9a14dc0290537241414dc0c905370a3c14dcc71053723e414dcc0f0537307414dc29b06e730641b9c06706e70df41b9c1ed06e72df41b9c1f306e727ac1b9cc1b05210a6e064829b983a0a6e191829b80520a6e482829b851e0a6e638829b91f20a6e607829b98460a6e601829b868a0a6e14d837393d60dce60d837385220dce227837383e60dce2cc837393ce0dce182837380c60dce081837381fe0dce083837381ca0dce07983738b7a0dce29e8373978a0dce0c38373878a007214dc029053723e414dc0c90537303c14dc28f0537074414dc3450537307414dc32305370a6c1b9c1c106e731c41b9cb7d06e70b5c1b9c3dd13010c8e51383238126278216bc59709d50a6e60e87a0851f0b5c147c029051f308c147c905051f300c147c28f05370a6c191c3cd06471254191c37d06470a7c191c29906473284191c3230dad0a6e064829b851e0a6e014829b91f20a6e607829b920a0a6e60e829b98320a6e14e829a8647136c191c35d064700a4191c8f90647303c191cc23064712ac191c5b906471664191c59d0647205c191c5ed064715e4191c31b0647130c196429b8c320a6e111829b90061ffa147c029051f23e4147cc0f051f308c147c905051f241c147cc1d051f0c8c147c3cd051f1254147c067051f0a6c147c28f06e707b41b9c37d06e72df41b9c9eb06e7306c1b9c09306e714cc1b9c37307f712d41fdc4bb07f7075c1fdc69507f7316c091437d920a0df6483837d80ce0df60f6837d98460df624a837d91f20df6607837d8cee15a21b9cc2306e712541b9c37306fb316c1bec19906fb013c457437380ce0dce03583738ed20482191c2d7064700a4191c8f90647303c191c90506473074191c0c906470c8c1b9c9eb06e7306c1b9c09306e70d141b9c29d05710dbe5ed8bca86473064191c345064713ac191c597064703ec191c29d06473074191c0c90647200c191c56504e90b5e60e87a08573269413a40b799463092014cc2300530324014c0b700530d5c014cc0300530ae4014c7230053)) (q (ReplayFast.packedGroup 6 0x5e01180178012005e1a280178092005e13a8017806e005e0e98017839a005e0f98016809b003443040498ae601260568036808f1a8c311403784ea00de13c803787761a8a011c009004703ec011cc1d00473014011c3e10f41003660e800d980a0036093800d801a008e14f802385420972006cc1d001b3014006c127001b0034011ca09004710f4011c3110047008c01bcc4b006f0ec401bc4ff006f011c01bc009006f154401bc08b006f024c01bc081006f15ac01bc573006f302401bc057006f013401bc6c9006f306401bc495006d0036188800d824e00360b1800d80460036625800d8122003660e800d980a003621e800d89fe0036023800d801200362a8800d81160036049800d81020036043800d8ad600362b9800d8bbe0036604800d983600361a1800d80ae0036029800d8a7a00363cf800d823e0036092800d8a660036006804981ee01260758049984e012602680498092059613e816582e605960e3816583ba27b2075c16301d70c44075c12701d7008c075cc4b01d70024075cc1d01d71544075c08101d7021c075c57301d715ac075c05701d713fc075c09301d7306c075cc0501d710f4075c04701d70244075c5df01d7022c075cc0901d714f4075c12501d7047c075c79f01d714cc075c0f701d70594075c17d01d703ac0bfc17f031330643ce417f831a05fe15f817f916a20820b2c55702cb0c040b2c04902cb17140b2c2d904f903de00680f7812603de2b580f7811603de60480f782fa03de2b980f780ae03de1a180f7810e03de04080f781ee0596465816582ca05fe38c817f8fde05fe0c4817f93ae05fe2a6817f89e605fe2ab817f81d605fe368817f8ac612aa0becc1b02fb02440bec31902fb26542ad41658126059660d816586ea05960d8816589f205960d28bce80a7306c029c3e300a7224c029c8db00a7235c029c79f00a71c64029c16500a725e4029c27d00a70124029c55700a7014c0becc1902fb1ac40bec32102fb05f40bfc4ed05b5014e4498053892a014e08f805380a605fe075817f832605fe415817f8aa605fe3f1817f8ac605fe1ba817f92361712011cc1d00473014011c1270047008c0bfc87502ff260c3d04023983a008e6028023824e008e21e80238622008e27f8023808e008e00480238aa2008e1a2802384ea008e13c80238ad6008e11480238f42008e34f80238756008e4d7802386c6008e08f8023824a008e2e180238956008e011817f801a05fe054823e82e70cc40b9c86902e70b3c4694165983605963a98165824a059660c81658b2e059635c816581c205ca0b1cc1d02c730140b1c12702c7058c0b2c29f02cb0a8412e4163983a058e6078163980a058e0938163887a058e41a869e824f0c44093cc1d024f3014093c009024f136c093c3f3024f24d4093c41b024f05fc093c1a9024f281c093c723024f058c093c14f024f0594093c12704cb1544132c08b04cb3024132c56b04cb0d0c132c38304cb0cb4132c4a904cb0cbc132c24d04cb234c132c8d704cb0b44132c31f04cb1c14132c71913c505fe20d817f82fe0996132833b82fe0cee43a833a848f160c4e5417f883605fe1f9817f926a05fe26d817f862205fe60e817f980a05fe1a2817f811605fe049817f981205fe60d817f8fa205fe29e817f82fe091e12383c187060f0643483c186620f0646983c185a21b521c1c4c5098105fe004817f983a05fe20d817f862205fe2a8817f808e05fe602817f870605fe4b1817f812205fe045817f981205fe3e8817f89fe05fe049817f8f3e05fe299817f983605fe2b5817f868605fe1b4817f8d7a05fe3ce817f983205fe4c4817f82fe128a1c1c31107070fcc1c1c41b0707024c1c1cc1b070714f41c1c009070730741c1c5510707250c1c1cc250707011c1c1c4ff0707047c1c1c125070700341c1c08b070730241c1c79f07071f441c1c0930707306c1c1c08107070d141c1c091070715cc1c1c4f3070714ec1c1c543070703a41c1c0eb07071e741c1c6a3070730641c1c31d07070afc1c1c6b1070726241c1c3c107070e0c2a5c6690a9703dc2a5c1330a971b042a5c583120514f660e853d980a14f62a287a0898313045e5441b853a106a279c56b09e715cc279c0230a95106e20d84f390ea0cee60e833b980a0cee3d0833b908a0cee19d899088370a7420dcc1d08370c4420dc3f308370d1420dc0090837154420dc9430837309420dc279083709d420dc22d083715cc20dc41b03a10fce60e83f3980a0fce1f984f390ea13ce279853d8f4214f6150884488fb03cc23ec0e508fb11f429ec53d0ded13ce1f984f390ea13ca1f9c3f3053915461e285518a4e23c22a2c5970a8b12544ac450583d214160e383b6864b12bc192c325060d0f862cb83e1892a0f861f08c1887e700241f9cc1d07e730141f9c4f307e7258c1f9c31107e7049c1f9cc0f07e714141f9c3f30a8b022c2a2cc090a8b12ac2a2c5930a8b30942a2c5b90a8b1f042a2c3430a8b1af42a2c16b0a8b167c2a2cbdb0a8b13b430b4533981214ce382853391ae14ce08a866c87e713cc1f9c96307e70c441f9c34507e7303c1f9c50507e712ac1f9c59907e707a41f9c3f30a673024299ca0508cd141660e8505980a141600485058b2e141624a8505983214162098505869a306a27fc0d509ff032c2a244f3983a) (q (ReplayFast.packedGroup 6 0x2f3c09dc13b02c303dc0b0c16102c714040b1c54902c7120c0b1c00f02c7062c0b1c709024905862b184aa8277309409dc1d302771f2409dc4450277120c09dc5790277141c2e24131818a04c626e8c0e825b12bc46840c5983a031660280c5817a031621e80c5981e031600b80c58126031660d80c58116031660480c58102031600480c5801a03162b980c58ad6031602b80c5804203161a180c5803e031604880c58b2e031624a80c58926031624680c58d72031660c80c581c203164c480c58b12031601180c5984a031655180c5952e03161c480c593820316062812d8c2e04b6299812d839a1a32062ca2f018b0a6c062c1070599008e0f880238ae6008e2b5802380ae008e2a68023804603161bf8c26817b003405ec009017b303c05ec1f1017b307405ec017017b024c05ec08b017b302405ec56b017b05f405ec081017b312c05ec573017b015c05ec021017b0d0c05ec01f017b301405ec0bd018b0314096cc25025b04b4098c1a902630664098c59f026305ac098cc2702630a6c098ca110c2d04b649d812d89b604b6607812d802e04b6049812d983604b6045812d981204b6040812d989604b600f812d812204b6004812d801a04b660e812d980a04b607584aa824f3064093c3cd024f1c3407340eb815a03ae075812781ee049e00781278256049e09281278e1213d2007c0e9001f155c007c00f024f14fc35140f781aa03de06588ca81d7074c075c7c901d70a6c075c22301d7120c075c0e901d704bc075c2e501d70cbc075c19701d72a8c20340c589b6031660780c58ae603162b580c580ae03160dc80c58b26031647980c58a9a03162e280c58d46031637480c58aae031619280c58b0603163958a0c817b307405ec009017b15ac05ec343017b301405ec5971061008e2b980238ad6008e02b802391e6008e2a68023893a008e6138023899e008a00fc017003f307400fc0fb003f125400fcc19003f007c05ec3c500f7024c19a402380a2008e083802389e6008e0cb8023826204b200fc0fb003f125400fcc19003f307400fc597003f301400fc29d003f11dc41d4017853a005e60e80178046005e2a88017983a005e6028017802e007e21e801f8046007e004801f801a007e2b5801f8686007e00f807b817a01ee191807b818a01ee612807b81d601ee3c7807b981201ee07b807b824e01ee4b5807b897e01ee070807b979601ee5c5807b8f7601ee44b807a824f3074093cc05024f306c093c6c9024f0fac093cc19024f17f4093c4950da903ae06280eb984a03ae00680eb804603ae00b80eb803e03ae05e80eb864603ae60e80eb980a03ae21e80eb919603ae38480eb81ce03ae60c895a818b0024062c00d018b008c062c017018b007c062c0bd018b15cc062cc1d018b3014062c43d018b1564062c0c501d70d04075c8d90d3d031660e80c5980a031621e80c58646031660480c581ee031618680c581ce031660c80c58d92031625f80c591e203160ea80c590ae0972003c1eb000f001c3b340bd801202f62b980bd983a02f660280bd90c202f660480bd868a02f613a80bd806e02f60e980bd839a02f60dc80bd8a9202f646580bd8b7602f638c89d6803f307400fcc05003f005c00fc43d003f303c00fc8350d3d005e0118017983a005e2a8801789b6005e01180178012005e0068017983a005e60280178ad6005e2b9801780ae005e00b801f926a007e4a1801f984a007e0dc801f8a9a007e29d801f80a6007e191801f8ab2007e604801f818a007e0cc801f833a007e075801f824e007e2c8801f8c0e007e307801f803e02f61a080bd8c2a02f600780bd827602f625480bd91ae1c4200fc19d003f066400fc323003f191c00fc56b003f15cc00fc057003f0c3400fc8d3003f271400fc899003f309c00fc13b003f12a400fc329003f0d2400fc169003f007c05ec23f017b006c05ec3eb017b109c05ec4b1017b306c05ec3c3017b02ac05ec1ab017b086c05ec1030179049e25580eb801203ae60e80eb980a03ae06280eb835203ae4d7856a818b0024062c00d018b15cc062c017018b250c062cc25018b1564062cc09018b008c062c1b9018b14ec062c053018b0c8c062c4db018b3074062cc05018b03dc062c383018b05e4062c711018b0584062c4a911ad014e35183fe802f002400bc00d002f15ac00bc573002f0d0c00bc4db002f008c00bcc1d002f301400bcc0f002f013400bcc09002f005c029c32300a7014c062c0eb018b0314093c593024f3094093c949024f271c093c12702c706a40b1c1a102c70c2c0b1c2fb02c7058c0b2cc1902cb1b0c0b2c71102cb20c40b2c59f02cb13840b2c4d302cb118c25141638c8e058e1e68163915e058e18681638682070a093c647024f3074093cc05024f0024093c0f7024f11f4093c125024f04ac093c423024f019c4d140c58012031600680c58646031660780c58ad603162b980c580ae031601180c5983a031660280c58b8a031619280c588fa031607480c581ee03160ce80c58206031610e80c59066031626b80c585c603161dd80c5818a049e09d832881ef191c07bcc1d01ef1e8407bc6c301ef1c4407bc78701ef232c07bc3410f5503ae60e80eb980a03ae2cb883080a70024029c56b00a70d0c029c81700a712ac029cc1d00a73014029c5971061005e607801789b6) (ReplayFast.packedGroup 6 0x1774026c2fb009b0364026c14f009b0554095401f96f6007e602801e80832dec020cb7900831254020c6b900831514020cc1900830e24020c87100832354020c8a100830454020c1b10083134c020c1e30083024400b4023983a008e00680238c72008e3188023984a008e60d80238042008e6078023801e008e43080239812008e5be802383a6008e3e48023945e008e2f280238446008e30c80239832008e50d80239312008e01180418b2e010653b80418b7a010617d804187fe01060b3804182de0492011cc19004701a4011c0c90c0100865c48021963e08aa007cc1d001f0034007c63f001f3014007c00f004321d4010c2f70f41003e60e800f9836003e5be800f981e003e006800f8c62003e612800f8c7e003e31c800f82a6003e602800f801e00861e280218a4600862078021849200861a280218a3e008629e8021870200862de80218f5200862cc8021819a008618d80218662008626d80219186008617a80218db600863d38124801f306c007c00d001f2dec007cb7d001f303c007cc1d001f18fc007c153001f3014007c021001f0244007cc4b001f0634007c5df001f3064007c53d001f16f4007c599001f003c011c43d00471b6c011c7a7004721c4011c8d50047096c011c381004713d4011c79d00470484011c15500470bec011c2f500470364011c6a3044d003e607800f801a003e5be800f9836003e010800f9896003e2ef800f8a7a003e2de800f8b32003e0a9800f983a003e318800f984a003e602800f89b6003e49d800f8702003e00780238342008e0a780238e2a008e06c80238666008e0d78023849a008e278802387ae2062007cc0f001f0034007c153001f0084007cc4b001f177c007c631001f3094007c93b001f0e04007c4db001f2df4007cc1b001f14f4007c5bd001f1664007c18d001f3064007c08b001f0244007c639001f0104007c8d5001f003c011c1d70047008c026c4f5009b025c026c2fb009b09341134041831a010660c804181160106604804198960106065804185b601063cf8041849a01060ee804187ae01061998041856201060ae84788047312c011c3a900470494011c3d700470554011c71500470364011c333004706bc011c24d0839008660d802196fa008660780218a7a00861ee8016803f24ec00fc25b003f0e4426a401780a6005e1a28252801f3024007c683001f216c007cb7b001f3074007c389001f2df4007cc05001f0024007c7a7001f1fdc27e400d983a003600f800d8aa20032003c0070445003614e800d801a003e0078017802e008660e8021809a008660480218126008613780218d921db2007c009001f0034007c56b001f0d0c007c573001f007c007c017001f3074007cc05001f022c007c093001f3024007c17d001f003c010c041004310f4010c02300430144010c92b0043008405ec127017b024c05ecc1b017b022c05ecc09017b024405ec60b017b038405ecb1f017b02f4062c0c501d70734075c1d101d70704075c5bb0375031660480c581c2031661280c58446031634680c5870a031629980c58906275a05ecc25017b074c05ec7c9017b175405ec223017b120c05ec7fd017b140405ec7f30da500866128021887a00860498021983600860458021981200862b5802182fa00860408021989600862b9802180ae008601080bd812202f609d80bd895602f617c80ea80a3008c028c00d00a30024028c01700a3003c028cc1d00a3022c028cc0900a315ac028c09300a305f4028cc1b00a3312c028c57300a3015c028c02100a30d0c028c1b900a323cc028c54d00a31a8c028c49d00a31794028c22300a309f4028c051017b306405ec03f017b182c05ecb1f017b1d9c05ec4dd017b081405ec20b017b0e1c2284023983a008e6028023801a008e0048023802e008e00f8023801e008e0208023887a008e04980239836008e04580239812008e2b5802382fa008e04080239896008e2b9802380ae008e01080238686008e24a80238926008e24680238d72008e22880239832008e22a802388a6008e305802381c2008e4c48023844a008e1038023963e008e1308023804602f661280bd871202f644b80bd8e0a02f646380bd91a202f629b80bd848e1ba2011c573004706e4011c8f300471534011c023017b1a8c05ec49d017b088c05ec27d017b014405ec767017b00fc1024041983a010604980419836010604580419812010600480418ad601060be80418102010662580418ae6010602b8041804201061a18041980a010626d8041926a01061c180419286010661280418372010647980418a9a01063518041893a010614780418bca0106111804180a2010609780419832010602080bd865e02f630580bd85ce02f658f80bd8ece02f610280bd841602f61c38450801f3074007c017001f024c007cc1b001f022c007cc09001f0024007c00d001f15ac007c17d001f0204007cc4b001f15cc007c057001f0084007c01f001f0244007cc05001f303c007c0bd001f10f4007c0c5001f04c4007cc25001f04ec007c825001f1b6c007c7a7001f04b4007c0f7001f0494007c557001f151c007412d981e04b6657812d853604b6074812d86f204b6092812d81d604b6065812c8277309409dc43d0277024c09dcc1b0277022c09dcc090277020409dcc4b02771e5409dcb8d0277)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e16280238406008e33c8023803e008e33a8023a162008e2bf802390c2008e6048023a0a2008e61280238f06008e45e80239176008e6028023a126008e01180619ebe01862818061892e01864988061887201864f38061a1160186844806180d201862a480618dde005a026c00d009b23e4026cc0f009b241c026cb7d009b308c026c29d009b007c026cc25009b3074026cc05009b0104026c345009b22f4026c8bb009b2e34026c70f009b0144026cc1b009b1514026c04d00c30f74030c16f002d01460068051920a0146611805191f201466078051853a014604980518572014618b8940809b1514026c851023d010660e87a080530904014c58d00533bdc014c64100533a2c014c2a500533bcc014c62500530b1c014c28d005306cc014c07f00533954014ce6d00533a1c014c28500533bbc014c62100530b14014c20300534144014c9610053257c014c93b00533d7c014c47b00533ca4014c65900530b2c014c24100533a2c014c2a500533bcc014c62500530a34014c1b3005301fc014ce55005339b4014ce8700530a14014ceef00531884014c2c500531964014c64d0053264c014cfa900531e0c014cbe300530e24014d08b005309b421840239846008e4b780238c7e008e4178023935e1b5200fc63112f900360068c22801f113404a400d853a0036006800f8c62003e612800f8c7e003e60e800f980a003e007801f92861a7a007c00d001f054c007cc1d001f303c007c00f003f154400fc023003f306c00fc093003f007c014c02900830104026c323009b232c026c13f009b0d5c026c583009b0a04026c623046901060078041801a01060a98041981e010600f80418052010630c80418046010660d8290803f007c020c00d0083003c020c3450083008c020cc1b00830024020cc1d00831544020cc0f008318c4020cc25008318fc020c6390083054c020cc050083147c020c8b700832504020c0850083235c020c8cb00830b04020c1dd008308a4020c7a100830c6c020c6db00831664020c4db008312b4020c801008303a4020c0ed008315c4020c43f008311246134023983a008e0068023801e008e2a88023981e008e3188023984a008e31c802382a6008e602802387d6008e5e580239716008e1a28023804601064308041981201060148041843601062f280418c32010613a804180d2010660c8041863a010604880418c2601064c4804182be01061a78041822a010646880418196010615680418b061bb2014c1d3005307344654023801a008e00480238c62008e61280238c72008e00780239336008e1a28023983a008e60280239796008e262802391e2008e1f580238aa2008e60780238c7e008e0a9802389fe008e28f802391ae008e46580238582008e0118029831a00a660c8029892a00a6014804187da010613e80418b6201062c280418b0601062fa80418636010621e80418db601060f180418f4e010625d837480533064014c08700530204014c34500530934014c1c700530cac014c17300530184014c12f0053053c014c377005308e46134023983a008e0068023801e008e2a880238c62008e61280238c72008e1a28023980a008e1f5802382a6008e28f80239196008e38e80239812008e46b802389fe008e478802384ea008e282802385b2008e0f1802386ea008e09980238dea008e3cf80238352008e21e80238a8a223a007cc0f001f0034007c153001f003c011c01f00472184011c32300473024011c38100470034011c63100473094011cc1d00473014011c63f00471a7c011c93b0047136c011c3450047054c011c7a100471b0c011c2f700471e1c011c857004705040ad401f801a007e31f801f983a007e602801f90ea007e17b87a0801f0034007c00f003f14ac00fc093003f303c00fc63f003f054c00fcc1d003f301400fc01f0047008c014c38100531a7c014c0170053136c014c59905f9008e0e980238c320ffa00fc00d003f003c00fc52b003f024c00fcb7d003f303c00fc631003f309400fc639003f007c011c023005316f4014c599002d008e00680238126008e5be8023981e008e2f080238c7e008e0a98023983a008e60280238b6a008e2498023804600a61a28029870200a64e080298d3e00a626d8029860e00a62f98029820a00a608080298d2a00a6046818680470034011c631004718e4011cb7b00472de4011cc1d00473094011c63f0047054c011cc05004724ec011cb8d00471354011c87100472354011c02900472274011c389004713bc011c191004706c4011c1950491007e60e851e801f2df4007cc0f001f0034007c631001f3094007c639001f054c007cc1d001f3014007cc1b001f003c00fc861003f302400fc01f00472ce4011c6c90047103c011c2490047159c011cc190047086c011c49500470d14342401f981e007e006801f801e007e430801f983a007e60d801f96f6007e318801f984a007e31c801f82a6007e602801f8046007e00f8041878a010629180418a2e0106440804193ce0106311804180d201060338041918e010637a80419832010608a815e803f307400fc00d003f18e400fc631003f309400fc021003f218400fcb7d003f18fc00fc153003f301400fc041003f16f400fc3dd003f007c026c345009b0e04026c017009b0244026c4f5009b0874026c9e7009b) (ReplayFast.packedGroup 6 0x1094025c97500970a7c025c21b009715c4025c0ab0b41007614e801d80120076006801d920e0076482801d91f20076607801d9846007600e804b8c72012e028804b890a012e604804b8daa012e2ff804b8bf2012e2bc804b8096018e60d80638956018e2cc806392d6018e0118290809717ac025c6c500970a74025c3fb009713d4025c1d300970c8c0254061979e01865988061853a018637f857280a3308c028c01d00a318e4028cc1d00a33014028c59700a31254028cc1900a31e84028c29d073d008e60480238fb2008a00ec29d003b307400ecc05003b002c00ec01d00a30fac028cc1b00a30034028cc2300a32414028c8f900a3303c028c90700a31544028c09300a30144030cc1900c31254030c06700c3283c030c06b00c3110c030c08300c3279c030c0bf01f101460068051920a01464308051803a01462e68023983a008e60480238016008e07080238082008e602802392b6008a00ec041003b002c00ec00d003b308c00ec905003b23e400ecc0f003b241c00ecc1d003b301400ec345003b1e5400ec01d00a33064028c49500a3019c028c06b00a3075c028c12100a30874028c81f13cd007660e801d980a0076006801d91f20076483801d98460076005801d808200763ca801d868a0076482801d90c200762a8801d981e0076028801d89260076066801d823e0076092801d91e200760d1801d97960076034801d80c60076262801d9716007600b801d80e200762de801d82a60076039801d80c20076049801d916e00760c3801d83a60076428801c80c3306c030cb3100c1005e1a280178b32005e17a801785d2005e17d8017861e005a030ca1b00c33024030c98900c30384030c34500c3308c030c07100c316f4030c15300c31614030c58100c31eec030c86700c3279450e4051868a0146006805198460146482805191f20146607805180a2018614880618126018604e80618b3201860f9806193ce0186182806181fe0186079806181ca1ed2028cc1d00a30034028c90500a3308c028c86100a33024028c00b00a30384028cc0500a323e4028c04100a31e54028cc0f00a3306c028c98900a32f2c028ca1b00a31314028cb8b00a30144030c05300c312ac030c15300c31eec030c7a100c31b14030c78700c3042c030c4d300c30d3c030c069145d014e1a280538b3a014e09b80538932014e0e880538446014e172805385e20cba028cc1d00a3286c028cc0500a3165c418404f81d2013a026c631009b26f4026c53b10650106006804191f2010660780419846010661280418c62010626e80418b2601060c780419832010660e80418b2e01060058041980a01062a88041853a010623b883080170034005c9050017308c005c8f90017303c005c01f0017002c020cb7d00833074020cc25008322f4020c8bb00832dec020c29d00830df4020c86100833064011cc0900473014011c7a10cd5002e004800b801a002e483800b9846002e482800b96fa002e828800b983a002e47c800b981e002e00f800b984a002e3c1800b8cea002e460800b9dce002e00a800b96f6002e5bc800b9cca002e0fa800b8482002e6db800b81ea002e146800b9e02002e858800b980a002e849800b9d2a002e14e800b86fa002e2c6800b90c2002e60c800b9f66002e77b800b8c82002e164800b8082002e860800b8046002e2bf800b8352002e0cf800b9ebe002e325800b8df2002e11b800b8366002e745800b88f6002e03f800b854a002e1c4800b9caa002e779800b84da002e736800b8c4a002e110800b9d0e002e163800b88b6002e142800b8cb6002e139800b9dde002e33c800b8516002e26c800b8586002e162800b8402002e4c9800b8596002e7d4800b809a002e794800b8a06002e0058051892e014629187da809b0034026c009009b3074026cb7d009b308c026c37d009b3064026c041009b008c026c8f9009b303c026c29d009b007c026cc25009b3014026c1a9009b0d14026cb8d009b1c3c026c051009b306c026c545009b0f74026c167002d010614e804196fa010661180419786010631c804186ba0106293804180f6010602485c080470034011c8f900473c04011c8c100473b9c011c90500473994011cc0f004707d4011c24100473a54011c58d00473bdc011c64100472df4011cc2300470df4011cc190047241c011c29d00472184011c01f00473094011cb7b004736dc011c0f500470a34011cc1d00473014011d0c100471be4011c237004706cc011ce8b004701fc011c2a500473954011cef3004739b4011c62500473a1c011c2c700470a14011ceef00471884011c2c50047080c011c041004711ec011c389004709b4011c2210047116c011c93f004709cc011c20100470a2c011c2cb00470134011cf29004707fc011cfa90047002c011c3c5004714ac011c517004701ec011cc1b0047014c011c54507b9002e60e800b801a002e483800b920a002e47c800b981e002e611800b8012002e14e800b96fa002e1be800b9832002e7d9800b9182002e773800b9cca002e0fa800b8482002e74a800b8b1a002e77b800b802a002e780800b8c82002e164800b846e002e745800b854a002e779800b8c4a002e163800b8016008e6db802381ea008e14680238df2008e0d9802380fe008e72a80239cda008e7438023850a008e77780238c42)) (q (ReplayFast.packedGroup 6 0x136c062c727018b1394062c31b066101860668061983601862be806196fa01860168061984a018660e806189da01865c58061978a018605e80618dae018614f8061878a0186004806185aa01862c1806196fa01860e6806190ae0186111806184fa018613a80618b5e0186062806181220186500806192f601860778060819b15f4066cb7d019b0024066c02d019b3094066cbc5019b0f14066c4ed019b02f4066c2d5019b160c066c093019b0fac066c29d019b1444066c1cd019b253c066c75b019b1c9c066c77b019b03bc066c2ef019b088c066c0c501970d0c065c8310193056433140c58b5e03162b880c58aa23072016c631005902fe60e80bf912202fe21780bf84ea02fe33180bf812203ba016c57d005b2df4016cbc5005b02fc016c02d018b0314064c8310193165c25540c5853e03161a180c596d619f2016c0bf005b13b4016c4c5005b02f4016c2d5005b1614016c583005b021c016c6d7005b00b4062c4db018b0abc18a40bf8afa02fe60e80bf89da02fe26280bf817a02fe16a80bf8b2602fe2c780bf981e02fe04380bf853e02fe05f80c585de031644180c589b6031649a80c5856a259205fc29f017f2df405fc57d017f2f1405fc3c5017f0b5405fc583017f02ac05fcc1b017f02fc062c87d129d02fe14f80bf878a02fe04c80bf902602fe05080bf83821ba2055c2d5015715f4055c58301572df4055402d981e00b636b802d89b600b6272802d927600b639c802d860e00b601680bf8bb21a52055c3eb015702ac5e240bd8f423072055c1cd01570a7422240a58d8a1cc2003c29f000f202400340a38fba028e60781f481330f1404cc29f013311b404ccc190133002404cc2ab0133214c04cc3430133307404cc83101331e8404cc7ed08f5025e3188464812b033c04ac099035d024e6018862811b30144ba40878dae021e66682f6810b3eb43d7408398060bda040c4110103037c353407f91fe01fe4a18720801718dc005c7990017100c005c00b0ff101ee047807b981201ee3cc870680e70024039c63700e73074039c7a100e71044039c0ef00e711ec039c71300e70e24039c631184901c6197807198ee0ca2035c36b1845018e25580638436018e11380638f96028a030c4a31831014e29880538a36011a028cc2300a3079c028c04700a3279c028c61b0955013e611804f891a1a02025c3430097289c2b5403d981e00f6314803d84d600f60f3803d873a00f612c803d820200f6083803d807a04a2023c599008d010610d8041843a010605281e680471a8c18e401d96fa007647288ca802f1b6417b400d8b320c6a005cbfd07a1002614e8009802e00260258009801a002661180098012002e482800b8c72002e47c800b981e002e255800b8b32002e483800b803a002e62d800b93ba002e005802392d6008e148802280170034005cc23001723e4005cc0f00170024005c04b0017005c005c639001712ac005c59d00173074005c00b00830104027c6d5009f15e4027c5f9009f130c027c5ed009f17fc027c57b009f158c027c4dd009f306c027c499009f3014027cb8d009f01842484017853a005e02980178096005e0068017920e005e00e8017833a005e62d80178016005e6118017920a005e47c8017981e005e60e8017980a005e00b804f8126013e028804f809e018e0318c18809f22bc027c47d009d018e0068063803a018e0cf806391f2018e48280638016018e611806380a6018e0288063983a018e0d480638082018e602806391e2018e5e5806388f6018e42b806397b61b5a028c34500a3024c028cc0f00a30a44028c44f00a31664028c1f300a3279c028c1030609005e02980178096005e0068017920e005e00e80178352005e02080178016005e482801791f2005e6078017983a005e602801787d6005e47880179796005e4cd80178042005e4fa8017802e01463d18051966201462628051971601460b5805182a60146430805180a2018e14880639812018e60c806383c62882029c04b00a70034029c90700a70074029c1a900a70104029c00b00a72414029c8f900a7303c029cc1d00a73014029cc1b00a70fac029c8f100a72f2c029c99b00a70f14029c4c500a72e2c029c29d00a72184029c34500a73024029c01700a7054c029c05100a73064029c98900a7104c029c4a300a7059c029c6c500a709d4029c78700a7074c3324051868a014614e805198b601461e6805180ce014645780518382014639b805183a201460f6805185c6014604e88ce802f003400bc905002f241c00bc009002f307400bcc05002f002c00bc3eb002f0a7400bcc23002f218400bcc09002f010400bc99b002f0d1400bcbcb002f131400bc8f1002f0f1400bc04b002f007400bc199002f316c00bc1a9002f23e400bcc0f002f12ac00bc56b002f26f400bc049002f014c00bc5cf002f005c028c34300a3015c028c09100a306fc028cc1900a3048c028c66300a30a6c028c98900a301a4078404b803a012e0d4804b9846012e60e804b980a012e2cb804b892a012e60c804b8096014614e80518c720e7a025cc1d00973014025c00d0097308c025c01d009706a4025c5450097045c025c5970097067c025c0410097002c025c00900972414025c167009705b4025c6b7009723c4025cbcb009726bc025c3c500972f6c025c4290097) (ReplayFast.packedGroup 6 0x30e06b80c38792030e06181098ede1dca080ccc502030734080c29f020303f4080cc2302031e3c080c82702033024080cc19020301cc080c5db067d03b65ff80ed81da309207ec8f901fb308c07ecc1d01fb002407ec7a101fb00b407ec04101fb303c07ec10901fb0cfc07ec12501fb049c07ec8c101fb22fc07ec06b01fb306407ec12b01fb1b5c07ecc1d01fb308c07ec41101fb04b407ecbc501fb149c07ec12d01fb2f1407ec29f01fb307407ec7a101fb00b407ec0fd020321bc080cc1b020312e4080c10102430484097ccd506d104b6048812d853e04b61e2812d90a61bc2095cc23025700b4095c06b02573064095c8bf02572304095c12502570424095cc1d02570024095c7a1025711ec095c36f02571394095c93b02573074095c7a102571e04095c6ed0187136c061c0d70187030c095c5d30ee504a62598604824f303c093cc23024f00b4093cc25024f164c2e04125980a3072084cc230213123430f410389d2040e48c86ae80830ce4020c905008323e4020cc0f008325bc020c97100830104081c103021104862598121983a048623d812189d6048625e81aa822b1c0c08ac71707e9042660e81098daa04266118109895604260848115801204561538115822a048600481218daa048661181218af20486255812190c20486023812198120486388812190820486208812198360486048844e822b0a9c08ac7e1022b218460441098b3204265be8109801204261538109978a04260848115878a04560ea81159232045601b811581220ada084c0930213306c084cbc50213052c084c29902133074084c7570213287c40341038c7e308a020cc23008318fc020cc2300832414020c8f90083303c020c96f008325c4020c49500833064020cc1d00831174020c4eb00831b7c020c6af008320bc020ca1b00830a9c020cc1b00831454020c35f00830104081c1170761040660e810188e6040635e810194de04061c48101800604060d58101896e04062598101856e040660d80ff81e61d6a07cca1301f3246441840f780b203de0e7822681db303c076c63701d903ce362883e81e312e40d54023868e008a076c50b184503ae3ac8dce81d33ca4074c237105103865be80e18bda1dba06cc1db01b3023c24f40cd92761eca065c6fd08fd031614680c5888e031615980c59d16031615280c59de6031631280c58ca2031632c80c59caa031673680c59d0e031614280c59dde031631080c58c9a03164c980c59f52031600c80c59dee031632080c58ca6031632d80c5802a031632a80c58c9603167d680c58cbe031604280c5800203161ed80c5892e031615d8696817f09c43bf40bd8e5e02f63cb827681330f1404cc5271791020e441808280c31934030c93f00c33ca4030c761091d00b60168061980a307202ec09100bb1b2c2c5402d8afa00b6004802d96fa00b6016805d80c2017631f805d817a017602e8099874202665e2809989da026633e80998686026635e809982d602660c08099813202fe20c8780813313b404cc02d0133017404cc4c501330e5404cc2d50133161404cc9270133026405fc763017f0b4419740998afa02660048099983a02660308099805a026631f8099817a02665be8099978a02661e2809980ba02661d0809986d202664de8099813202fe16a80bf82b202fe53780bf882202fe60c80bf895602fe04880bf88da02fe05680bf983602fe1f5850481571c4c3094099805a026602e80998742026605e809980c2026631f80998afa02665be8099935e248a02ec05d013302f404cc02d0133018404cc63f013315f404ccb7d01332f1404cc2a1013326bc33e405d817a0176016805d8c7e017616a805d8afa0176004805d96fa01765e2805d89da01761e2805d80ba026660d80998542026605580998762026626d809986be0266607809991fe02664c1809990de02663bd809981de026606580998c7e1cca02ecc1d00bb2df402ec57d00bb002402ec06100bb2f1402ec3c500bb068c02ec4ed00bb02f402ec02d00bb18fc02ec2d500bb031402ec3b100bb11b402ec4db00bb0d7c02ec75500bb306402ec0cd00bb260c02ec09900bb1f9c02ec0bf00bb017406cc47701b3002406ccc0901b3128406cc47b01b3136c06ccc1d01b320c406cc16b01b3128c06cc7ed01b31c0406cc10d01b3042c06cc10901b319bc06cc23d01b31b3406cc98f101502fe31f80bf905e02fe48c80bf839a02fe05f82f2819b2df4066c57d019b00b4066c061019b0b54066c63f019b0314066c3b1019b0d7c066cc0f019b13b4066c755019b2f14066c3c5019b02f4066c8ff019b2404066c8e7019b0c9c066c919019b21fc066cc09019b05ac3f540c5854200b205ec7a11839018603080bd8f423072030cb7d00c315f4030c09300c3306c030c02d00c30b54030c81d00c30f14030cb2d00c30914030c29900c31f9c030cc0900c31c442d5402d85aa00b62be802d8b0600b65be802d817a00b60168061984a01865e2806189da01863ae8061898a01865c58061819a018660d806180c203160e680c5818a036636b80d989b6036639380d989ca21da062c29f018b2dac062c807018b05ac062c08f018b1cfc2d54061817a0186062806185de0182062c57d018b2df4062c02d018b3094062c75d018b13b4062c4c5018b0b54062c583018b))) (q (q (ReplayFast.packedGroup 6 0xa7c01ecc05007b1e8401ec04f007b00f460c404f80ce013e3ef804f93ce013e604804f846a013e388804f8f2e09e201ec47b007b2a5c01ec419007b1dec01ec66f007b218401ec12f007b02ac6044023807a008e26d8023983a008e0208023811a008e611802381da008e650802380a2008e60c80238046013e47c804f981e013e60e804f8b26013e41c804f8f42013e14f804f92da0e7a011c05100473064011c03d0047136c011cc1d00471e84011cc23004703b4011cca100470104011cc2500472ffc011c6d700470a7c011c023009f20e41cf4023807a008e26d80238082008e0048023983a008e3d080238186008e5ff80238dae008e14f802391f2008e60780239846008e07680239942008e027802380a2008e60c80238af6008e2bc802396fa008e48280238b32008e16f802385e2008e10e80238446008e034802380b2008e462802383a6008e23780238256008e60d80238a6a008e0298023804603061a380c1846a03062e880c1889e030619580c181220492029cc0900a73074029c7a10fc1014601e805189b6014660e80518f420146611805181da01466508051920a014647c8051981e0146020805191d2014603380518b2601461788051984a014610e805197fe27e201ecc1d007b1e8401ecc23007b03b401ec57b007b15e401ecca1007b23e401ec905007b303c01ec907007b010401ec051007b00f4029c6d700a7014c060cc19018323a4060c0670183205c060c0c1018f0484063c2e503d9030660c80c180ce030660780c183ce07b201ecc0f007b308c01ecbff007b309401ec593007b171c01ec629007b12ac01ec39d007b041401e40538012014e60e80538f42014e611805381da014e2bd80538af2014e650805396fa014e482805391f2014e607805380a6030638b80c194de030606b80c18c9e03063bd80c18d22030635780c19836030604880c18a4e03061e380c1931a03061a180c18a4a030614b80c18552030621580c1981203062ba80c1842a030606380c1873a03062cc80e480a70144029c04100a70024029cc1d00a71e84029c0c300a71b5c029cc2300a703b4029c57b00a715e4029cca100a72df4029c8f900a7303c029c05301830304098c47b026304bc098cc250263164c098c5c7026323dc098c4c90625030606180c191f2030660780c18012030661180c181da030602980c196fa030606081318b2604c60938c24825f3074097c47b025f2a3c097c389025f2a5c097c419025f1d44466412d983a04b650d812d8d960ada093cc1d024f1e84093c9d9024f1c0c093c8cd024f043435340c19846030607680c19942030660e80c18142030604e80c18a26030606081278686049e513835a81833074060cc23018303b4060cca1018320e4060c7a10d5d014e45c805383a6014e0048053983a014e3d08053920a014e02980c18fb2030639780c19812030602c80c1843e030660d80c191f2030660780c19846030607680c18af203060f380c18a32030648380c19942030602780c180a2030602080c18012030660e80c18f42030636b80c18af6030623d80c18f02030606081278956049e16b8127935e049e2ba81278c52049e06381278712049e21681278006049e25981aa818315e4060c1e701831744060c57b018316cc060c5930183205c060c2e501830304093cc25024f1dcc093c1ab024f2a8c093c147024f17ec2024053853a014e47c8053920a014e60780538012014e611805381da014e65080539172014e0e98053983a014e3d080538af2014e31180538a36014e1cf80538ef6014e41c80538122014e006827a80a3308c028c0ed00a33284028c05100a723a4029cc1900a725b4029c29f00a73074029c7a100a720e41cf405192ba01464b68051853e014600480519846014607680518af20146650805196fa01460618051920a014647c8051981e0146093805180b201464628051981201460298051858201460958051981e0146090805080a71664029c29f00a7074c029c7d900a70c6c029c34700a7014c13e412b80b204ae604812b80ce04ae60c812b918a04ae2c9812b984a04ae14f812b983a04ae3d0812b90a204ae466812b983604ae44d812b825604b629a812d825a04be2b9812f8a82011a096c489025b2d742d641278186049e47c8127920a049e60781278012049e48381279846049e0768127983a049e2d98127853e049e2bc812796fa049e10d8127843a049e0e9812785ca049e17d812783ce049e091812781aa049e46681268257141c095c91d0f01049e3d0812781aa049e0908127923e1e02092c1470f0904861a389508213023c25340e580b203964a989b08183039406040ed984603b631c80ec820306cc080c48f020308dc080cf29020303a4080c50302033a54080c28b02031b0c080c673050503b636a80ed80d603b660c80ed91f203b622e80ed983a03b63d080ed81da040614e839e81fb307407eca2301fb1e0407ec16b01fb1af407eca8f0831030e07e80c38c6e030e61180c3983a030e3d080c38082030e08080c38186042636b8109927604263188c2481af307406bca6f09d1030e61180c3805a030e19f80c3917e030e0e680c38202030e07e80c38c6e030e60e80c38012030e3d080c38082030e04380c38dae030e3c080c3981e030e26d80c387da030e15680c39182) (ReplayFast.packedGroup 6 0x632f8001810a000600080038dd6000e3c18003980a000e3d080038a5e000e5e580038b52000e27b80039d2a000e45e800396f6000e60d80039fc2000e1c48003850a000e3bd80038f02000e00180478eb2011e08580479dde011e6e780478c42011e080804780c2011e4c980479f52011e1518047852a011e7df80479fb2011e3338047a0a2011e4a580478422011e14e8047837a011e20680478812011e351804792ae011a027c03d009f008c027cc05009f2f64027cb5f179100f6020803d818600f647c803d920a00f6607803d801200f6011803d980a00f63d0803d984600f6046803d807a013e2c9804f86f6013e027805198ee014600f805080a71e84029cc2300a71254029c2d71831014614f8051980a01463d08051978a01465e58051898a014602880538e22014e4308c0880a3215c028c3c500a3303c028c37b00a3308c028c29f00a31dec028c78100a30244028c92700a309ec028c1d300a30744028c1c100a30b04028c8cd00a30ca4028c3c900a30434028c14700a3025c028c1bf00a32dac331404f853e013e607804f9846013e028804f8ef6013e3c0804f809e014e048805390aa014e5be805381c2014e5e280539796014e1e28053924e014e13a805384f2014e3378053857a014e0e88053846a014e160836680a30a7c028c71100a32184604404f853e013e607804f8ef6013e048804f90aa013e430804f9812013e420804f9836013e227804f8572013e4f3804f8b7a013e0e8804f820e0e7201ec041007b023401ec29f007b002401ec7a1007b241401ec8f9007b303c01ecc23007b00f4027cb7d009f22f4027c77b009f0244027c855009f013c028c86100a33024028c84100a3306c028c44f00a30ae4028c9e700a30744028c1c100a30834028c04700a30dcc446404f8082013e7af804f8186013e47c804f9e02013e773804f920a013e732804f981e013e0fa804f8482013e004804f9bd2013e483804f9b6e013e07a804f851a013e223804f9caa013e736804f9d1a013e144804f9dee013e320804f846e013e743804f850e013e779804f8c4a013e163804f8cb6013e00a804f8592013e325804f8046013e046804f8f42013e01e804f917a013e3bd804f90aa013e74a804f850a013e777804f8c42013e162804f8cb2013e7d6804f8cbe013e030804f9326013e5bc804f984a013e602804fa182013e028804f8492013e5e4804f9e52013e63b804f8082013e7af804f8186013e47c804f9e02013e773804f920a013e732804f981e013e0fa804f8482013e004804f9bd2013e483804f9b6e013e07a804f851a013e223804f9caa013e736804f9d1a013e144804f9dee013e320804f846e013e743804f850e013e779804f8c4a013e163804f8cb6013e00a804f8592013e325804f8f42013e011804f807a013e45e804f8ef6013e42a804f9d2a013e142804f9dde013e310804f858a013e32c804f9f5a013e32f804f80c2013e4c9804f8122013e3c0804f96f6013e5bc804f96fa013e860804fa162013e33a804f8afe013e612804f8f06013e14f804fa0a2013e027805380a601a613d80698a2e01a6291862280a73094029c6eb00a74144029c1f500a70904029c0f500a70a34029c44700a73954029ce6d00a73a34029c28900a73bdc029c64100a73a1c029c28700a73bcc029c62500a70b1c029c65b00a70054029c2c900a7192c029c85500a73a54029c28500a73bbc029c62100a70b14029c65900a73eb4029c65f00a70184029c99300a73ea4029c08500a742c4029c67500a715fc029c78300a73014029c7a100a70744029c1c100a7073c029c84900a703cc029cfe100a72dd4029c66300a720c4029c75900a709b4029c45d00a7373c029c0dd00a72234029c1fb00a7085c029cfbb00a71034029cfbf00a7125c029cfd500a73f5c029c21100a70b840de404f981e013e611804fa126013e430804f9812013e420804f9836013e7f0804f8a56013e13d804f83a2013e0e0804f8fae013a028cc7700a32154028c09100a32df4028d0b100a319d4028c57f00a33094028c78300a30a7c028cc0f00a3308c028c3c500a309ec028c1d100a30704028c84900a303cc028c7d700a33f84028d05100a32dbc028d093009f0144027c439009f1664027c1f3009f0f74027c78b009f12d4182403d804600f6860803da16200f633a803d8afe00f6612803d8f0600f614f803d808200f67af803d818600f647c803d9e0200f6773803d920a00f6732803d981e00f60fa803d848200f6004803d9bd200f6483803d9b6e00f607a803d851a00f6223803d9caa00f6736803d9d1a00f6144803d9dee00f6320803d846e00f6743803d850e00f6779803d8c4a00f6163803d8cb600f6602803d8f4200f600a803d859200f6325803d8f2a00f65e2803d979600f6794803d878a00f642b803d971600f6328803d9d2a00f632c803d850a00f67d6803d9dde00f632f803d8c4200f6030803d932600f601e804f98ee013e02780539832014e0338053879a014e3ef8053843a014e0e880538382014e42480539812014e0f980538e22014e42080539fc2014e5b78051a1260146828871a809f3014027c7a1009f013c028c09100a309ec028c1d300a3073c028cc0900a302ac097404f8f42013e3bd804f8e22013e4308c08807b215c01ec3c5007b)) (q (ReplayFast.packedGroup 6 0xe43a800390fa000e60c8003983a000e611800394de000e66a800388ba000e0428003853e000e1918003800601364bb804d8c7e013636a804d96fa01362dd804d809a031e61280c786ca031e23880c7818e039607080e58a4e039660480e58ab22532026c38908f5000e14f80039832000e60e80039846000e43e800390ea000e191800399aa000e060800388ba000e04280038012000e06380039812000e02c8003900a000e0ec8003838a000e0268003981e000e00180e5984a03965ff80e581c2039631c80e58956039636a80e593ba039606a848681c321d4070c08501c301b4070c853056d0136611804d81ba0136612804d8c62013604b804d8daa0136293804d96fa013206ecbff13bd031e38880c78d861dea062c323119503060608c1c818700b4061c323115103063a280c18e92030622e80c1810a030643a80c1853e030653b80c1983203061e680c183a6030600480c18e5e030660d80c184be03064df80c1981203061dc8508815702e410d408d843a023610d808d807202360548416810b30743d0406d801201b603680858fc23022036cc2300db0004036c8f100db2df4036c06d010b3064042c06b010b1254042c5bd010b328c042cc25010b0024042cc05010b1b1c042c25f010b18fc042cc1b010b277c042c72f010b303c042c0d5010b1c244ee406d91e201b65bd806d980a01b6611806d800201b65be806d979201b6004806d8d8e01b6096806d983601b6042806d811a01b636a806d88ee01b2046c631011b18fc046cc25011b266436d408580b2021600080859846021628a80858a4202163638085810a023610e808d8b92023623d808d835e02360f5808d8fe6023605a808d984a023631885c0810b027c042c1c5010b0394042c8a7010b161c042c087181d00460088bc480eb242c034c09100d31b0c13a4051871e01461c98051871601461cb80518c6e01462d38088808f18fc611403d9ba200f63a38dce8003000460e4029851a00a622380299caa00a673680299d0e08da011c3d504cd000e61180038c621e92000c02300033014000c00900031e84000d0c100030104000cf5f0003030c000cee700032414000ce65000323e4000cc0f000307d4000c241000337a4000c907000336dc000c0f500030a34000c44700033954000ce6d00033a34000c28900033bdc000c01500033c04000c64100030b24000c64b000342c4000cc23000308dc000ce8700030a1c000cef300031894000c2c70003196c000c03d00030004001d09300070a74001c86100073024001c71100072104001c7e100071284001cc1b00073a54001c915000714ac001cf2900071944001c65900073eb4001c65f0007000c014cc25005319d4014c57f0053011c014c4950053124c014c48d00533064014c2bb005300a4028cb7b0155011e0118047a182011e85880478186011e47c8047981e011e00480478f42011e60280478002011e6118047920a011e14e8047920e011e43080479812011e38880479082011e60d80478a56011e00180478cea011e2bf8047984a011e3c180478082011e7af80479e02011e77380479cca011e0fa80478482011e6f480479b6e011e07a8047851a011e22380479caa011e73680479d1a011e11b80479d0e011e14380479de6011e3128047807a011e2508047922a011e79480478ca2011e32c80478fc2011e74a8047850a011e77780478c42011e03080479326011e7d480478512011e77b80478c82011e16380478cb6011e00a80478592011e32580479f5a011e32f8047810a011e82880478ef6011e0488047a126011e02380518bc201461ee805180a201a62878069891e01a60748069892e01a649880698d4601a60f4805398ee09ea028c0c300a30024028c7a100a33024028c7e100a33a54028c71100a32104028cc1b00a31284028c90500a33014028c8f900a3303c028c1f500a3241c028c0f500a33994028cdb700a33c04028cee700a306fc028c04f00a311ec028c02900a303ac1c4404f9832013e1d989be808f4144023cb7d008f2f2c023cbd9008f2f6c023d08b008f11ec023c439008f26fc023c0750189000e61180038b26000e35480038c62000e4d784aa800323e4000cc0f0003308c000c05300030004001cc25000718c43d24001807a00060118001980a00063d080018002000e5be8003978a000e5e5800397b6000e5b686bc8003013c000c03d000324ec000c053000308dc000c8f90003303c000cc23000316f4000c5e100030004001c4c500072f6c001c053000700f4001c4db00073014001c00900071e84001c905000723e4001cc0f0007308c001c6bd000711ec001c3430007288c001cc190007306c001c0670007173c001c1ed00070fdc001c0d5000701dc001c2e500070ed4001c7810007051c001c00d065100060118001a1820006858800180a6000636a8001984600062de80019946000633a80018afe00062b1800181860006482800191f20006607800187ba000648380018bc2000602080019ebe000678080019dce0006732800183ea00061208001801200066f480019b6e000607a8001851a000622380019caa000673680019d1a000614480019dee000632080019d0e000614380019de600063128001858e000632d8001802a000616480018c96000679480018ca2000632c80019f5a) (q (ReplayFast.packedGroup 6 0x2e20a800b801601be607806f8e1201be3c0806f922a01be26d806f80de02be0e980af919602be16080af826e02be0ee80af829602be09580af8c7602be2de80af820202be006833080df300c037c07b00df039c037c79900df0024037c00100df1054037c00b00df303c037c70900df1e24037cc1d00df1dec037c09100df0a84037c4db00df201c037cbc500df2f3c037c63b00df01d4037c15900df3024037c0af00df01bc14040af983202be1df80af898a02be31d80af983a02be3cc80af863602be00680af915a02be02680af8d6e02be08c80af97b602be0b080af815e190a005cc0300170004005c07b00171054005c2a100170024005c3390017002c0b2c93902cb074c0b2c16502cf201c0b3c83d02cf2f140b3c5270cdd05960048165812220f2005cc2300170004005c07b0017002c0b2c02d029704ac36a409380a609d203dc00100f7220c03dc46900f7300c03dc00900f701ec049c09302971c240a5c29f02971e640a5c00902971dec0a5c0750297086c0a5c0591811024e0018093853e031203dc00100f711a403dc00300f70a7c03dcc0300f7002403dc09300f72f1403dcc1b00f70f1403dc07b029709d40a5c00302970a7c062c709018b0004062c0c5029720f40a5c09102970d1c0a5cbc502970f140a54163983a058e50d847282c330640b0c34302c306d40b0c29307f9057e60e815f98021ada08aca23022b04543bd415d86060576379830682b7308c0adc5c302b717040adc59702b7164c3dc415985420ec20aacc1302ab0a640a9c353075902960e980a584d2029629580a5849e029660d80a5813202960528153898a054e604815383b6054e38481538f02054e46a8153922621a20a7c3c51789052e13d8c76829302d42e24141982605065ff86dc827f0d4c09fc2a1027f18b409fc535027f119c09fcc09027f023c09fc7b7027f234c09fc8eb027f303c09fc36d027f308c09fc593027f132c347413b820e1aba095cc230257165c0954137805a22a2099cc1d02671e84099c7510e5904c609680fa820f1254083412d8b2e04ae24a812b94263062092cc23024b0024092cc13024b0d44092c19f0f59018e0e980639846018e08d80638fa2018e604806380b6018e24a80638532018e031820882370a641e6410b8532122a083c255183102360cd808c819b033460941058c6e103a01ec143007904062628bca81570024353408d823602aa045c08b011903e600089c681db265c61240cd80020332075c001141503a64718c1c81cf00044584087810e304a072cb7b0abd005e00b8c1281c31784611408180120202063c009082100f60a4803c818b074c062c2d31195030e04780c390c6306a060cb1b01832c9c0d8406f8a6a01be2fc806e817f077c352406f983601be03786d48173304c05cc771017301441d340ab983202ae0d380ab823207e204ecc1d013b286426f40838106304a046c091017d01b6001806d80da02360398982810b1f2c191406d984601b6001806d80da021617b8073980a3072036c2a700db01b4039cb7d00e700b4039c257018901b6004806d8e5e01b660d806d92d201b60368073983a01ce20880738d8601ce6048073849601ce36a807388ba01ce29580f880db3074036c7a1007318dc01cc0030073308c01cc001007318fc17b400380da000e01c8003984a000e001833680db3074036c03900db3094036cbff00db308c036c00300db0214036c29f00db01b4039c63900e701cc046c06b011b0e7c60c4073800201ce611807390ea01ce14f80c28073000401ccc23007321d401cc29f007300e4039c0c300e700e4039c06d00e7308c039c63100e73074039c00300e70a7c039c06b00e73064039c525009b013460e406d90ea01b660e806d810a01b60368073801201ce4298410809b30144184039984600e631880398e2200e6604803980b200e601c804d8b0e013604e804d813e0136026807383b2083a026cc23009b21d4026c87d009b0214026c003009b3074026c29f009b0c8c026c711009b3024026c039009b1d0c026c495009b3064026c631009b1564026c3a3009b306c026c059009b02ac026c343009b2614026c0b5009b1e3c026c001009b2df4026c5bb009b0024026c12d009b1c5c026cbff009b1afc026c3e7011900e643e8039984600e6318803990ea00e660e8039853e00e602c8039930a00e62ac80398b0e00e601c804d874601362b9804d98360136289804c80070004001c45d00070214001c875000721f4001c29f00070304001c00300e7019c039cc2300e701cc05cc977017318fc05cc6d5017302ac05ccb7d01730d0c05cc4430173039c05ccc1b0173067c05cc6cb056d01ce0018073984601ce60e807390ea01ce14f8073879a01ce43e807380ce01ce060807388ba01ce0428073801201ce03980b9983602e622180b98172031e31b80c78c72031e07080c799aa031e12f892880e70024039c87500e7308c039c29f00e70f34039c87d00e7019c039c21d00e700e4039c08500e71cbc039c0d500e71c44039c8af00e73024039c1d900e70134039c63900e7063c039c85900e726b4039cc0f00e70374612404d90ea0136042804d967201b2001c085000721d4001cc1900073074001cc230007000c026c879009b00b4026cc09009b112c026c639009b01b4026c85300e5) (ReplayFast.packedGroup 6 0x3074043ca71010f29dc043c0c7010f02ac043c459010f1d1c043c0fd010f18fc043c039010f18c4043c053010f3094043c137010f1dac043cc0f010f0e04043c071010f0414043c08702272354089c10d022706b4089c59f022727cc089c24b1835021e0ed8087867e021e04381e881fb049407ec70901fb000407ec0cf01fb307407ec45901fb02ac07ec0c701fb1e6407ec56b01fb11b407ec34301fb306c07ec6bd01fb1cbc07ec18301fb06b407ec10d01fb03f4089c4150227014c089c8d502270cfc437405383a6014e029866e81fb0ce407ec6a101fb19bc46a40eb8f3203ae07580fd800a03f642380fd800203f608980fd81fa04a62938129819e04a649e856a8227308c089c0fd022703ac089c0010227033c089c79902270014089c8470227165c089c52702271c24089c001022715cc089c6d5022712ac089c0ad02270d1c0bc40fd8c72308a078c59701e32df436a40eb81e203ae5be80eb81d603f62cb80fd8daa03f631c8c2281e303c407ec639184503c600080f1819e03c638480f18f3203c603680f188d203c629380f1843603c608980f181e203f61a380a681e30d64078c8e501e30b6c078c27501e305dc18f40eb8f3203ae00080eb819e03ae61180eb8c7203ae5be80eb873e03ae0358c18819f0a7c067c2a10829001600280cf819e03ae07580f181e203f62cb80fd808203f615080fd984603f631d80fd846203f61f483cc81e30a84078c71101e33024078c1cf0f7d03ae00280eb854203ae07580f18e2203c660480f1839e2012075c0cf01d703c4075c59701d703ac07ecb7d0da903ae07e80eb8a4e03ae60c80eb81e203ae075812986a601ce0928073808201ce2348073854201ce3bd8073812201ce039812984ea04a6001898281fb1e8460e40f18c76308a075cc1d01d7033c075ccd501d7149c075c35301d70014075c0cf01d7165c075c12501d7308c075c96701d725a4075c04101d70a84075c2b701d719bc075c6d501d72df4075c13701d711a4075c8c50435033e07580cf819e03c660c80f1824a03c600280f1854203c643080f1981203c631e80f186a603c638880f1908603c63bd80f1983603c603a80f1838203c60e880f1983a03c627580f1873e03c640988ec81d71e8460e40cf819e03ae3d08c1c819f0014067c067019f0a84067c0cf01d73024075c1cf0435033e00280cf80ce033e15080cf8436033e09280cf800a033e03380cf8c7a033e29380cf86a6033e15080cf83a2033e38880cf8fc2033e42180cf8ef6033e60d80cf8122033e22180cf84f2033e2bb80cf819e0f62053c125014f1dec053c66f1195022e607808b8d2a0572016c605005b04a4078400d824a003660e800d94460ada002cc23000b3074002c13b000b05bc002c353000b0104002c2a1000b18ec002c00d000b11ac002c169000b149c002c343000b12ac002c6d5000b158c002cb7d000b00b4002c467000b3024002c005011725a4045cbff01173094045c6110117164c045c52d011705fc045cc0f01170f7c045c0eb0117224c045c27501171c5c045c5530117022c053c175014f05c435f40058c76001609d80058daa00165be800580820016016800588ce0016604800585420016006800582d200162558005815a00162358005868600162938005983a00160b7800586a6001607e800598360016236800582e60016053800598320016537800594ce001609b80058b76001620c800582ca0016002813f984a04fe308813f827e05fa07ec12501fb149c07ec35301fb0adc07ec09101fb237407ec6cb01fb072407ec0cf04f10036092800d8a4e00360be800d8082003660e800d910600362ae800d84760036603800d8c76003609d800d82de00361a9800d85420036255800d8daa003640b800d96fa0036016800d8af200362bd800d88ce0036604800d8e2e00360bf800d984a00364a1800d981e00362cc800d801a03f627380fd8f9603f607c80fd824203f643580fd839203f607e8181913e0a020bfc57902ff163c0bfc5cb02ff0c6c0bfc4e702ff21a40bfc7cb12a905f6293817d82fa05fe612817f808205fe31d817f827605fe1a9817f854205fe255817f8daa05fe2c7817882fb18ec0bec13b02fb12ac0bec13b02fb30740bec63b02fb220c0bec04102fb15740bec94302fb303c0bec52702fb0d4c0bec2a102fb16640bec6d502f32df40bcc02d02f315e40bcc13702f313344da413b827605e62cb817982f205f6235817d868601320bccc07183904ee0b7813b82f204ee611813b8b2e04ea0bcc59702f305bc0bcc2a102f311ac0bcc52702f318f417941738c7605ce0b7817385420d320b7c7a1183905b6000816d8c7605b6315816d983a05b6612816d8f4205b64a186da82d318e40b4c5270ae5059e3d08c1c82cb30740b2c3890d79058601682da829b2684351414b829a052e0a884368217031c085c29d00e902a60858c12813f04946f4402b815200aa01dc09f007700ec18e412b80be089a08cc35f02b1029e0e980a78f96029e3e880a78e3e117a011c2630047029c01140e78ce20a1a057cc01015f11d461240878f8a308a03dcc1300f7000c043406f982601be1b2806f8c5e0eb2005c73d1811002660180098002002603d8009882a002619c800998460026601800980f6002607380098f320026004800b8002))))) (q (q (q (ReplayFast.packedGroup 6 0x244031c6cb04fd002e140800b84fa002e047800a805b149c016c125005b033c016c005005b0d4c016c299005b01bc016cc25005b018c016c4c5005b02a4016c1a9005b18ec016c093005b2ed4016c72f005b306c016c079005b1b54016c02d01b7165c4ea40cf800a033e31d80cf82aa033e1af80cf981e033e5dc853880c70494031c00500c718ec031c15500c702a4031c1a900c7018c067cbb5019f2ee4067c35f019f1dec067c691019f303c067c091019f14e4067c45f019f0a64067c353019f01d4067cc09019f0244067c005019f02a4067c1a9019f1b2c067cc1b019f14d4067c3cb019f0a04067c8f5019f1abc067c103019f0d0c067cc19019f10ac067c05f019f036c067c4d1044d03361a980cd8a6a1ef2031cc1d00c7055c031c59700c7050c031c14500c70014031c0a900c706a4031c63b00c70554031c35300c7128c031cc1900c708c4031c4ab00c715f4031c0cd00c70244031c063019f0a64067c0cf01d70074075c8cd01d73024075ccc901d703dc075c2f1181d033e1a980cf921601a2066c1250ef501a614c806980d2033629c87f4818b3074062c1b508e502de0028152814b04942d240a1871a028630883a281371f3460e40998a4e053a040c34300990026092800981320026611800981020026088800996f60026010800989b60026004809b8002026e067809b8e12026e3cc809b983a026e026809b845e026e063809b8686026e430809b8e9a026e604809b8cba026e343809b91aa026e052809b8136028609980a18d523092040c12501030264040cc2301032dec040cb7d01030084040c00901031c24040c00101031e64040cc1d01031adc040c04d010308bc040c08101430474050c13901431d34050c5b701431a4c050c13501433064050c8650829026e092809b8132026e611809b96f6026e5be809b8012026e384809b825a026e099809b8b7a026e05b80fa8133049404cc0eb0133000404cc0cf0133053c04cc83d01332f1404cc0910133217404cc0930e19008604c80219836008607580218f32008600080218042026e36d809b8012026e5e2809b809a026e497890c8133049404cc0eb01331e6404cc0010133260c04cc0210133053c04cc0cf01331c2404cc83d0133026404dc86f014d02660928099804202663cc8099800202664c180998006026606780c48043008404ccc2301331e6404cc0010133002404cc0cf013303ec04cc12d010f1514043c34d1835008661180218f32008600080218c7e1b6a004c00100131e64004c00900430084043c6db010f308c043c597010f18fc07d40218042021e004808796fa021e2cb85b880bb028402ec09b10250086010805d9832017653b8c1c80430494010c05d00431c24010c79900430084043c841010f14ac60d4065827a01960ca83d280bb03ac02ecc2300bb1e6402ec00100bb0174032c63f00cb18c4032c41500cb3094032cb6f00cb2dd4032c2dd17910176092805d80120176611805d89b601760ab805d96fa0176384805d8f320176010805d9082017660d805d8b2e0176000805d819e017639a805d8c7e017601c805d8c62017660e805d984a0176534805d818e0176055805d8eae0176066805d928601763a3805d981e0176029805d812601761c0805d838201760e8805d8b7a017637d80708013308c004c125001303ac004c00900bb053c02ec70900bb1e6402ec02100bb210402ecc1b00bb000402ec0cf00bb0174032c46d00cb3064032ca7718390176075805d80ba019626d80658e12019600080658c62019660e8065984a0196538806594d201960558065928601964dc806593560196086806582020196607806591a2019619f874e80bb1e6402ec0eb00bb008402ec00100bb033c02ec6db00bb053c02ecc2300bb049402ec00900bb1c2402ec79900bb210402ecc1b00bb18fc02ec46d00bb306402eca77183900863cc8021981200860008021804201764c1805d8006017636d805d8b2e017619c805d80ba01965be80659846019631f86d480bb1e6402ec70900bb03ac02ec05d00cb0004032c0cf00cb053c032c6a100cb078446540218042019660c806594ee307202ec12500bb02443bd40538122014a010c02100bb302402ecc2300bb000402ec0cf00bb1e6402ec05d00cb18fc032c8470fbd0176004805d8b2e03ea010c02100bb29a460e4021824a008638480218f320086010805d922a1e02010c12500433024010cc230043136c010c597004303ac010c70900430004010c7990043021c010c14f004314ac010c5230043145c010c1570043306c010c78100431cbc010c09900431d1c010c83d00431314010c091004301c4010c54f00433074010c05d00432674010c0ed00431394010c02111a90176384805d8002017619f805d81fa2352010c125004303ac010c52b0043306c010c83d00430244010c09900431314010c79900431c24010c72f00430004010c4db00430294010c5170043148c010cc230043165c010c0cf004303f4010c99d00430174010c0ed0043078c010c94300430084032c065020b14a460740fd81d603f63cc80fd829e03f600080fd8a2e03f629180fd819e03f619c80fd882a03f607d80fd984603f631880fd984a03f63b580fd981e03f62948810810f308c043c597010f0004043c0cf010f1c24043c799010f) (ReplayFast.packedGroup 6 0xce4011c00f00470a64011c23b0047008c015c3c500572cb4015c807005709e4015c1d100570704015c23500571ddc015c1e300570304015c0270057231c015c0410057002c015cc1d0057003c015c33900573004015c08900570494015c1a900571dec015c0910057003c015c33900570a64015c0230057201c015c1d100570f14015cb2d005709e4015c23500571ddc015c229005708cc015cb2b0057306c015c7890119009e2a78027912a0d9a011c23b0047002c011cc1d00470ce4011c00f00473004011cbc500472df4011c41f00470e94011c12d0b85008628e8c1a8037300c004400f801e0ce2009c1a9106d003e092800f8532003e31f800f8016003e00780139836004e2958013886a004e60e80138fd2004e60c80138426004e2d580138036004e1d680138ef6004e00980218042008e01180278e96009e41c80278142009e416808880470a64011cc1d004718fc011c213004714ac011c919004711cc011cc25004706e4011c05d00470284011c03700471a8c011c4ab00471704011c6c300470a04011c1170047043c011c227004700ac33040218532008631f8021801e008660d80218a56008621a8021983a00863f480219832008610980218b56008600d8021875a008648c802187460086010802388e6008e612836480430a64010c63f0043084c010c597004320e4010c0f100431b54010c0ad0043029c010c4690043160c2aa401b8426006e020801b8102006e036801b809220e2009c52b002718fc009c29900270e9c009c6e30027136c009c081002703c4039400f824a003e31f800f8532003e007801381e6004e3bd801384263072007c63f001f0a64007c00f0027084c60e400f824a003e005800f8c7e003e14c800f9082003e397800f8ef6003e05e800f9812003e29b800f8122003e07f800f817e003e1e2800f8026003e07b800f8b5e003e05d800f93a6003e05a800f801e006e05c801b8612006e4788c1c801f0a64007cc09001f03dc007c0bf001f02ec007c1f7001f02d4007c03f001f16bc007c045001f0164007c8ab001f002c007c63f001f069c007c19b001f003c00dc01b004300c4010c035004301dc010c0d1004301e4010c0570045003e0f2800f801e008602a80219832008641c802182c6008661280218c4e00861078021898a00865be8bc680270a64009c63f0027004c010c3ad00430024010c4211839004e09280138c7e004e14c8013817a004e42080139812004e3bd80138e5e004e0488013817e004e016801393a6004e29b80138476004e0098021874e00860108027980a3072009c12500270a64009c72f00271dec009c09100272104009cc09002702fc009c013004f02f4013c781004f18fc013c033004f009c02fc05700bf306402fc0e500bf218402fcc1d00bf1fdc02fc69300bf29dc02fc3990e99015e60480578882015e02f80578256015e0f280578176015e00d8057816a015e018805787e212aa016c5af01ed004e47e801392121a2a005c125001700b4005c57d001715e4005cb7d00170014005c63b00170a64005c35300173074005c0a90017069c005c06700170554005c033001706a4005c0750017073c005c059001701bc005c35f00170d84005c31b00173094005cc0f001702c4005c4730017165c005c52700170c74005c2810017002c009c091002701f4009cc1b00271cbc009c11500270354009c70900272534009c82f0027048c009c0570027004c07b40b1983a02c60da80b1901a02ca03acc0900eb001403ac0a900eb06a403ac02d00eb1c4403acb7d00eb18ec03ac29900eb0d4c03ac15500eb0d7c03ac0db181d00b6092802d816200b629a802d86a600b6002802d853200b6033802d815200b60d4802d805a01d660480758e2201d606280758ef601d62d5807580ea033613c80cd83a20c6a016c0b1005b14d4016c353005b0014016c299005b3074016c08f005b0334016c0b3005b00b4067cc2500dd00b6092802d8c7600b660e802d800a00b6054802d835200b65fb802d8b3e00b6239802d82d600b615b802d8b2e00b620c802d90ba00b601680cf81f62f3a059c0590167033c48c40b1824a02c61a980b1800a02c614c80b1983a02c605480b1835202c660d80b1836a02c642180b1816202ce15b80b397ee02ce612806e81633024058c1cf11b9019e31d80678162019e2e08067800a019e31d80678532019e05880678152019e0d480678b1e019e0598067815a019e612806782d2019e03380eb8b2e1b52033cc1d00cf2fec033c47300cf0e7c033c34300cf041c033cc1900cf019c1fc40b1800a02c631d80b1853202c61a980b1815202c60d480b196fa02c605880eb981203ae38880eb82aa03ae1af80eb981e036e09280db8ef6036e29c8074818b04943f040b1839e02c600280b1815202c60d480b186a602c614c80b180de02c661280b1818a02c638b80b18e0602c646280b1844e02c605880db983a036e0b480db87ea033e0838250818b0014062c63b018b0554062c35f018b303c062c299018b073c062c57d018b2df4062c0a9018b06a4062c4a5018b0314067c353019f0a64067c535014d031600280c5853203161a980c580de031661280c59836031606280cf816a03da062c005018b02a4062c1a9018b18ec062c4ab018b165c062407981ee01e6087814880c7)) (q (ReplayFast.packedGroup 6 0x277c02ec4e500bb031c02ec11100bb136c02ec29f00bb220c02ec09100bb015c02ec88f00bb200402ec9af00bb151402ec7410ae1015e19f80578fca015e1db81e880ab014402ac87100ab2df402ac05500af304c02bc6d500af308c02bc59700af307402bc43300af151402bc6af00af306402bc78d18350156611805580a20156460805590e20156464805580aa015e17b800680ab014402acc2300ab044402ac87100ab2df402ac88300ab0a7c02ac05500af306c02bc52b00af15ac02bc9af0da9015661180558a8a1b52028c05100ab304c02acc051839014631b8051983a01465fb8051980a0146612805185421202024c1250265011e092812e808b04944204043813e0182014c09f005101060928126807f027c2474037813e086201ac09f088d00ce09288428063049415b402d824a1282015c1250f01009e0928780804704943bf400f824a1dea005c00700170084005c0d50017002c007c299001f0ce4007c01b001f0d94007cc25001f3074007cbf7001f003c011cb7d0047011c011c71100472f14011c9ab0047084c011cc0900470f14011c023004f0224013c059004f02cc013c395004f0134013c597023d008e60e80238e16008e37e802393fa032a00dc0070037008400dc01b183900860e780218e22302200dc1250037002c00dc4210037001c00dc2990037003c00dcb7d00372f1400dcbcb00370f1400dc7110037302400dc01b0043090c010c807004318fc010c85d00432464010c82f0043084c010c3ad00430204010c0ef0191006e092801b8016006e003801b8842006e388801b9812006e5be801b978a006e1e2801b8532006e048801b8186006e48c801b8c7e006e10982b6801f001c007c00b001f1c24007c711001f3024007c00f0037024400dc08f0037306c00dc01b00430034010c1670111006e092801b8532006e31f801b8426006e15b801b8a8a006e48c801b81f60262007c007001f0354007c709001f1c44007cc09001f2314007c717001f1c0c007c00b001f0a64007c035001f003c00dc63f0037084c00dc2270037010c00dc01b0043165c043401b8b8a006e07d801b8faa006e4278bca801f201c007cbc9001f0224007c7a1001f04b4007c2510cc5001e19c80078036001e003800f981e003e31f8118800f008c003c01b000f0ce4003c00f000f002c003cc1d000f3004003c299000f009c003c3af000f0564003c041000f1e84003c0c7000f18cc003c091000f0084003cc25000f04b4003c807000f250c003c07f000f2f14003cbc9000f2204003c55d000f046c003cb7d000f2e24003cc19000f001c015c0d7005711ec015c2ff00572f541cd40278046009e19c8027801e009e0058027983a009e60080278532009e013802b818e00ae1cb802b812200ae403802b82622f12013c01b004f0ce43d640238036008e19c8023983a008e00780238532008e0e98023839e008e0e680239812008e011802796f6009e5bc8027804e00ae015802d847600b61b2802d805a00c6020803191fa00c602883a6805b052c016c5bf015d00ae1d7802b82b200ae020802b8c6600ae0a5802b8b7e00ae612802b928602ba013c1c1004f0744013c1d3004f006c013c339004f3074013c299004f303c013c35f004f0ebc013c041004f1e84013c0c7004f0e04013c02106cd008e0e6802383a6008e19c80238532008e46580238a72008e02088de8037049400dc3390037003c00dc00b0037307400dcc0100370a6400dc1a900371dec00dc7810037008c00dc021003700ac00dc10d0037006c013c1cf004f0744013c1c1004f1a8c013cc09004f153c013c027005b2f14016c539005b0f14016c06906cd009e0d48027983a009e600802796fa009e5bd802796f2009e0168027984a009e39680278b2e009e07d8027911a009e1c98027981e009e01380ae805b18cc016c58f0611006e092801b8016006e60e801b8352006e3c0801b8056006e086801b8532006e19c801b8ef6006e048801b801e006e600801b900e006e5e2801b9792006e0c2801b805a006e5bd801b835a006e00d8031811200c60968031874a03ea00dcc1d0037300400dc01b00630eb4018c633006327f4612402d824a00b6005802d801e00b660e802d980200b60d4802d8ef600b6048802d867200b614c802d900e00b65e2802d96fa00b63c0802d805600b6086802d872600b61ca802d86ca00b6044802d984a00b621d802d96f61cb2015c12500570a64015c00b00573074015c339005706a4015c77b00570084015c02300571e04015c0df00570244015c00f00573004015c02b005b00b4018c39300630d94018c35f00633094018cc0f00630274018c0310067201c019cbc500672f24019cb7d00670224019c789006710ec019cc19006703a4019c15f00671abc019cc1b00672a84019cbd50067038c019c1ef0067138c019c1eb006714341114031918e00c629c803191f600c65be8031829a00c607d8031822e07b2010c091004308d4010c0210063073c018c0f300633024018cc1b00630314227402181220086140802180c60082016c02b005b0ce420f402b824a00ae005802b983a00ae0d4802b8ef600ae048802b867200ae007802b980200ae14c802b808200ae1d2802b918e00ae403802b825a00ae07d8bc480470494011c1a900471dec011c0910047) (ReplayFast.packedGroup 6 0x1dc03ec07900fb1f2c03ec07500fb01cc03ec8fb00fb232c03ec5bb00fb308c03ec71700fb18fc03ec07d00ff0d0c03fc66300ff06a403fc7a106a901f61e2882e80f3239c03a4077984601de03b807980ea01e6039807980f201f604c807d8c7e15aa03ccb2d178901de03a8077869601de039807787d601de60d8077984601de0038077811201de1a18077888601de31f8077983a01de60c8077842601de53b86ae80eb304c03ac00100eb000c03ac067183901ce14f8073983a01ce1508073982601ce000806680df304c037c00100df015c60e40698c6e01a617683ac80cf304c033c7a105ed018e14e80638016018e0e780638382018e0e880638d12018e60d8063983a018e4a280638f420dc2030c29d10c1017e611805f82f61b5202ec00d218101063b180708077001c611401d96562f22006c001001b0014006c01d001b2f04006c00d00770184028400d801a0d1a018c54500631e8460e400d803a00365e1800d878a003602e800d800e0036000800d801a00c660480318e2200c605380318f423072006c01d001b2f0c006c05d001b0004006c00d006311a4018c0590435003602e800d803a00361e2800d97820036018800d83be003613a800d8122003631c800c80630174018c01d00630f14018c4e7006300c401dc1e100771f0c01dc08f0077306c01dc3750077078c18d403180ba00c600e8031878a00c62738031978200c65e18031800a00c60038031800200c646980318a9e00c660e80318f4200c634f8031934e00c626d8031806200ee116803b812a05a2018c00500630074018cbc10063001c018c00100631b6c018cbc30063234c018c54f00630f14018c05d00630f8c018c9df00630e0c018c03b00630484076401d803a00c63d08c1c803b000400ec067003b010400ec01d00631c44018cc0900632df4018c5f9006317fc018c00500630174018c05f0063300c018c08300630bdc018c109006311a4018405f80c6017e02e805f8082017e2fc805f8bfe017e000805f80ce017e00e805f8e22017e604805f89ce017e4aa805f8af2017e002805f845a017e18d805f82d2017e04b805f8b5e017e056805f984a017e5fc805f93be017e36d805f8e76303a020c05d008301a4020c04100bf2efc02fc05f00df01bc039c63900e7149c039c36900e7165c2dc406f983a01be002806f800201be36d806f89b601be1a3806f80ba01be096806f810601be037807382da01ce2f48073981e01ce430807387ba01ce60480738e2201ce1f2810a80df04b436a405f8f423072020c04100bf1e8460e40418c720106000804180de0106002804180be0106612804185ee01061a38041808201ce60d80738a8a16e2020c0070083019c020c0010083232c020c71100833024020c71700830174020c53500830424020c0410b45017e003805f80ce017e000805f800a017e465805f8e22017e604805f80de017e1a3805f8c56017e17b805f8e2e017e2dd805f80ba017e293805f979e017e039805f9836017e084805f80be198a039c71700e70174039cc1d00e7198c039c34300e7288c2b5406f980a3072034c06700d30014034c00700d30004034c06900df234c037c06f00e701cc03acc05183901ce36d8073921e2f3a037c7a1183901a65df8069800a01a6000806980d201be36d806f8dba01be40b806f984a01be315830880d31e8460e4031983600c61e6803190c200c631c8031983200c660480318ff60f3a006cc1d001b1e84006c757001b00c4006cc1b001b0d0c006c00d0ad5019e033806980c601a602e80698c7201a6293806980a601a6034806f8ad601be1a1806f983a01be3d0803080d30174034c06300d3149c034c05300d3074c034c09300d3019c034cc1d00d31e84034c75700d3003460d4067980a3072031c00300c70014031c00100c7018c033c2f700cf1e8460e4063980a3072030c7a118390176000805d983a015e3d08057980a006a003c001000d00b65ed802d979200b61e28092800f0174003c02d000f000c003c29f000f3074003c7a1000f001c02bc63100af18fc02bcc2500af1b6c02bc4e500af0cfc02bc06100af024402bc0570e4d018660e8061818e0186407806182c20186388886c80bb301460e402d800200b660e802d980a00b63d0802d85ee00b631f800780ba001e60e80078f42001e00d8007800e0cfa00dc29f00370a8417b4007800e006e26d801b983a006e3d0801b80a2006a003cc1d000f1e84003c007005b1544016c02d00c30184031cc1b00c70364031cc0900c71c44031c5ab10fd018660e80618f4201864318061801a0186002806190de0bda016cc1d005b001c016c551005b1e84016c02d00c3306c030c03300c33024030c1db00c31d6c030402d800e00b660e802d81b200b6236802d981200b660c802d805a018e388806388f6018e00780638306018e33780638ad6018e46b80638686018e086806389461aba030c03100bf0d0c2b5405d983a01763d0805d8db6002a02ac00718450146609805180060bda003c00700a321c4028c05500a30314028cb7d00a33024028c1db00a31df41f640079192001e438800780a2001e02a8007981e001e03d800680ab014402ac8c100ab21c402ac8c900ab2df402acc2300ab015402ec63100bb18fc02ecc2500bb307402ecc1300bb1a7c02ec2f700bb))) (q (q (ReplayFast.packedGroup 6 0x50c00ecc13003b1e8400ec02b003b430400ecc05003b004400ecb7d003b0074017c02f006f0d0c01bca1b006f306401bcc23006f42c401bc545006f0bac01bc06f006f017c01bc5bd006f0e2401bc4fb006f2e2c01bc033006f2de401bc563006f0f1401bcc09006f13dc01bc571006f1b9437f402f983a00be3d0802f8b3e00be85882ea803b307400ecc05003b1e8400ec151003b050c00ec6e7003900ae609802b801a308a012c005004b0d7c012c33d0759006600c8025804a00ae609835e804b136c012c35f004b0004012c075004b1a7c60e401980320096012802b805600be60e802f805e00de6098037980a00de3d08037802200de61180378a8a00de4268037984a00de27d803793ea167a017c03f005f0a84017c339075900ae015802f982600be0068c2280570094015c35300570014015c2a107590096012802b8c7a00ae609802b801a308a012c019004b0094015cc130057308c015c63700570544015c143005718c4015cc2500573074015c4fb00570e24015c7a1005727d435e40258c7e308a00cc019004b3094012cc23004b00ac012c025005f0db4017c00d18250096012802f854201ba012c019004b00ac012cc23004b3094012c62b004b02dc012c00d1825008e04880a48033308c00cc02b00330064011c3530047003460940198056006660e80198032008e0d480238f42238200cd0510033307400cc02b003300ec00ccee70033005400cc02300333f7c00cc67f003300f400cc59b003300d400cc1510033050c00cc09b003301cc00ccc1300333d7c00cc0dd0033000400ccbff00333c0400cc1410033002400ccf29003336dc00cc2370033192400cc0f500330064012c64b004b06cc012cef7004b00dc012c02f004b1904012c02500ef3a3403bc0e70cad01ce15080738c7a01ce05b835e807700ec039cc1300e70a84039c63d036d00ae0158069807e01a6611806986be01a619c841e807f0bb401fc2a1007f004401fcb7d007f308c01fc031007f307401fc595007f1e8401fcc25007f2e2c01fc84b007f13ec01fc59f007f0d0c01fc63f0cf900ae01f802b9ebe00ae609802b804600ae7ef802b8cfe00ae01e802b8b3600ae01a802b82a200ae0a1802b813600ae01580699b6e01a607a8069836601a601b8069805e01a601280699d1a01a62c6806980d201ce152807388ae01ce02d80739df201ce7798073984601ce3228073859201ce3258073846e01ce7438073850a01ce77780738c6a01ce16380738cb601ce009807380ea01ce018807380e601de79480778ca201de32c8077983a01de82880778f4201de0fe8077932601de32680778c4201de780807793be01de61280778c62213203acc05183901ce609807380d201ce611807396fa01ce0188071984601c66098071800201c62de8071983a01c640b869e803b300c00e4069982601a60088069980a3072015c799005500fe609803f807e01a66028c1c807f3d7c01fc75f007f3ca401fc023007f08dc01fc019007f115c01fc03f00d33b9c034cef700d31954034c64b00d30614034cc1300d33f7c034c67f00d300f4034c59b00d300d4034c15100d3050c034c09b00d30024034cbc900d30044034cdb700d32cc4034cb1f00d32df4034c0f500d3028c034cc2300d306cc034c9c300d33954034c03100d300bc034ce8b00d3039c034ce8700d33bcc034c28500d31914034ceef00d3194c034c63500d3196c034c65100d3004c034c65900d33d7c034cc1300d3017c034cc1d00d34144034cc2500d31e84034c1fd00d30374034c99300d33c043c8403f982600fe0038c22805f39bc017c1f5007d008e74a80238d96008e017802380d2008e01180718f423072034c00100d3000c034c18500d33074034c9cf00d30014034cc0500cd00be74a802f982600be1af802f867200be0178069830a01a61508069875a01a603480718c7a126a017cc13005f0d7c017c6cb005f00bc3b8405b80aa3b9a015c7090055011e31280478c6a011e77f80479dde011e07a804780520a1200dcc130037002c61140138cbe004e33c8013910e3eaa008cc2300233074008c0130023304c008c7a100232f14008c3c50023004400dc0070037000400dc01b008f011c02dc0c700b7014c4654047808e016e009805b9826016e60e805b8002016e34f805b89b6016e3d0805b8036016e17b805b978a016e1e2805b8202016e5e5805b8e2e016e388805b8e06016e604805b8cc6016e1a1805b96d6016e030805b80e6016e612805b9356016e396805b9372016e2cb805b8946016e0e5805b9832016e125805b80b601c660d807187ee01c64f98071877a01c60118071828e01c60388075902203e2039c3430d51011e00980479826011e60e8047800e011e00080478d3e011e3d080478036011e17b8047978a011e1e280479796011e26a8047921e011e612804791a2011e38b80478e06011e33180478686011e5b586a88027308c005401180ea004600880138c7e308a008c075002301f4008cc0f00233074008c35f00232f14008c3c5002301cc008c3eb0023306c008c01300230314008cc090023308c008c24b00230044023ca6f0205004603b8011818a0046604801180fa004603c80118f96004603a801187d6004660d80118022011e023824a80fb307403ecbc500fb2cb403ecbcb00fb) (ReplayFast.packedGroup 5 0x1e8400ac02d002b2a5c01140139846004e03380138c7e004e0088013825a03ea008c01100270034611400f9826003e36d800f804e003e26d8040800f308c003c005000f002c60940058032001600280078a56001e60d80078066001e0308c08800b4144002cc1d000b003c002cb7d000b308c002c019000b002c002cf5f000b001c002d0b1000b0004002c05d000b016c002c015000b0a74002ce65000b0074002cdb7000b0184002cc09000b1c44002c06d000b3a54002c01f000b07d4002c0f5000b0904002c029000b0a34002c58d000b0a14002c035000b3bdc002ceef000b3954002ce6d000b3a34002c2a5000b3bcc002c645000b011c002c2c9000b0b1c002c64b000b196c002c013000b001400bcc25002f19d400bc01700430504010cbff00430374010c783004315fc010cf2900433c04010cb7b00430114010c0ab0043031c010c05300431944010c6210043306c010cfe100430244010c8d500431964010c0430043024c010c10d00430124010c99300430744010c1c100430e24010c59700431af4010c3dd00432dd4010d0930e3500163188004803f308c00fcc1d003f003c00fcb7d003f006400fc00b003f0a7400fcc0f003f037400fcc25003f18c400fc06b003f03c400fcc19003f012c026401d983a0076602800880331e8460e400f9846003e60e800f980a003e0068010800b142c61140039846000e0018005801a001660980058c7600160128005984600160018005801a00161508c1280070074001cc130007000c002cc051839000e00e80039826000e00080039846000e0018005800a003e60d800f8022003e5bc800f8056003e295800f983a003e02b800f8f42003e3ab800f8126003e00f800f839e003e010800f984a003e604800f801e006635d8019983a006660d80198a560066008801996fa00660a1801982a200665c58019910200661c480198e5a006600c802f8b3e00be2cb802f868600be032802f8d521002015c01d0057000c015c0050057306c015cc230057304c015c12d00570044015cb7d00570004015cc1d0057015c015c7a100571d5c015c067005700ac017c881005f017c612402b878a00ae5b5802b812600ae35e802b804200ae0c18026803b308c00ec63f003b0ce400ec119003b06a400ec01d00570044015cb7d0057050c015c15102b50076611801d867200761af801d8842307200cc1430033054400cc9c91839000e61180038016000e6098003800600666028c1c8007304c001c0030033000400cc0671839001600c8005803a00161a98005800a00ae31e802b854200ae1af83ac803b01a400ccc1d0033006400ec151003b)) (q (ReplayFast.packedGroup 4 0x3e0b5800f802a003e1a1800f8d6e003e23d800f8b2e003e60c800f8496003e236800f9812003e31f800f8c62003e01c800f8b7a003e2b8800f8e22003e3e8800f80e2003e612800f8126003e1c0800f83a2003e394800f801e013a00bc057002f14ac00bc005002f106400bc1ad002f02ac00bc10d002f118400bc8d5002f302400bc0850d9d0056611801582d6005654b8015953600561a18015984a00563188015909a00562c980158ac2005640a80158ade005624980158c3a00561f780158bb2022a009cc0f001b0024006c757001b1e84006c057001b308c006c007001b14ac006c005001b0034009c0dd002701ec009cc250027024c009c631002711b4009cc1900c50036003800d80220036611800d8c7e0036004800d8f42003602b800d8a5600365be800d8ad600364d785c280170154008400998360026008800996fa0026004800b853a002e009800b9846002e006800b8032002e005801580a200565bd80158062005660e801580660056038801580be00562de8015981200566128015839e005602c801581ee00564a18015802a005e607801788f6005e070801785ca005e20580179832005e06a801781a6005e26380178dca005e35a800e8027308c009c00500270064009c00b05dd001e60e80078026001e4418006802b) (q (ReplayFast.packedGroup 1 0xe00580038eae000e3d0800380ae000e00880039846000e5bd800396f2000e00380038a56000e002800396fa000e009800380060036006800f802e) (ReplayFast.packedGroup 0 0x6c000c0010007301460e40018002000e60e80038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000010000000102000002000000000020101000000000900220002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000010000000102000002000000000020101000000000900220002000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000010000000102000002000000000020101000000000900220002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 45, 56, 59, 96, 104, 113, 157, 181, 188, 220, 248, 253] 0x2100000010000000102000002000000000020101000000000900220002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 52 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
