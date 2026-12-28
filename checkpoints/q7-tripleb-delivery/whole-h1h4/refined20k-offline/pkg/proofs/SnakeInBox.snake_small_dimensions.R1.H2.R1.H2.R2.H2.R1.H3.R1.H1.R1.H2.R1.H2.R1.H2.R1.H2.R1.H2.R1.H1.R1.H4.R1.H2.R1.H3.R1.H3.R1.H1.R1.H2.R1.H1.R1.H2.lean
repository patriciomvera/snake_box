import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111c5)) (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x13224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x10d1a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da394718c5)) (.fork (leaf 0x10e195) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1121dd)) (.fork (leaf 0x11018f) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1ac32863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x110197) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x16626c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc4581300)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431823) (leaf 0x122814))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6985b)) (.fork (leaf 0x15623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1722d44a835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ea3cc728e3)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11518d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc4b837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb7d68236)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f841) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1422741081d)) (.fork (leaf 0x17a2d459835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15229c52889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3446784f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11d88a)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45588d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb5d64234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc35867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3945a8a5)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc658523e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c63847)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x19623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c6785f)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45a899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x102a03) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc2d7e23c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be344678cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x5602c)) (.fork (leaf 0x1da2f45688d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb9d6c236)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x18622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2cc51833) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc9d8c240)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0x121892))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x110a1f)) (.fork (leaf 0x1111a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e2644b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1b235c6a8d3)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446784f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbdd742e6)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e470881)) (.fork (leaf 0x10f1ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x115197) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb4d62234)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f636c5d89b)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11f80e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb0d5a2b2)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11e80c)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xee1a433847) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda19426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb8d6a236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1161a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x12622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120810)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f63746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x102145) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc6d8d3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c69897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10e18d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc53837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb6d66234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17a2ec568ab)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043f879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc758723e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232463889)) (.fork (leaf 0xd619c31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6985b)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0x104147) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc78881)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021f43a86d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc357f2fc)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10e1dd)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d42a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xbbd702de)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1be35c678c7)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcad8e240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842f821) (leaf 0x121812))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3746d85b)) (.fork (leaf 0x15224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10d1b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10ea1b)) (.fork (leaf 0x1101a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x115195) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be36c678cb)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3182b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x11218f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f470881)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x114197) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc4d82302)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2e45a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15629c51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16228448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45a899) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1822c456831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62744d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc157b2f4)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1a433863) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11718d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba15426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462855)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x87)) (.fork (leaf 0x1da2b45582d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb8569236)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c64859)) (.fork (leaf 0x20220430841) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x114a27)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xce595242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2844f88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc52835) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d234464889)) (.fork (leaf 0xea19431825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x107607262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x20238460881)) (.fork (leaf 0x17a2b4558a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6565234)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043f87d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc6d8623e)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19231c62889)) (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x19626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x101147) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7e881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d44c839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x104a07) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f23c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de344678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5702e)) (.fork (leaf 0x1da2b44682d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba56d236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3946a8c5)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0x14624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xca58d240)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4d897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x130830))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722d459835) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1131a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11d80a)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d232462889)) (.fork (leaf 0x1c61cc35863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2dc59837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e460881)) (.fork (leaf 0x1161ab) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb5563234)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1da394568a5)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3785f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11f88e)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe618c29833) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de37c6788f)) (.fork (leaf 0xda1ac3284d) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d454839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11e88c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1181cb)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4c821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e2444788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc2a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb956b236)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0x14622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744681d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x120890)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13623445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x103145) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc05792f0)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10f18d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x85)) (.fork (leaf 0x1da2b45588d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043f861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc758730c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232463889)) (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1762b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10d197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16625c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1101b9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc3d802fe)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6584f)) (.fork (leaf 0xde1b435863) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e899) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10f1dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1942a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbc5712e0)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469893)) (.fork (leaf 0x10416f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcb58f240)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf8618d8db687930c6c6da43c7863636ca16cc2d9199d0ef616c8ccc87770b6466543b785b233221dac2d9198d0b861708cc087270b8465f439185c232f21c7c2e119750e2e1708cb885cb0b94651438985ca32821c3c2e5193d0e161728c9c86db0b9464d436b8016324a1b4c30518750d8e1828c3886ab0c1461b434f860a30d21a6c2e718310bbe1778c0886770bbc60342f185e22fea186c2f117f10b8e5f5830d05c62f7219bc30d17b10cd6557867086672acc2ce4331955e15fa197caaf0af90cb6559853e86572abc2954329955e14a2193ca410af21c62192ca59102a2702191c3d307850c862ee8a810f3d0c7e55a803d01dd0c7631c863b15a10c6e6d780011b610c660e68aba861701ec03842f3867a013c1a242ed95721b145a886c285d3304460980898af6022456042e5992e0a9c64c42e1996a32dc0b5cabb02d619f455e42df994a2c3c65342db99a2334c0cec19d15750b6666182bb198903fe6418c8118aa2c2462b400b801631f4635400b863203fc1828c3d060630bc1798c1f05de303c16f82db05c20b9417482d900163d847af8b9e8017002c5d642d985b22eea174c2e917890b961728bd285c30b845f142db85b62fca16fc2ed180103fe182830305ce0bbc1788c5118a6310461d8c2b185a308c60d8c0917f60c2c17182df17b62f745eb8bcb01fe2f22185cbeb17ce0c2a18cc30506060b9c6338c6918aa315c1878c4d187630b460c8c1115e6304a187cc5718aa30fc5808c40861b0c345e3828f17910c3616f8bca8617184455b430598620adc619430385ce0bcc60e42e786060c1417382e305be2fb45f78be717b62f745eb8bcb01fa2f22182c2f117f90c0e1778c0a85e70bcc17882ed17fd0bce1778c0c85e32fd40018bf685df300c1498c0485db0b6c1738bf085b70b8416d8be085c30b941708bd085cb0ba41728bc285d30ba41768f5f1eba2e72176c00b17550ba616c8bb885cf0b6c1718bde85b70b8416d8bce85c30b941708bc085cb0b941738f5d1eb62e6a173c00b17510b9616c8bb685c70b6c16f8bcc85b70b8416d8bbe85c30b841718f5b1eb22e62171c00b174d0b8616c8bb485bf0b6c5de82df05c23d5c7aa8b9485c3002c5d142df85b22ec216dc2db05be3d647ab8b9685bf002c5d242db97660b665588bae80172ab45d0400980122d3c00542d580122d3400542d180122d2c00542cd80122d2400542c780122cfc005400780122cc40054005800a2b8400342bb800a2b7c00342b7800a2b740034003800a2b6c003400180022b6400142a780022b5c001429380022b54001428f80022b4c001428b95662abc566428995622ab45654287955e2acc5644285955a2ac4563428380162aac004427d80162aa4004427180162a9c004426380162a94004426180162a8c004425f80162a84004425d80162a7c004425980162a74004424180162a6c0044239952a002a11bca93001508ce548800a845b2a3c00542299516002a111ca890015087e543800a843729bc005421994d6002a0fac96b001507ce4b2800a838b20b400341bf9056001a0dec829000d06ee4138006836f209400341ad9046001a0d5c821000d06a640f80068347207400341999036001a0cac7f10005061e3f7800282ff1fb4001417d8fd2000a0bdc7e7000505e63f2800282ef1f7400541758fb2002a0b9c699000d05c634b800682df1a54003416d8d26001a0afc691000d0536347800682971a3400341498d16001a0a3c689000d051632c80028277195c00141398caa000a09bc653000504d63278002826716e400341318b6e001a097c5b5000d04b62d98006825716b400341298b56001a093c5a9000d04962d380068247157c00141218ab6000a08fc559000504762ab80068237155400341198aa6001a08bc551000d04562a780068227153400341118a96001a087c549000d04362a380068217151400341098a3a000a083c5190005041628b80028207144c00141018a22000a07fc50f000503f6286800281f7001c285800481ef001c284800481eb001c283800481e3001c282800481d7001c281800481d3001c280800481cf000c27f800081cb000c27e800081c7000c27d800081c3000c27c800081ab000c27b80008197000c27a800081930024278800a818f0024277800a818b0024276800a81870024275800a8183138c00440b589a60022059c483001102c62028008815f100c00440ad88020022055c3ff0011029e1fe8008814b0c9c00240a3864a0012050c3230009027e1798000813b0bc4000409b85ce002204cc17f0009025e0bd8004812b05e4002409382ee0012048c1750009023e0b88004811705bc002407782da001203ac14d000101be0a5800080db0524000406b814e0012034c0a30009019e050800480cb027c0024063813a0012030c09b0009017e04c800480bb025c002405b812a001202cc06d0001015e034800080ab019c000405380c60012028c0610009013e02e80048097016c002404980b20012022c0570009010602a80048053014c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xcfa346c24916220932345ce1d06be387a344cd570e9a3562343ce6f11d239c2050c33d01420cfa342cd9505a6364a33ecd651ace355c6ac8d4b165e350a338c737157919be1e08aff0795199e2ee87928c0f1e9c3ca45e9868a2b941a0431f87fa2ad405e831e8a7b14f455b452d9586107428fc471088907560ea8aba891728e45198ad087eb23944708ad0879f2af4139826c86d70f3c1f683ca869b2afc0c782ad05490c3e55e859709150c1623b818908a10c0e541852c85a70b4c3e68ab685a72afc1698abd0fa22ada174c3f5156e0b9e2cb861a85cb063c14f42e182ba164216fc3ad11d22b0216cc28f0a3d05760ae866f1571034e55e86790e8e1cea005c2df0cce0b6417082ef19660b941a682e900160b9c181830519263254187836b188230fc6418c811822304c06985e915690dae60c8c2d06d631046418c230c0e2ada1b5cc3b185230e46278c6318d631e2174c2e918920dac07f8c5e869b0dac07f834d18c631ec0058c948ccf064c66e42df99e233bc3338cdf05be3382333c2ef195e0e4c1de83898326336a177c3890cce0d5463d82ef069a3192333cc9106aa31d4635435585de318462f830f05e30b8c62242ef85c60ba462542e386aa199c33882ef05e21964171467185b6305a333c649184d196655b8be50a7a2f9a32bcda1000e368a32acddb000a3772329cab71d3e2574750446788ce3bdc4f58ef888cf2ae477b84671df119467918a3f1e410da67a182d51e890d8e7a580091e990d361748c4f06d219241818c2a85d30d8c17482db06990ba63248c2885b730441748ab5010e304a0c9ccd10326334416d8abf0d42334a0c9cab919a6064c561464f9b9a205c6e7426584ca2af2326c4d9093e288a324cc210a1e308a321cc8119061924321828a83a3385c7158e2d1c3a387c7088b391c11073629185fa81172aec0e6808b03a1192e14582b7051110c620782ff0861191e44285f88c7f21a431f46458ae61c622accab507ba0f4c2ac842e8c7f21bc145463b837e06b44cf463982d6143c39a82648b7b16f42df82868c4f26845bd89a28c330dbc1b282888c2f00e41b7833e8c27288c5c38a2a84df09bc55e461180d6019c123460f958611bc227460b9572063c22f81b08c0b1b0455c4603833a1a8455f4601956e187c2d785ff8c560a2a0fdc1f903f60a122fcca3b12de28b22fac45308b62b3a2f9c81511b917be561845f031a111a2f3c6011569174e57a824a8ba309d40ab824c8b7312ec13c82488b6f07ec03845b584ea07e40a8824c8b67109421182848b632b044628b7b118d16be55b861f024e186a2d6c8c11581129646e84a511a516ae13a826c8b530994135808f0b4f09dc14445a5810a03ba2d1c2af058a1e522cfc6450c8e2b422cec9d513a2273c4e9828b0c7e1904568459b9dba275c76f459991fa24041454591848e2bbc12545858da61b64568449f9132127a2bfcabf0d3a1bf43ca457d89fe272a2bdcabf0f8e1bcc3cc45638f5a1e522b0c8f911e60a2a23ec4bf073111e655d847d08f2157e58981d28abb296409588dc8ab7131c51145598aea2b022abcd0d1a4515566ab827b1ab1154e4a989268a8719ec2a1455196a618922a7ca591122204c2a6c8dd16b6235a2a5c8c91581152656184190a8f11c428d429f853e2afa2a2c62d0d961f8a2a1ca5b087e14fe4e28b7f1391134609b84d08a671a74295c6630cb514a656184451682112228ec8f115a1146e2228ac28a33296421f89c4859b3c2c1668f0c8a2f2ca414f44a582561292269cabf059e134a27ac81514b213d225cc7ad097114564a784808a27289c5bc8a2c8a230f1459d83c08a1f166455b450d9c82395a285ceab058e3ab2282cf2d0a0914263a08abc8a0f2afc2e78a810f31139e2738f368a0b139c79a44f189e22b02281c9d1139e2b42280c5c30bf913fe52a8a4d15a10a8655f82a1164a0a7227eca7d14aa1f2c54c44fb93862e4c4e344e589ca2ae2276ca5909d913e62de856489ef19a414544f5898e234a279ca590902123c096828a89e30e7459b839e89df2aec23b847a89db205446944eb91ea2b42273cf3105a23cca26dc4db156d13960a381490d79138e37f86fd050d131e44984c689c31e5c5bc879c89bb2af4445848b14ba123c39e814b0515136e30d8b5f0c39136637d86f7050d135e55a87ad0b8217ea26ac94b11b5134e55f82110539134609a86be898f224414341d783ae2aea25ccabf0f7e081414f44b582620a2a257ca4f14ae2b42253c8db17162352252c1c50515128e1508abe87f70fec56044a1887e0c9214ec29d157d127e44b82868827104c192449d957605a42388318891f234c0d488d889172af452e8736891319ec14344839026234a240c8db1702236223fca5910fa234a23ec9f108f7074455d446d90be2dfc431444394562e34513443f92f625f4143443586ee234c52c442f8bfe2ad2216c943129a2b42213c4cd14ce2af2205c8e30815105e496892915a110561ed83c306fb0df41bf828487f70fec462840b91ce0a2a203c6031569100e20684271496100a202cb2d0e31100e3fd89d3133d100643d887f050d0ffe55e826f162a09aa1fec3db15690fee56088c1036e23121fcc32307ef0dd41b8828486f30dec1bc828487e70d5c1ae828887df3d4c7b1431b863636ea1f4c31b1b71) (ReplayFast.packedGroup 6 0xf223a5ce731d091d167258e648e83392c72f473f9c4638e239ecdf91c19195e6fc8e128cab195c32a473b9aba35ca39ccd5d1af11cde1da8d468e6334c46a3472f9a6235321c5c38b1a45064e0c98cfe8e57339467f4685832633e2341cce519f11946327874b1ce9193e32787451cc1193e32787411c99193e1e3873f1c750f1e1c7873d1c490e3e19d86851c1d0cee327833b071e0f1c6e2464f8c9e37ea19dc64b06761cec6c5464b8c0e1ce46ba46078b421cdc6af45a1876a1cc46a443b5876a1cbc69943b587161cac692438b86da0ed4687436d83260e2c67d430b8526004c1bc830a83270db40c98ce68a8b066c55f81890342181c55c436f8f72001c2a2436586de21b443b83650c9513e6449856d05261bb42c984f88a87038c06a85428a670a9c4bc86fd0a6514c64b085308b0725842c1458194d220022a0ca850d05119e54285a087df2a142a043bd95061602171c2e307790c361718c71061a119c644436d85c60db41f78c72859b0b3432847538ea619423acc2cd0eb11f263a987588f833b6477447b79db63b9a3daced91dcd1ec67608ece8f3f3b04766479d9d1e0fa23cdce6d1d011e667358e808f2f39b473f47959cd639fa3c6ce411cb11e1e70c8e2e8f07386c71747799c3638c23bac3bb1c090c6e6bf831a8ee7360418d476f9aaa35a23b5cd531ad11da66aa8d6a8ec734ac69e400b8016346a3afc00b1a310ef6638836c85c70ef41718c46877b310c62e43639e760d8a1c9cf3906c50e2679c8f3e85df0bbc681433785de3402005c2ef00163412178c33719d10bbe3af8389077a0e4c17882ef19611d7e19b8cec8ebb0cdc67543639e7a0d8a273cf2f09cd194678f86508eb33c7432846919e361a423aacf190d210b3677a82cc8ea73bcc16646599de21962329ceef0cb11926776864887d33a741f443e19d360f82285ce990a16194c752450b8a163ac23a5ce5d0e8b39243a0ce370e7f388439ece0b0d0b193c6fb43bb9b960eea1dbcdc9076d0e466e383908cab370c1c7464f878e1a1432a8dc10c9e374232ac6551bbd1a166f48dea8637364418d43859b1e0e121a7cd8d069d195e6c4833a878f1cec1e386571b0e1a146cb46578cae369239dcd710e73356c39bcd450e6334bc397cd210e57342c1daccf70717064c671436d990e0c320c9c46703260ed41c58ca9190a0db20c9c19319a9119e63783ef9886316216dcbd705b50da65ea82da86c70fbc1b183691e910d8e1b18f5087df0fbc23383691e8d119e1b18f4e859b0b3478484671dfd0b361668f128cb3196478384671df919661668f108c93192478284671df519261668f0e87d30fa43298ea887d3142c75a43e187c2194c75343e18a163aca1e4c3c90ca63a8a1e4c50b1d5d0eee1dd83c90c9e37621e4c6551bcd0eee6f48df2876f0edc1dd864f1bad0eee32a8de4876f37a46f8439187220edc3278dd4876f19546f143919bd237ba1c7c38f0722193c6e943918caa37821c7cde91bd90c6e18d838f0d0a367a1c7c6571b590e161f483850d0a36721c2c6571b550d3e1f0834f0d0a366a1a7c6571b510cee1e4833b0d0a366219dc6571b4d0cde19b83bb05e232b41c8433783263362186c30d076e0e3c1c28caa861b064c66b42db869e192416d833b061a0cdc32c45278a4e00f455a45fd9e0227c478145b79d2a0f7474942b3855e0ab415981cd1571133626685f28b5316a455e414f854e065c0b1814e8ad7000441888110fe51596149856b0ac901c6149807900e116ae1ed85588b3f09d40ab85d30ba114ae153852a8b3b0a4c2db44fd957a05842d544e9939e27442cf859c858f0b1c47d896c89bf0a4c27c44138812104a004c00909f911162228ac288e711cc00483f109d10b5655a85fd16ae101a151cabf053e2c7415141b387b20b5422d84de83632ae40d88b0d036513462688ab889c3138455f40a9856e02a2394c73f15791c9e39d8abc8e431cf455e471f8e722af2363c6c715710e661cc8ac08e3b00043f942d185a229ca38dc005105d1c4616a84de81e703cc55a45fb8bf62ad237dc5fd15691be63cc8abe8dd31e5455f45bb856e16ea36ac8c315810cce28783328cff05ac559867e85eb000417a46d1858e25b2364c2a7029d0e5e1cb8ac087370e6c560439d873a2b021d0c3a115810e7e1cf8ac08d8b0a4c03840ed81da2ad2077c0ef156900ae147802a83a7074c55d4181857606020e7c1cf15751b0e0d98ab8836b06d455c444d889a2b0a223c4471585112e2258ac288931124561465b854e196a134c269157909ae1358abc84cf099c55e42eb800e0baa136c26d1579113e2278ac28d831b0c55c46bd8d7a2ae235fc6c515711aee35f8ab88d6f0b5454646b580122a62359c79b157d0a961528abe8c43188455b46b185261592312c625156d186e30d8ab68c47188c55b461d8c3a2ada355c79d157d187e30f8ab6870f1e5c55f43558f262afa178c38706aa322c64680ff05e20d546458c81190618c455b42f1956a31ac6388c5b05e202fe61f80bf18810d561aa8c6a8d5339bc2b08e708d4b2afc3d6857e835f06bc55c46a194b61bcc309469b8dae102a34cc81508fd1a5e55d819702c60c6234ac41105091a4e2258ac28cb319645f4435586aa31d2328c6511e4d1a463288f2485b70b6c60a46498c923092347c03900a6))) (q (q (ReplayFast.packedGroup 6 0xe3a39bc36905b61cda2d0c36905b61682327c2db12320da432743c785b60da448c83c71c711a1616d83690d09192e1b482db0c952a1e16d83690c0e35ca1c5c36905b60e2a1b6c36905b60db207fc36905b603fa1dac36905b60ed46a6476380161d8a3e4c5fd0f910b362fe82cc8eb317f43ac46598bfa1962329c5fd0ca51ec64dc87b08f3f26e43cf43e18b6e0f821f4c5b71d220fa2542c9b91d792a0e4dc8ebe94f3171c2e5828682cf059c36441b5835e012c0da4a7382d209b2538c6e7157e1b8455e82cf05491d6e2aa8d648eaf1d6c3ab828a94df0a2c40d880b138d29b64f8851a82cb11c40b2831892d728ec4b54a6b81460a22534cab90d8e2d9c3024a67839e2c7c0eb43659c3a0d9470f4a65958611dc0cf851a930324bc4c04a579aae0a446ac435d86ba00dc1a14a538de6297451142a3957e0abc15144f195820f5c2784a39990618c464040bf987e310405f85c5156928de40d896f0a7d1e4e0ae866d049915ee55f86f3157e15ec3e38b6d0f2528ce4b7881b1345287e1458805094928463e689bd050d280655f819b059e0a924fec7fb051527ee55c85230f761aea4fcc2db06d233d41c549f788be063c4fac447168a11221acc35906b62b3a4f9c5350a420b624f2cac308be062422549e380fe09dc12649e195760b3c4efc16903a9277655f83870d66176427149db9a0e258c3698ab886c7139c3aa850506c51c7e38f8b6f0ce1276629f88150a0627bc4e049cd817a0abc15149bf8f5a021455a49bd947626d63fb899c8ebf25644a5851080170da43af89bd19e626ec4da800a937b0cdc00549bb92c6337a4dcceb712ea3ae21b4cca502ba329a16dc9b905b6149c1b449b995720da401f82da936f0f9c55a43639e820d8a4dac2f105dd265e50f8a111381264605e8910931b0f5c1e645db8bae176c14348cf919e2af24c3c1b7033223720d1c1bd034623724c2c621021a186a4c1c62d0c5e2b423fecac10ffa26062bc85ac8a972d5c2a5497f956e0a2c29c860080872adc314858b0c4100b60168043005524e62388450862b0c5417a43e787ce24e45604979956e14e431a496d806600aa31acab70b2e136a319c6350c662b420a1c143157925ae4b78a268287296c0a1408d94b22582039c08d00e5245e55f82cf122d2456469891511ba04ac145496994ba259e2cb88d2861b341c0f78d0885c733d434140ff85c603fc18649659bfa3842193cd070d9e3422079c7bb064d0126079804901dd258e68381e11a11250e4a18abc92c3102c2a68481101a1634145495d8b260a1a4aac8e70b1a23624a8cec51da525366968d348ea3355c3a88d588b3339bc2cc8e70928f1c840a58670841f152c09685ac841b08341078284928b080410182849287163c46c81330e4124f646e812b11a5197632e865a90d329742cb830f02961c820a1cabd0e8e21a209fcc83190204fc0a182889263196c14349298516102c40488de924b180c55c491f9cce39ea039c0730d8924666de83091b7d245e0cd829c862f0c5c17a4915901223740de88649193232420588d891932d742c788c892230f5c1e141158d76045435f490f9daa3b8a484c597156d241e16f828892071f2432984e70eaa0e242828392920319b435e48ff8222046c30e48fd8e920a2a16bc2d7159d23ee69a8d4a8fd71fac56148f5958611c445c44b5956e165c46c848f096a1882465c5771195233e3a4858f0e412326205828b10122372463c56d0d6123164ce816d1349230e3128b5b0c3d230655b86290b1a188245bc8b7158522fe2c986b0917b2ad42bc87bb0bf522e6561819b0a3522de0cd84770a3522d60b589c090eb21d44388ad091632ad43148573085d156622f8ab90cda27ac4d145098a122af21fec3fd07b618a42ac48a9816e02ec14248a793e21122184c7fd06122b02451c9f108ee216a3fcc7f90ad5227e4d1881b0226046435e488788be00ec19e486b84d22c4c13548698cf21ca242fc1d906c921564f884488433086456845478312151a429c35516da1be2428c7eb157521360c6828490972ad4274881b0a4a0b52424cad10a06279c4d048038fea200c38e48458f861f2c28148438b5e187c08d881a90830b3c15448378a922aea2d2c69f0d3a0a1a017c02f0b4920d60b286c88fbb2ad405b87dc905f04a40978620905b1a74295482b956a15d4314842e9053177455a892f0aea18a43d6842e904f19ac1454825934606ec4ce482392e225cc14348218336062455c87a70c061aaa40fc4570fd514262c587490a122dac39047ed92e21fb240ec28503f6053a40dc9d313aa0a2a40cc19b03122ae43018562900309cc2fa47f392ea106451e8a248113022455a41b185a60b3c37c40399572077401c81b08abf2aec2af847a8fe312dc51f8a248fdf02ec3e947ed8fee15aa3f5c447163e113a34ac40f0d29169655a82bd0b491fa616582dd159d1f9e3e187a309c11f9617d82f48fc72b0425b807d07311f863e38abc8fbf085410982848fbb2ad415e807901dd118e01984628843058c364441f8842107c14247db83b2077414447d9810a0e62231c30708c60cf23ebc0790b391f5655c82bd02a606ba3e9c031033e00aa3e8c5d50d611f364bb8979050d1ee64bb880f0e39065649883e7158105fe0bf81951381183e22b8ac30812183a1e4cebb1d2e) (ReplayFast.packedGroup 6 0x9e41398ace978f05ac1364bc58b1215925e1c6eb0dda0a1a06cc67b0cb5035e06c80d706852e5e44a8a2296a32aec167819b0939190655a8b9716a220aa163c641058d2f066c282c11b050bbe1778cf519f924c63e68930977f0dcc4884bbd93362eee5c7899c97732754560881b0aea0fea31eca3f14760e7231bc6370c7a0a2a04dc2450136091a0b3c1f9083a059a5dbc085057a09145dacb2304852ece2cb898486270c4c17a4bb188ae0bf419e41df8baa176414341db83be076c5674baf8ade1ac25c2c8d3170a23525d6c95912960f2a28bc9210785128e4ab8ab680c70a242d3808300b7018c594805b01510ad655f80bd056a2afc28b84a2908307dc4204bab85a60b3c3904ba99122120a5d3c6871ced2e8655c8525174113ae47684ea974b2adc2cb8ba509d2140c4a48a90974b2adc3e2862d0c492e8e3fd854a9743043c5344b9f87b22b3a5cecabf055e02f414f4b9b87a60f2a5ccc5250df52e5e55a85750c52179a4feca3b103628cc565866913f92dde20d841d0bc12bd655b89570c69092e1258af504991dbe442876e968b148c2034b2f9aae0a346ac485f95820e7c57a83a08edf28ec42f47698ede1da46ab8d591a9e350c5978d40950728f44ce4237840a0aa210cc2370431086e4ce821b1341217e5128b771459211608d81110c451b0e3368ab902ba19ac42f86c28f632adc42288428f3f140c5688a45133d16de2db87b087d30fa43d8439187d21e7a1a7c34f07210cde19b8d1485df0bbc68b47b195061ec259eca831d950eee2858e731d110ede1db89190776381a542c3b71c051efe1db8e008a17142c54243e19d1a0f822f0c0cd168917162e28ab6858b178455b42c185822ae416287bf1569177e2ef8ab6962703ac59e4807900e2c4a5cac20715292dbe15780bd03362102578c88516dd2abe56084bf0fb12a3622f8a8c93ef27dc5614165832e0592434c869157921462e087c30c5a187a3fcc9710ff120de30188368a8f151c561455988ae15623e8c85115851ee644887b88ae31b942b887d08fcf1f9c55f4a67947625bc512481f903e2b0a185c00d0615175e44685d68f3b21b430c88770f3920d65788abe8dbf107441a458794ce2aea2b4c6df0ad2161c358485390a62afa330c6e30cc21a7432d47ed91061fb2307c60f15850676103819d0f0a0a72197c087065d0cc604383308fff0c2455787fe93b7276c684472b8eba1caa57cc6df15f11c7e38f8abc9727132c55e4b8794b228b25bfc957156d28a652e8a2896f7106c20e828496eb1b9c5124b71819e0f0a5b7ca8115612d863318ab896bf0b444c14b5d8b660bd25abc87d14b225aa5aaca5908852d3e5618b4d88ae111a18ac41b06292d2e74583e0883f033c20f4b4988ca1c425a3c2b105562b3a5a2c0cf05092d0e293833c967f0fc41e54b3d903619ac4cf4b3b8cca196a59cc9d3101a271226fc56f09bd2be62b88af8966f16dc3cf4b1996321a1c560405b80b6017c1244b339cee2cc65428e870a152cb63d68ab49657341c2c28d0883e3341c0f88d0890d721ac55e4b2980ce01ac124406380c601a41244b27956a10bc5a885e68d37341c68483270d352c9637886ef050d2c760b8828a963339bc1d98e70962f008400f813f156a28e455b4b15948e1ada589c8230fea1c723a5ce1d1672387a1e4c74b07912c464f28aba961f2adc4a9861a9617254c49789268b9317242b686df15f12c260528288960f2af46a08689160b352c6b04b03806a07740dc498193022b022d3c2750b4d2c0655a803b057a03b257fc373096e12a2017cab507ae2ad405d802e928f2af44c2894709692bee444888d050d2be644685950d612bde51e8a3295e700c419e467d9ace19f46a08d4a95e30a9457e829c8bf329642fc4aef8a460b62575c19506851d5e6ab87571ab10d061a08b33067d2a7621f8a9c8d1f02843474ae78f462ae2347c68f05112b9673d8ee31d163b541f08ae395063b22570cab9031a06ba45ac8b50d912b7e599839c95bb15d41454adb8bca178c1434ad98a1e234a41ac19710692b5e0ae899a95ab252c4694ad395820e84578839a95931b9c3798ac88ac72afc2d28562956703840658ab3157d2b363e38670959728ec4b78aac95932aa455e4ac78f5a054c55c45a38b4a168a044c7a90af217ea043c087011106be55c845f035d2b16001828895671e9c2d286e895631b9c5208a2e955b267c5b389a495571bcc52d8a2e835f00ec0d74aa982a209d42c84aa790261c72552ca3d145d2a8e0a982bd04892a8618487f7073102ce16282448053012c01481d2816302c40598ace8be7252c2f94a9f92de2a7652c8a2e95370e741d0807d05f60a1254cc08307392a5e7048e291bea1cf245fc3d706ee0f0a2ebc5d7117d2a5652d8a228bff18a42ff4a93860e115c19e4a91956e187c5ac8622812709140498248951f0c041a24a8d957219b44f586ba951727ac2244a8981fe31aa4dcc3f71221240e25b83988f3b0aec145454b9582152c36a45fd8bfa240a3a9c5fd0ea516de2db879c879326e42db83c88c9317f4324450b8b6e142a3aec3690eb9195648c865486770da448c82db0676384a1c8c9190721181e1b482db0c0e35e21dbc919076d1dd648c8774866f0da419b42f186d20bc20c9c2db06d2064a177c36905dd0e3e1b4891905b6)) (q (ReplayFast.packedGroup 6 0x199a668cb3d1da90cb629e832c999f1a4439d4ccd9c3a387c5eb8c2e996f14e45484113822617ea54bcce115722aec67a8963196d1d2e627874b152d332e2ef80bd06a906fe61d85551ac106ae0df81aa99930a340c043cf957a0b2c1e74cc5998a2ad2663cd7b070912c61ec84b0998b00ec64a4b0980a62c22661cd11189533061ab8a8e995332a432a4cbf9c4e313a65ec2bb0c6d32ee18e881a997314e442e436186c22f2265bc6830aad32d6104820b05090bae16582ea96472c8c1334ae59c561e546248b371ca61ed47338ae4961b091c58682489967155c69b4cb187a22ba2348c5570e6118962c586248a0b1a44282473f8e7a194439f4caf9bfe3842656ce27189e393a655c81b138d32a66a08abd18aa2ad455b8c6b194a28e4543873b0d1234b261dcd3718752b9657285fc987735045838d4b1875329e6bb834e994b315455a8ab718d628e439b436396961ed45718ed51dc6194c1b144b1857e12c2651c3b906792ba61a28ae90685192e3258654921f1ed4571890f0bf9328676e89d71dbd327e0ef82870a5f14ec16c43ef87de14ba64ec58d090100ae018802a87d70b0c1f584b099370a1c2b8c5930ae1326639e873e992f03a4205858d0a2932561ed833c8503355c1408d58972b08140fb8b95157921d670e88751c3d324e292862b05a9037606e833c9923260c16a4b47968e0aa2647c0030b4d3236169826c991720342a64c898fd20992643c2c905560a92642c5ff05a931ee3788c7a94a329445684c7f82920bb2089c113085d31f61f3892f078531ee2ca8bae98f3170455b4c7782420a1a32cc65906c531d655f81f714012f3e43e8bce98e7256c35a4c71808625fa637c0f112fd31b6139826e98d303ac07a8c5e98cf03ac07a866b146531963fd884c98c71fdc408871c87f72e8c1fd41ab835630c20b3c15302cd31863fb87b88c4b03dc07a85ff0c4a2d4c02142919aae0a446ac4b5b96b6189262fc81b139614fc4058c5d8cf20a2a62dc7f70dc9316633c853e98a70adc1454c43988610ba628c2c105a930c64308b5310c926063fb8980985f21b414540ad87a22b3c1a280ad07992f0640a89570eb7165c5308b848eab05ac29f42db8eaa141205fcc2f0eb602fc16d49f98eb602fc4fc45fd986217f239fcc2f0e7d0cee3ad80bf17820cea303c0bf0eb6181a3c6cc2f0f191436617850c832702fc0c94737817e1d6c39b45a1817e1d6c2d0464f985e1d6c05f8bc10c9d1a1605f86848c9702fc3ad864a950f02fc3ad8a86871702fc3ad838a86db02fc1b640ff817e03fa2abc75b0aad0ed63ad80bf07691d8e3ad876280171d6c0058d2b1a7d139e61884e68a0b30c42824c4f985e38f2626c75b1a51312e3ad8d26989330bc71f45518aa21882623c9570a76216a622c815139523f65318b848e8f1d1c47e4c4387ce0cf2620cab70b82255c460897e82e7052c0b989c6878f0f6c443438f8eb630bc05f838f0e7e30cc1e3436398621d641b14c3f8aaa350261ec29903fa1f841aa40ed806e03b2003c007159d30ee6b18d2d0e612f7e5ef8c39947602145604c378eb602fc342855713760e2a61ac7310e731ce41a74b75947a2dd25f0c28907e60bdc1a1415582aa2f82619c74b1c1130c67948a631e5530be7198c2f1c66220471a4c2f95820ddc71a467d9aa219f2616c2d3052e1be23a6c5c1156d0a063a6828115790a46148828d05111d6e68e81ff1a3d1bd6561845f0fd5081e55e8d431a9e1d6a0ffc207157e1bd40ff8abc985702f41ed83c28a173b4c73b850a98532b8c76a4c27906220cc1434c2381ee03c440d4af387ca2bca426c9d3134906460c8884c836b06d42cfc59f1845149e39d8654807f149c01f8ab8984b0c1c1a243c98e820f22611c5a70512020c1264c2193a62ab213fcd5704fe356260fcd2d0aaa34d45824c1d857a278a5c4c8d71712235260dc46108913066561840d103d305e1438afb0e3930560aa814e982702fc55b8c6b14720db2608c5a704dd2a2654480bf817e2ada5eacd371a962f52607c7bf1c2930366b787891ad91b9637186e5050d302e6038ac29213256448484a69813165c46f4c07831e301622f84489807066c4204c01810e021436a4bff85a61ddc1504b8189b2138c5f68abc9393271c5c089c897fb05740ad899c97f7065c0cf837c97f3206c3348626973f2afc1568abf040a0b921e8c3d1173d2fde70e86191c3d24661a78d611aed194670e879d1c3d025e04b82888a172cc4762436983ee0a92033c39900ce0e8216dcbc10a160da448c82db0ca23a221a7cbc1069d19565e08654870b2f041c2477397821dca18dcbc106350e3e5e0838e878f2f041e34bf59462260a585c5c316152fce51f8a2c97e3115c5614bef87ca2b025f6cabf059e0a725f5c05700b209925f4c2ad10812f9e520887d144d2f9623b852897c72a044458a22929b359433e868912992f8625f824497bf28fc51e824497bb118422b862697b72b0c22f818f088d2bf655f8a0115fa245a5eccd070dae34225ebce1d10ee387a5eac5551ac12f4e230845713352c7608a8b1d0d7d12c62588710971f27045c789c297a3005c008837c979f28ec54f47a38f461ebc56843fb87f62b025e6c00505152f2e54084e3153d2b7616082d305490fee56e83fa97472b044718ba28c1f3b443078ec29793) (ReplayFast.packedGroup 6 0x186a4f1c189180926ae55e84cb02d209924cdcabd099629ca414c7a70dca1ba23f0c1ff03fa1f8442948019a6a2c14653430588be0c121f5c45b07d50b8e39582e318951976331899c85cf1f1c1734535887e2a9a23fc9eb089d105e33b865c871b180c28d41c788ee299419c851a811b071c046838d0612103456582fd156d0e360e3808d08ee113c55b8461156a173c3d68829187630644fe42fd956a173c3d688291876206a046c1c7156a1eb418482fd081a126463c8acb13aa2adc61d881b0c820f9c1e5895910fa023217ecab7038e2ad43d684770a36180c5fd8c79089e11840c483091876306451d82fd01ea03ec3348b1d13350ce60cb828485fb0c2443e840b0a960e341e58a5912b225820e3c30910fa0f6c2c882fd1502306451d81c712ea027424c8425093616cc55688a900e227541e689cf13a22adc28789590bba145423f88e1081626ac5e7898500121d843e184170a6a140a0e3c477089e0bf44a583db0a362fec55b88b7150217742bd833908c2180c0cb8c19147621f41848acb12de29644ea899d15e2071c1e688a9000233e440a8d1b13e6129229ac9e90d6d071e0ae8abd03fa0f6c55b845b08a6164443e83f107da2f244b082e1000612b424385f50fd20ae41e784fd13c61e4c0e38be100f22af455d828503f61a5c0b18475100209b217ec59107b621f41848477156e0bf451d8535013a12642128b348a6b22dc28d844f032e2fec301845308b6118420a866f0bbe25641f883ed0fce296429a8a1916f229f453b8aad133a19b469f815d03fa2f2417089cf095a0fd45678c011a7914d652c8a3b156e21f4184857b159625bc4ea899d1562057429a4d3f957a165c3e389469a7b0ae41264b3591520f0a2c8c04d0fdd14d655e81fd14762adc1ed887d0cde0f0c4ac85df1152000417b8a59153e33e44b08535000614842d38591090e21ac28789850c460b4c3b0811909fa181460e828885fb103459a8451033e065c17e8d309a6710342274d3191521052697c6e70f4e34ae3748b630d652dae2e786e8952f35841c249c78e622a2454b480b93962dac4e343ef957a2984405432d87de0cb2694c0eb0cd6197a390c5970e41349e40d899e9a4b38ac3c64c8199022ada691c5270d12236a68fc4d9026e0c3a68ecab9057a06ba2ccc0e90b3123662cb88d899af1bcc5134cc58dc22f9a5bec8d916fa235a641c53d114532064ab8cf298f707f457f4c698e72335c1a745538bba154a622ce7707c12f6e55f85e109a50da655f82cf06d10ad655f818f05692b6e5428e14919739e41f0418d91ce232a0b3c18d02cd243e59b890e8bcb17942f18adb10462e7e3fb8aa68cbf1b6c3a387188cb7197c32d48ff819a033c2d98bda87272964622438987120e4a232cac31572117c4f88b9f1902320c4ba849b09262aec23b846b08ea31a452c8325102a33540b589cb029a33142328c7b102a296447f4c7b879e31ec68f4c69957a296c6348d1c9a4317846814d1f84da0b4c6204d1d94b6205447fcab712ae165c3e388df081623fc65c4d1b950220cc4188cf899072ae437a8aba99032b0c2388aba973f2b0c55c8abf173e2f6c21184250bc12c1e5838ca68c6f320c31b8c808b7715dc2c785ba9a3303fc3414d179c56313268ace5b0e81344e52583fa99b700ec1ed80ee996312dc042824898f709e41b08cb0989306146764c3d94c220545c741bf9a5a34d439781be91b734b42d08527187e2a1a1b3c8e711b50d865e4836706c1171e2e38c7a8a17142c77048078bbe07fc61e46258c4a2ada3b9c0e101ca201a1dbc773076d0c6e18d83b68eeb1dcc3ba44e786361dd21c4c4e707111e36624878c9927312472a4c4d9892394a19bc33718990bbe1778c4c870b35f41c24c4b9a26312a631ccdb15692f2e4458bca970307fc5c046678cce2afa61dcc93156930b64b88c62980f301c5614b6f97ca2b0a589c0f516252b260ff8ac894e307fc538470183ee2dba258c1ff0e01119623284b097ab177c61642c7926a0b1a0b2c165157521464288ab68ddf1bbc4b9867b10590cd60ae83348e772f5461d46558e761952566c4b7176d202e33d8acc827f320c640880b027d34461b983d707852b3655e85971599343e4ea86771391343673d8e5b1ccd342e18882f48fab1f1c4c241839572060c3ea4b15926e2c52682c9c91396298c31c4d03830a2fa2543ca870ca934063d987a50a05183630687cb0c120fd42404363966e39ec1b14c2f985e338a66ecd610e712f5666e8bd486c30d842d34cff8b4e2c3267dce5b1cc5338e205881b19c60a2a67cc4e3179d33de00285a68c0f0dcc191434f8c0e0d3a044c08915691c9e40d89ca8dbb2af433d86dd0e4d0da655f82ad06d133ce55b859714c2010c3108985103627244e58679101a17fa678c105050d33be2c788de99db2afc1568205054933ae1eb83f7078533a62c685ba89bf164c26f4b5b956e17fc5ad8600921f2d2c7688ec30b36243a18bc3171709339e2ab872e992f03d464b473b8e6e155439d4ce586e62e6a671c80d0ff61c6a627ce29189d337666b8d6099b717fc2de85e6997b320c6408cbd027d33665d7828696b32d640694cd78d12350a667cccf0ca9202e00286368357202c0d589ca99ab274c40589ca904f209c3134cd3859e18e2537c0fb01e203dc53746678f8e)))) (q (q (ReplayFast.packedGroup 6 0x21c1ce4d818d0e391a17bc2f7062535fe1da8ca69afb39e45984d7b858226fc1224aa58dce2a922d4c0030ac102461d885f480ef01dc048858680c32b7c1cc80a30512006403085a88907253c24142d184f60b42541c66d15051cee21f8287093e15aa032c0650e7501ae03582889aef28f46b4c88b153d279623889e495bf2b0456f839a8e772b040358adf0e750b8e3ae8abb19ea33f41714d519a6a081c6a8894c885f2ad42bc892f085d1cee035806507350ed6544875d19fa330c69b83b50e760d3a6a6c41d083622a26a4c30110bd21a655e87c710d134fe3e184e098bb03ac4ea8c5d146d34be55b881b14e614e430f4455958606242358455089133be235844898d3260c37d4c5d828e267a543c5a118d128166a18a8693ff255c2c688de8e8731743a149b78d2a35a2358ca0513fe272a2c4c5890d610f7e1ef89b691b300341bc807d0d890c364a788d883cf341c6848abb061a079a135cabd03fa124c1354a958de62a5266dc3d3152532d63798a22993b29645f142a383fe0a8a639cabf0bc208345f648fd902a23f261fc81512ae216a2abc373172d0d3e544875d19fa330c3418557037e34b42d0834f187e1ce25cfc1ff040a214a5b5c9591181290e2ef80bd09c122ae2d28d2e913728ec44d43fd83361122059c15d016501ce1fe80730bf1226e3e68a248c2710fc3094073983201ca403c1fd1579036621f80d88de305ac187465d8f5a2daa2f4c5cf10310e1e1698d3e86c3045427b435d929e35e2039c07307fa17e21adc7fb184106ce25e81b2869317fc593434789c6289218bcab5057a336a188c50d0f290bd63798bce83c727a458a4073956e01cc55a83110f5a0ff423b8c3b12ae205417a897503c627a44f38a8b0336180c1c387c30f960fd443e88dd14b1078e32e81e285eb01cc4ab8ab50f5a0c4461d887d05ea239c64e43118b822ada17ac47708fe27f20f1ca47081612042c6889a81af114c1ad85e880e701cc55b40ad8026005c677408d8f8e1bc2039c59101ae25d421184250b660df46bd88a9052601cc2d287f7115501ce06b8423084a35ec43c859106fa16cc45480710a1e14544708d4d07e20fb464b894f0bba0f6c03c8cb512ea02341e383eb17822af403980ad08c2114c5218bc9130a1f0c3e582f50cda1e4c17082b9095a0d62056cabd07e20fac2f4835b06920d841f982bb02c2102c4c282d30b0e09b40f184c301590bd62308bdd022a1ebc28140db94be31ca06bc477071a11fc1fe80d710f2177464b89fd1a3625bc5cf89f319f1035e23b838d07fa0234403887d0a36065c51d896f1a9229645558abd07b60d742c8837d1af635dc337831705ea0d1c28783110686035c2d380db0492121c43548078412201c6bb4d7b915235da6bcc985096933be21281c69917058414447e1840a1f82378c6f110a52fe645483c297a70c9c5ec828a96cf1e9c33686be948f19a44ea8626948725d444d4a19948e290c5e9493194c2102c6778ce285af2fe467142c985920b5a452c971173d02ce16080b287fb0ff45bc8b5687fb2a041fe8ab6913b057440e44df88c2113a1feca091436283c50c8b7914fa29dc23b889d156a1eb42e084df1876322c2068499114a0ff44f38b671516212c450899f0336180c3fb8d550fce183416a8523050e19dc4984c8b913a282450d8a0f143211dc227851b08c22fec40f88a5956a1eb42e08c3b07fa13da44ec89d084610944548d76913b023423b851b17f619bc44e835105e9227623b851b032e22a46bb489b89ee28ea32ec89b0cc62ad43d685c118761974313889d0c82206a450c40b19160a2a44dcab50f5a170461d84010a460b54314881b114a2ab4450889b09ad2296452889d09ad35de2c8841487fb0ff44aa8959079535d60b589c89ae7165c55e4d718b82315a27bc81b1346319427b4c8593f60a1a32ecc650cba19a44ea89a28cbb2ad42e08c850516148c3208401113619721acc3590bea0d1218bc66f082a256418b88a8990b2ad43d68c849ad7169c1234c158c3e16bc539405b8b4e016c144461394b2184a5b1c1f9182918763118b630c3935a614281fb182928a63798a289617309c5854d67833611426b0c339050a013424e408d9ac202342fc41e783ce0a226b0c08d16f22d5a6afc2d3059e3552636c50f17512ed61658c6c83cb07941b1c1e3159d07466fe81d11c2e31343bc8e670f1a1e6c1b140b3976a02ca2fcc87d0bf1133e5678bc905720922239c4cf05ba11ca6aec8a91371025604a82429ab725646a9848303bd35563d685c109c1354e4ac894697a72ab44e88a4697772eec5e94d4d91520f6c1e64d498dce2f3a57cc9590901178e2f18af89a8f177436d87c71041326e2008c9a9a8b1b6c3e386aa8673067c19c4d3f82d60c62171c2e31a7b26ec6614d3193ce2b4265dceeb0ca5046629282d5023229a2038c20b00e11ff652587fc98f319a44ea89a097c30fc41e2405b80fe016a472c09d084a34c2455c3db079a082c03c86c50a1e21e428a88e111c6239464b89590526177463c87c30f96291c3318669051622ac5f08927154e1dec6024c79930a206c5568a3a980b27cc1434be18cc6309a455c92d11562f82523c84913d22124523899c9803164c4694be18a062ab259ac0a30b4d2c16366898295e3206c5564a73939e274465d4a658a7a) (q (ReplayFast.packedGroup 6 0x33c06681030b6602345f88aba811b048c485808d12360ac43ec8485021202f455b808d058a033406781030246005c1df8ac316ba205c55a890b164e18ac314881b0b661f844b78aff084e17aa3f0cab512162c9c315862915822b0c2d98abb0336362c4fe47d98212081408145eb93962aec4f888b8890b042406680cf1586040c2d988f515750ac618482fb158216b451d405f90ba0994136805f0f39040e0818aba83670ac40d941038bd6042405e808d058a2b0c45c8b771586246c55b88b912ea244c3ec8a591216066c48d8921172a040c55a8b270c5618a440d8913144628dc242813909e91f6655b82cf157a20544b445eb821202f455a8ab7121602341628b270c5218ac56189f1157611c44b7881b0725135e561840f103d0f861f08e771cf21a1c7238740824704242f585e1054e048a081cab502060acc26b82a48247244c4198c27024613d232ec7ff18f117ae08485e1054e2adc04685d7184d04260468921157e04243f0865d156a2adc4b38109157e24843f0865d156a2adc2f5808d077e246c1dc883311362b0417d87d911362b043f885d70f99259e45482a70bae309a44dc5d711351f8655f86ff0dfa309a3b7cdad1581191e4b78b8682132afc08485eb1062138c4b78c9c81230ea404845eb957e17ac34e808d156e309c2eb86fe8bd72afc561808d1242246c1dc82c5106220cc27186e90cba2aec55a8d99017602dc55b85b30fd6175c61382a70cc622a42f58ac105f610aa2b7c3390a9112164198123184e208c09c853e88572b044df8da8868f28cc40d8a590cd22ab417ec987051508c65308966828b0aec354413b946a2fd2090c4f71581047e6e28ac0811b2aec561808d028a2b0449081211236047c4b787f0823f2b0c04688331062051456082c502762484090808712260efc1dc839905f608c44198913054e309c08f84f4846322a455a85630d4a047c27a41218276048455f86fd184d0236118808d02762afc09086e3184d08c609d8abf011a25d4490891b158608c409d8abf011a1e9c16289210dd21a742b68c2684632ad405d80b70b662dd2046c08d058a246c490813b157e07fc55b87e116c1023641988310c8e2934561815d12ea04ec55f892112360b140468a3f085608c42b783470ede12dc2428423164a2b0443588a900ae2adc2d982fd004a2ab4313830908c2328a046c647149a299c490813b157e2db42d2812117aa0b14429811f05262b0c0ae8087077e242c48d83b916c2366421185b31152009c55a8ab700ee159c5d7808d0f960e641848ab512ea124c030800310362ab44d08a31146a279c3578c6894cf191c09d8abf010e24841df891b0772299c490813b15862afc21188a9156a19742714a6789c619745338ab496c325d452c8a2294cf22a404e8a6707312936323813b157e248448d82c510622b0c5268a3f0ade309c3b786fc949b20cc0438913048a2934071811f09e92936160813b12420b14613857e8edf25d42b18a25156a108c454456f947e25d409087f1144a2b0421188a90ade2ad2323c913054e20cc613811f09e904ee489813b0bc20a9c4198c27023e13d204bc1d51b4e025a09dc08712420efc48d83b916c2000455d8ab7017a2ad4490891b07720b142b785751066309c56181450846066c2078975013a28ec331876f1136191c55e84e3027629545268dc306d2078c1b0846113ce2d0c6484b6195820bec1cc8a3f12de36a452c8a2c969f118455a85730f761564336889f1732206a4d7ca5911b91596560830708f905b62078b4e828b1bd455c8bf1028a2d8408f80cb01c6244c27a41458fd620cc41889211226246c1628145017a2afc27185eb023e15944b78ab7157e01cc51d846117ba28bc27b89a9135e14e4422885c828b28ec37a87eb08c20b1455a856f0aea28443e6814517ba28bc55b8a5b09ee0bf40b64bf197e21faa414cabf0b4a20a22f5c0bd157e138c51d846114221f342998bdd136228ba0b6cabd1b8630ea0a2c57508c2051409d8a3b17ba2094176816d163a0a2c16087ad0bd6043c63a8a9115792d8661386f516c105160a28c769b8b12dc0fe805b958202141cc839d0126028c02d46599dc23c5432c4dc3858231d2678c0f70f251b5e09b8cf08c0b1b5c3024dc192ae2ada6dfc3090731277616782d313ba2ada6dec27503b206026ddc4cb18f5241e7388b19120d36e61f883ca9b6f19a45194db59b462c72436c80910ba21b41a24793956e17fc145858d0c45174e0ae85d30f2536ce3738a3d145536c601f833e814b2b041808a8f014a217a6d7cac1060e2aba6d6c2fb07312a6656083d700f60e62189c2f9062507be14487db03de0bb21d7cac109760ebc54c4dab88be0d026d4cac1096e0dcc1cc43cf957a07f41e74c8b8abe07540238c8a9b4f075402283189b4b05ac18c4b0980ce2c241d04da38cda28f44124da198222af2529ca81111628a65148b9114a5367e3738d9d947a289a6cdcac3032e10942224d999586115c20687ea9b2f28fc66b4b5d96ba0a126cac94b14b22054445893c99af296c66b4c258cda28f44d141bd88ae30920d4c1a9037a21726c9c083161936467718ed515c62d2c6c7ccfb1cf9363651f84b71455362e5618461088d362616a84070df6021c1ef839882db05c40b682ec9b0f23bc47b8ad09b0b1b8452d84429b07) (ReplayFast.packedGroup 6 0x115c699461193d62eea306c6890eae2af4001827f051117f643e88bf158116ee3a3840b0b760a2a2c7c58f11ce237a241cabb03aa2bb40eb42678b2e2984241405d80ba01a413345e7864e314c0f3459d840a27322c0c88b16e515061e289590eb514de143880f182d148656184250fd513964048b8489631aa400185ea87fb2ae40c48d1c877b11844f8844c87731f3451e87dc86bf11ac23a8ace865f10941be430585be0e5a134cabd09b229744a341218a1e165c134410180e60c1455c40cb94b2234a04bca591116252c40a8833176a0404561892715022afc55d819b12de0d7c04b853b156d025e4198bb51116252c0808ac3124e2a0455d8abf033620544518445012e117c55c8abf0a462ad405e8120812f025c55f819b129602f40c182a0812f2ad422f8ab908ae11844b78a7514f629641478ab716ea060c15083bf077203345bb85b3012e117c55c845708c2038406a8a3d1b46319c5a78c62812f025c55b8ab5157e296406580d503fe1c8c15284b105820acc38186fb077a18ac4fe832e812f2d5c5138097010e179c539865c812f28fc31e876f0732028c2f0894500da01bc308809686bf0ff445388a308e20e4c1928537029a129204bc097048d04064868100868f007c1b241f39d8639a43cd8d8f121d069e7278e690f362cdc3da8d910bf9068e6db828a83072adc16982cf1ae6186a090cac316c62ada080c96f176a20cc0808ac3032a2964445828f034627c455d818307fa066c0d388b9180e115c23082d916c22ae401f85230a422ad405e812103e60c242d98499091a0d1c54c41f3956a2e1c61c8bf48307068c55d89f1176a20cc0808ac301aa032c0ca894b01c22afc0c18ab70a76327c3068abd0b0207cc55e803f10662b0c07086b9056e1f8455c852113fa206c2308a4d159508a602e886a830704040c1853b156d068e0d1853b156d068e55d835f157e2ed441981011586065440a894b14b2222c14782d90306216c62188a308be183455c8abd0a4601cc55a859d0a2608a451881a286bf2aec419810115862ed40ca88151296066c0d382d910b6219c621803f06be2dbc230845f06862ae44a58833176a032c40a896f09ca066c55d44e594b2222c14780e106122e540908ab5125e148c56082d915760c0417d85a51146139455b881512d1139655e82cf18e61a5c0b1804715b212120d3c53b156d0406561892d157e252c40a81051066040460388a31575040606a8bb5019624b44a58815157e04140808abf125e2f3c55a80bd05462aea080c1a712de04044198a5911160a3c55d88a307fa22e455b8b7508c22d845ce8ab5126624ac5ea82c1063e03345bb85b316e6288c39184b10e0a1c0c2a083bd065e101c31689d909ca19fa391cab70c6a1f3c391431f853a2fb418f492d90662b0c34f8ab908be2aec0c48105102a252c45184488cbb272c4f6813a8c1b2afc17345818a461f8455c41f3911625bc52c8abf051e252c40a81951066228c55a859d0a2628c411487e11572068e5da883305b214844b78abf102a252c52c888b01c2032c6ca85f311a607cc306893f1282119c2c0833300121f9c56889e713da219c0d1865d0515167656080851b3636a41be82fb050a22a456c859c8d7320544a588a3007e2f3c2fc81ff16361f844318ab9022e0d1c23086b908fe0cfc4ee849309fa18621a3ca3b1296222c1a34183976a20cc16c803f1586065440a894b14b2222c14784571762336c6218ac113da27bc497892d1576060c2f983f50fce2ada1a3c96f1b2a0d1a591cb2304c9310e42d886705b20d7c6d84b6183fe2d825fac2af01dd2f561528a01063f0b4c57a8abc82432e74157869f05b214842fb831f010e021461c8a2502412dce52c8b8716e6288a5dac0d501c2176c55b4baf8b1e13ac46f4ba596622e6668a8e7896eb2adc4ff858d0262188a391c635174a1c8c29f4b63957e2aec0cd8b63157a165c30d82d305412d8e55f8abb03360b3c1504b618936288a122c085048a2f7c25b8a2c96bb02741cc4b259572169435d4237855a08da590cac308e210642264b1b95861f840398ab8950f2fec2a4495f85820a54270400993de257c00449df957611c44ef4a67807e101a526c3090679289656080e901ea102c43e86d4927703dc07a8637156d1d462aa8751157904ae098812b0c391a8e1e983a0866f0cdc68382ef05e2338466f8b211a11062e55d8ab903161a8a306cac1156a0f9449d4329807e0ca2195cab5007a0caa1b0c361157105de0bb860c93cb322c55d49e3950e0d3a4dfcd611575046608c8ab88bcb21e42f2498798862ad21dac4191b750e2e1c583b481b3035406c4967871635fa0e3c1c71585241e07d8d288a6b039429a48d98f5a370a44dc9e51585082e10588d8902f1e9c6bd43fd87fa2b0a056c0ad15851ffe5da8abc85cf0b9c55b47f19aaa2afa3f0c9e315851f765158b8b14491f662088b628c3b187455b47bd8f7a078a326cd2b157d171e43f85c68ae321fc2b845eb920e39ba2c4c3d308c5156e07080e714b2156a00ec01d0032079a00fc023003e079a2b3cabf0dce1ea46954485957a07ec6d0442785a61f1c1324183956a2ae40c187dd0509083655f820d122d0ac651f8a3d18722a8a091ca5b0c9902360468ab90dea2aea084c5670b11040e561851b1636113a046cac30212))) (q (q (ReplayFast.packedGroup 6 0x28ec35c85ac814300ec22f83db014130066a88cc697eb0c2464a4bf391ce27fa5f6c97514c6124c289457d8a0615f25f1cc1b15852f564098c16828b05142f54bc99572148c5344ad995b239ba56ac81515a91f8e4b78aa486f72b041bd87e283b307640ab8cc88f070f5c5fc47798ef21e0c6198e1497772b0c23b851a8d072a243414b919586117c59049078f5215e4525890695cb1efc3c38e150a1a2b925b6ccfd19852d861ed8bf8969f02141248cb117e52d264b78c9c837b0a2c43b81bc82e305240b8853e8a032ad42ff8500936b25c44da4b159296203c4694805900a1fd460b4ad79a9e359254fc6ef1571260e4c18ac28bcf2f642f349838b6622da237cb7708dd249669685550c95243e074890e804f2dec013849c921f03ac637487590ea2b0a466ca3f18720e6243ac4770fc121964ba89f1086e272a3c4c97502d610ec4e24785982a2ada3bec1610ecb2adc30f86230a1e109a1dec15d15ae2e444d0429b93a6275463841bf877a06fc4ee829b0bbe2adc05e8ab512ae1df440a896f14b2362c536865b064a31043bb877f179e2b042ab87850f122a7c43280bd156a06fc55d88b7077a1df452c829b14da196c620877f0eee25bc3c487dd102a2adc4ab8ac30bbe23fc3b2486585161e4c2c68107098e04d44ce8d8d0612129c47c83d307411e2655b80bd156a06fc55d88b7077a1df452c829b14da196c62087c312de0e4c004881512ae28d428187890efa25bc0df829b14da0e4c51a80bd156a0ef452c865b18822adc3e189cf001220544ab858d09d623523c4c28b0c7e32e23c2c77d14b202f455a81bf15760ef414d8a6d0cb631044b78ab70f860e4c4e7851b001220544ab8ac3114614e430a828b0f0a28d427588d48f0b02f455a81bf157622dc1de877d14b20a6c536865b18821ddc4b7877f179e2b0455b8957102a146c56188a30a720a2c6c683d30c2a311c2ab8a9f098e129c15388f90bc20bec1d0477d837e23d455d4765956e14e439c885d0efa1d9408b811d14d11ce655b80f10a72243c42e4131956e1634310813111a90426084828a800f39bc73883a9000e361a088c11110c90d7655b87c70b2e0d7232dc96f19a911be561846f0a3518d62cb894f091d174e4a782308a6725644a78ce489b705740a986ba877b06fc14d84db077a275422289f117220e4a26dc3bd053627740df8352877b06fc14d8abb158611c4222435393aa03d40758a5912de28dc1c9814715860ef451942d1911a300214cc3f70edd0a5e25e8b48852b0be468542718cee196a0dfcac3037e108c21285e083c307843678ab883e739bc1d48e7083a305ac5b641bf958625d414d8299052e177c0df87890efe29dc53e80bd16ee2ad452c8ab712ae260c460827104c627445188b4f13b2289c0b58b6d0c6a186c55e850f119a0b4413741bf96c22b0c4ba89dd1d860a6c14b85df037e074452c888b156e253c56185df157625d45f18a2d0eee1e1437e86ff146a23045bb8815012e002439d84e31a5e2d3c4ca89990fea27144f88c410fc231fa0e8c0bd156906fe05e8b77156a17e45dd81bf0bf22b041e98895079625644488d2d18d603fc3ae82ef1a722adc55a82e31aa2391c2cd8ed11d063c543b187691dd61ddc37984e3157a350c2aa8c1f070a0edc29d8df509b61efc4668e5b1ce207444928c34837f1f7458a8b611a5a1d8c63580ff0eba0bbc69c8769017a2adc55a82e31aa206fc1c283b7146228d456083d3112a0f2c5618b771d062aec4ba829b05320a5c2ef829513061df43b287c7157a350c2aa87310e722a140f984770ba60d4c3f084c7070e14cc55c41f393ba28d45188ab715862ddc00485df052e0a6c4ba80bd156a260c3e188751c8e3c547758e091c2a1de42868e2b189a07cc7278cbf1c2237d46fe4bbb94b225d45c38a23146a28c43bb89828ba70f4c56181b308ee0dac59f87e108922ae423084530a462f242e986ba9307296455b8957102a00244608d2f169e27144f6816b13062db44614b1598d6249455b49cd8aea2732415cd010a0620ac1118b14964b27c46d347238a462c921abc3570e452ed65608085096e1dba5d8c6fd19392dbe55b862f129218825b6c53d13e20c625b4c9a516d226825b0cb610dcd2d8e23b8a8a96c32d8405e8ab48e6f1cdc2aa873896c325d414d85df019e033455b8ac316ee16cc51e8a590fba289c3bf8a7714fa2d8431484e90ab211244f88b4e96c322444ee8ab709f22ddc05e829b0bbe2d8451e87a912ea02745b1846118ce15644e98c4096c711244c389f10ae62d3a5b0c5e1054e0a1c29d88c391862ada5a7cab712ae34bc1c94b4d86022ba2576cda516752b666c38e7093bb03344ee80cf0d2a2b0a226c9f10899059629e816494bf07a4567404b80960d0a526c45708ee11424c3ca67130d03761f280dc93bb0a6c4a0456d8ada175a4e6c62911ce33a24a0cb4d158524fe1848307134924b640a8a5f13de272a492ccf515762ad462a8a39186d05be613894b10b5057e0af816f0e31040e08189250a3517a60cd85e9157d243e2d7861f02360a2a455c309060e219e40d896f133d0a0614085268c1b226444b85a485030a04306475791562afa391c30106851c165b686bc8e072adc4ab82e68df72b0c0cd8b6e8d730c241e3465d8fd61bd44f583608c7b0c245a1462d9586) (ReplayFast.packedGroup 6 0x34643484c9384ee364a648c5e70d2130ce73d8e67143f345c50f8c331c21032e6d0850f01952d4655a85c10c81278623b8d66808b2aec0cd89e1008a2d42625c66d149227a45de472b8e56312c67a86829907165c4464c5d99ea346209ac94b0269313653184cb139530d64ea881b081615dc5a04c01912a2e1a26dc4db029d2ff6673891913c62fbe2aa8436955f0f5c5574bc5956e31ac5e24be5898e2e1a5e2ca390d092efe66189bb01fd2e162638b7296cf1a444dd873086d306141b44b61897e2eda1b3c58d06cd2aae51d887d15552d065608a4b0da92c5656184711b352bb6410851a839b29e43d681cc95af0de45424ab196ce2ae2544c94d040d2a1626581fd183522364ab8b8489ff223456a44379a821a4212fcd8b086e2f8a12ecabf00e21bcc1aa42599a962a5a120ca7d04ba0964120825f09fe1f8a07fc0ff189633d468c4a4d922a32cc61a8cde88cf1d8c23342e39bea0b8a250c00b129a1da410384a0905720ac55a4a2592e62bb2351c6a3158104960928ac0832719d40c94a1f9c5a313250ece2d19251e36716878c8ef32a143bc4a05950a385a3dfc7bf0ef127e63df8e16870b358c1c249e39ac6329a19bc3371a71257e19b8d3a85df0bbc69c494d85de34ea005c2ef00151cbe4fc872e8e6327e4398491593f234da395ca890e551d76544875c81ff03fc395480588c227c42274737900a0a1a1c5c38b0e6d23fe07a8c5c848b25d412241af884a06ba46bc95914991ce607587388a6f309c29b48cd8716278a08cc1191569116622c8ac29113222458a48a59476233237bcbe5158517f644585fc81b31bdc06c487f91fe2b0a3e8c87f178915462a88ab68a6b038429a476d8a7a0b4c30f427192e609c2168c94f05a11d9e2ef895e8e9321ec45246c192de335a35cc96f1b09160e1b8876e89cf1f6433944678ed2119a250ccc70635119e600831a85c70b8c67a833685c7139c2c184670eea0b8c2738ac30e022aea171cd4109420b8a33ac0ff0eb919ce56083f717dd160e55e858315850b8e63580ff05c5119e27384671586160e3808aba89cf35b4273858305c603fc635465d957a350c2aa8ad68bcb2af46a0868915ad16863a489cc8b07002c69d8768894334ec6a7894c88cf350455e800b0ed61da43448d2d1a71104e3608ab887bb20544d74335997e1cf41b2801f0ca90cce2d08a04866327c423884a0848b1024122841285eb2d04641869480e301c455a85c1156d082e009820a848b05341c94071958601c422b8ac300e210343f58aba83230f6c1e2413582222452038cac303222a0412282a7035e01c423087eb157501c60388ac303222a0412282a70bbe2efc56081af12de1e2c50e827114361db440a8a5907b610541e283c30022256464589af1576102c37a8a87022a04d45c74245902a29640c88a1b05ea24f41228a810eda1e2c504896f158601c42ef8bbf15820f6c1e18c7f17a2322c19887f7118a269450f8333022e2aec08e86f514d10cce199885d038e2aea199c10f021629a437a8aba8663077c55b42f583222a042ef895907b60f12122cac308c20644540824515862aec21281971b1509160d787eb157506be211849916c1064656181af08c2064424d87d0832309145e786fd0bca1e043b382f5157a29640d78ac300e2177c1988bcf0dfa179456180710bbe0ccc00081911b160f6c63f4333979e1bf40ef8ab68663197455c424595820dcc2ef83230bba2ada0d7c96f102a2b0c0388a590bbe235c43e8ab105ea2f3c51d8abd03fe1bfc37e87670f0231942f2865d15720af46298bfd118a2ef412283350ce619d42338583024a03a41988ab9000206440d7433183be29e419983310d321ae44ac83dd0789235e46b85dd156d235e56085df177d049643e828b0816289409288d68cbb28ec43e896f102a0f6c63f83c50786256424a8bd1170a24f46458abb1922057432e4c9195760ce4543881d088a2e3c3f781cb0c71322e53683391575179668d85e49547021425b8209154528166918a0499070c1c5794c7f89320f0a038c071002600342ef841480e331fc560887d14b2177c56a850f06fe01c263fcc7f1296320a597cb2f0961320e40a8c7f11160034009837914b2177c469850f00e131fe00680130bbe0fe263bc67b09e91ca6121828d0e512e9e3a28ba698df221c55c4b3b896e1fdc56049b1967619944d889a298d30b4c1678852841f2b0451d87f7041d318e1d983968fab2adc0ef87d498a70c241e34c4f958611c43f04b6590fa2974289453581ce131c29a46b3949626d2349c6b316ca1aaa22cc45903121a4a5ccce470e8a2e62088c11110b5310e4ba84448a132af436d87c70a1115764ac84f5102a131c2ae46038c06112261bcedd13ae3b7a61ac96315751d2e3a58cbe983f004c00683f70645306e25b8c17883212a239eccbf189e30cc39e4bef95820f946d7476f97de1dba514c893145130265308c08964329646cf4a4d8b2e235223ecac100fa11f2382ca3f0966144a360c7050d811c4656181891641076e1d583a503b50f5625e82bf07aa1c420ebc95912a60f2a0eacabb03ae320c0ea4901833629323a7c2bd0ba116e604285b88877118422f8ab90f76240213dc74f04f62af2132c43b04c9036e4f787cb14fe036a60ac4eb103516762ce8abe8e43297439046b99582)) (q (ReplayFast.packedGroup 6 0x30641de899d13aa280c252406b8352000455d81d7157a06bc038895900b20d4c4bd881106e60f4c19182090bc22ad4035835312b22ad4428800903ae2af455d89f10fc218b455c811d0fee2e9c0f18acb10762d4416389370a05047655d89f10fc22ae431689ed001201c44ac8059000204740eb8abd157627c43f08ab911b218b44f6835306e60c8c1e9800900e201644bd8055059a27c4316897b140626a41038aad0206123455042cd859a0e2c1698d5f0b5e187c0d0881b02762f8c49f8da8871701544bd8beb090e124c2a78aa1073a20141c5411d8672322c5f1849b092604744bd813b0c52068c3fa884c823b1d9452c82cc80d7217442d818702f601ac60c8ab512f6000408e849f12b204ac2a7449f9036272c5018aac80d72ae40c4845f0dea1f845c886170936124c03584650602127c15b86290efa0a2224fc81b072501ae55d881110ba0d4c0eb8abd04122ad400081af00e2127c15b862900d61d940b08618893f01644bd881b072506a6560854f12b20384073855d1576306451d87f700b2075c55e835312f6204440d81e31596267c0d48ab9051606245c8814709f50e2e63c8560859b2aec0eb816b06a600041b9832313e21f8455c811d00b228dc095854e840f283c509864c823b2af42b7883702d2132c6af8bea80b3075c6a18abd06a63a0c2cd8abb1c12000407580e901e22f5c08e89f11dd633d40f18ac11c8e0dcc21081af04122ad462a86430eba30643f083d306460f2c7618ab919be2adc63585e112b22f6439585390bfe0e2c6b686010c3a253410384a1198e1954169850f0f0e2b6c6ff850d1a2e384465f8e4f1cd2363c3cd8b4b07222b8c3db8df519322e645988ec51dae3b8c32982cd071214143248ee11da63b442b78059135510864f88d9a84130dcc0008c2c83c727bc4f880010fee30646cd87e115722b2c0d781e3185a12645fd8a6c83c72ad446c8ab500e2212c53b81e2835f2afc0cd8bda823b204408e88110236043442e8208823b0474085811710ba082208ec2091576127c0d78ac106a6075c55e811d1022217429c8ab68413255c55b411d947630640bd818712f62044000883d107221cc437811d0a62118422f89a5157227440fe842100e215ec10487a314fa295435a8761145d0826534883714b20f6c038845f157208244e08bf902d612543b2457b956a236416a453192f6204400085210fd6126c24c8419185a10841258ab6884314c448b424b956a01c400482d50f4a15ea0d7c49f02f6000c0eb8abd06a62aec4bd881100020dcc1e98323156e0f2c29c895910ba21cc4378117023610840d784610a421fac61685e108322ad455f85c510a200242bd82d4835f28ec60c897b0002038407280e7142226940ae81fd06e60f4c1e58959064614c403887b1035e0b043d787b30f56092c55c8ab50142169a0d7c2d50f0606bc0a7442190220d4c24f837307a60f2c4ac8ab70a72217408e88770236045c1918abb030e000c0eb8abd000201ac230845f076a07f421081fd15720f4c02a80cd06f62afc180841302ba19b425b8d6a88430ce42108abd03fa12dc55c8811156e14e442e811d022e21bc439897b01c20394038800908261ce40ae87c3102e15f45348a77146a1dc454e442197b6280421282c10842057435e457b8f6615f2298cabf15fa28040688c5080d70dcc1e983cb12b20c8c55e85210fd62a3c1a08c2d0bc2123424d8493004a2ad455f85b30b8a015402b876515be21ac0b0806a893f0d4c408811112b22e9c56083731735075e0eb80e701c2131a0c5c18b0a621a9a10bc2d30f8e0a720ebcabb093e2afc0cd8a5b12f620446cc85490af6109410b8a6d1b16270455b816b0d9205744de8ac106e60f4c0eb82308af7204424f8abf00020d4c52d85e10c0e2b046418ab6893f296c40887250de601c452d8353157625ec408800106e60f4c3038ab7079600243e38959037e127c19c8197034206240cf8c9d0d562cb455c449f893e2ad461680b7084a322c39c85ef157215ec53b85491016317c4e789d10d451c965608724841310946cc861102ba004c0cb8b150412322c45a472599062ada351c58b0c66154224fcab70f8e01c44bd881105361a8c0388ab70f8e0a6c52d897b102215ec5048d990a922ab44e287f5093d1a8e55c845f114e202c20c8938893f19e463843539022039c070849f06a62af42e98ab686a71fb456083d301ce038424f87f9157600041a9837b06710d4e1a981ff129636543f68ac106e6204441880e701c2127c3b987f9157625ec39a8a5911121c9450681ff01ce038424f85f312963654560837313e229b429487e117c612342498ab90d4631b40d183ad191d31b64358a5918d91cd6088881b0726313460d435394b2222428780e701c2127c2f987ed15820dcc40883d30ff2039439d8abb12f6000439a8a59102220c407380e1093e2aec5048a81194e2afc6cc88f51172066c1a989f102691cd66b4898b076a07f41bd885f0726271419c83b10752322c453816b0e6a124c22d84531911329e55f819b09a6000421285e09947066c55f4c2d87b62fe25d3c87d18592e665d38b98898313042568c1697672adc4a785dd01331f1c5d94095813202520d0c1a11575180655b85c10c0100e655c818908be00e2228c45f08a120662e088191575327605b89b8992b) (ReplayFast.packedGroup 6 0x12ce4548d10890f121c354442b9cde0ec473843e7864e190a19ac10f02160cd408643799bfa0f9a0e8c3c318fa0f6c593415f8a76326a09bce6f1ce205141d883a914bd04ce65981d082132b0c09b8189157219b43d481a11742067c0cb8133158604dc084815f06ee0de40848ac3026e24742f443798646177c2a28a1a826728f41bc83d307ee2eb455b86150a7613b4263887d102a09c4253856110be04cc455437996ae2b02099c1330c8909b654085e8843332cc6734175875a079a0afc109158221f2084cac3026e067c0cb810906f20f4c5d68ab70c2a13b2084c26d158604dc0c48ab90cda1ea40d08ba1163e0b4c5608579149610145d1865f183204240ba8857077e13b2084cac114962e8c2bc8ab90cda2b0c3d4844f08fe086455889fb0d6625cc411815f14f204221dfc50f04d509b6561813703122ae43d481a11742067c0cb8b1f05a61064227847f151a2ac41368ab70f8e2b5c55e426d8cda2b042598579149617b4202815f174616ec403899a826f2b0c169853d077e2b0c60c833d0a0a09b43f086f5065227c440a838708560e0428f83d30c0e2eb455b81bf0c2a14ec4cb8a1b09ea04dc2b3451f958609b437a8c19067a1f84194838708562b0443e43bf947a25bc52c83bf0fba367c2218ac10ef608cc53b889507a60f2c55b89590f861f1c30a8abd093a14e424fc53d102a14ec25384c7144a27c41c989cf182910ae21583d306e62adc5d6861509d910ae4f88ac102ea15e45258465061210ac5a043878a722ada136cab90a0a0e1c1c0826d07a6181c5d68ab70bbe06fc30a853b14361a9427a4387870e0cf455c8ac30a3e14c40ba83d306e62adc5d6861509d909b6560887c82eb25d440a866d05a61ea456085791496100c32f8719080a2af40ba817303fa0a2c24f840b025224d449b8b7d14c608e413685031ae914c629c8ab68a3f0cf455c866d18322b0c3d487eb1b1611e428f897312e229e427d88c70b262ada28fc81504320f4c1b98bad14b20c0a10cc66d158215e45258bdd148e13dc38c89cf1772102c0ba8129126a24dc5be821909010e1e55c853d13e20e1c125851f156e14ec263451f90ae2adc30a84ec8a0b35dc54044fb9572169464244b39582127c2bc8a4b02bd127e6898ac0890f1b3456c4303927a1c9a12ccd3504b10436086830288f3043c08586bc88572c4c205442188ee2c6a19ac7150d8d069e7238dfd1c220f9c0d3874b066a0c9c32a43e7940a287a1efcac317f210443f543bf94b22f9a1decac316f6226a0d3ce47034d0e6e5618a3d0ab21faa1c5c07d06710d4e399872d171d0d1e6fe8b4b140a30ca19ecac30832147a194c9750de90c0e0858406859b25bc6d942c78a0a3bac324424b92e620b2114cac1060e12cc1cc42139ade06fc6b6420f8e62149c6fa8c99068e0e3a0e6c0d501c20732104c96f1555081e20c8caa83c72af46a18555199d075e2aa880083a3352c0d7c5551231062e6968bfc830f2e64598417f810a240a0bdc3a115a60e6c55a808707ce1ea42fd4171877e3a0a034c0690451051e58b81e6824b37f44fc411d83122c0a072caaf158101ae2ef83c280b3255c1184025956e04740a38125081a109420c849901ca0024038802500b20d4c4bd881100020384073887d14762e9c4de8c65134a23141458c2d139e2ad42ff857502e231fc1e585e112b201ac41e884f058e20ac680824b0f861384356818b065105c61ef83d30b59051e0928419093201640eb8abd06a62aec4bd881102e22b0443e8a5902f604942068171158228ec4bd80250832296447f800106a61264212887d185a2ad45d380e5001201c402c81d715762564035883d109e051c66a81bf051631f4107417b87960f7c107881b03c6272a0b8c125081a1264012805906a62aec0b8811d14760f4c1e5895900d6213c0c34171804a14d20a3ca3b08c22af44bd881101c2039c0bf88ff19aa272c33f828b0bfe273c4c48681058e14c4181832914321abc3f34125804a01640eb8abd157625ec40887eb08c2115c22f8ab918f2047451d89fd06b6049463d8a630b1a2232092ca5902490476012835315820dcc1e9811d0795039601281d7157a0d4c55d800101c203940738abf035e066c1088425029e05746c587eb08ae28445608373023a0f4c1e5402586a62aec408830902f61fdc560837307a60c8c01287f715820f4c1848abb0002051c1bd8338828f0d4c3fb8ac106e60f4c1e5806b0a7a25643fa830900b2075c55e8abb12f6038407381d105a60b3c55f80710856138441b84f514b2163440d8a3705160e4c15d814702e227c453684790fc22f8c2468b090d7a00fc1a141d186a61fdc560837307a60f2c035817d00b2075c52c81d0804b2ae40c4845f114e0cf46188025040e12342d980551541081e0eb8abd00020d4c3fb8ac106e60c8c1e9830908be0cf401287df15d20f2c4ac817d10222cec254806714c624f43ce41d18a7a2af424e8ac106e60f4c1e5895912f6204449e881b146e07441c9411d8a6a2aec02c8959023a01ac4278c19030d06a66ff8656830f25ec07080e709ea163440d8aad134a0e4c55c84610e21047603581d712b2016455e897b1022280c505871d109e0ed44e089cb029a1292035c95900b2075c55e8abb12f620440358425032e084c0a7842102ba216c0c3817b1b16))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac666401b81ee03ec66640198032006c5fb410b865a2b0c0c483e5156e1b9c0d0819b15721e9c3268a1517162ad443e8ac111160f5c042810b032e2254191866f17f2290c4ac82fb0c2a0e7c29d881509ea235420b856087cb03f4226432d893e139455c87a701fa116444888930b4a21f45608ab5112a0cb41f28ac30a7a12741698a430645127e2728ab90f4e03f422c8891112616940858ab507ca2adc5c582cd14ee29f45a9896f1122224c2d287a710fa2b0444a86e718560c8c2ef8a430fce0b4c30a849e89cb2ad407e845907ca2adc43e8ac1112a14ec26382a715860f1c37a809d0f05116607e844d92de2c821f2c6e716910ee66fa8378865b0cb455c8abd156e1f1c07e8a3d0dce2ad429c853b16a621a452e859707ca233c1dc828b010a202424784e5094e225450a8561036e07142788aac865b2af455b87c7147a1b9c29c853b16a611344348a5d0b2e233c1458809091e129c50a84c7036e07143328543065a267a226cab70a762af407e83b98dce28a41dc43e58dce2d5c560432d958611c42048458821f296c16640fd81fa07f40878ab7157a1f1c56180fd03fe2ad41968197033e20842ef8414865b2adc1968509157a03f429c8ac31036126c51e896f14b6317c2ac844c865b2af455b80fd021e1f1c56181ff156a15240cb819f1042177c20a415f9a7a1caa087cab701fa07fc29c853b02be2ae455e87c70bba1bbc087432b979a079a0afcab70a72142440d8ac3157a351c22f832a81fb2ad429e832d149603f45618c190fde0f9455c866d156e14ec2b8882302be11843f58521065e108c616415f902a15c45a9853b0a721acc52384f70dca057c2d2840b0b1a26c446a43e595861bd447283c686fb0f6c1be8bf881fb03f429c8ab681fb0cb456187ed156e14ec37280fd12ea106443c815f192e1994201828b0cee343c12589f10fc22ae207ec32d0fda2adc29d86e516a603f455e88790dea2ae43d3857102be208c2d28661082e102c28a83350c2a161a07ec32d17820f94561832d0fda16ec55c87a710f2178c4a585a50b1203f44ba8a8d0fd516ee1968ac308be062443c8a61102a252c2c7881b04cd162640a8a610b1e206c62f853f108e19e449843e595860cf40c48ab90cda1e9c0d0841908e2351c07e847f0d75026604c8ab6865b2b0c560857d06e60cb455c866d156a0f9429e87ef064602dc2d98a3d18321fac308830902fd133600f813e8877206c13341a799be1cac55c8df5122a069a196cac1156a2b0c2be83730b121bd2195cabd102a2984133c43b0fd5043e57d859714c2099c31a84cd0e8e1d0a085c10f021629a207ec0fd065a0caa228c471083211422d5c2f51a95165626184a88b13108c212878289ff29842ca84fe899b2bec2664587859e1a4a228c18908a115ee31986208ad315a42e08ab68ad3152c02185690dcd15d655c8cdf064e32522b4cac30a63208419e452994b22f9a27dc96f098e2c820e9c53d02d6074a266c569050d120639e8e4e87f333f45df43878f16156c2d241d18a7a05ac2c3410584220aa2021c04315820414094c6e716ad04160218ac1020a2f0455b410580862b040828571156d041608285c1156d041655e80431582306452581050dc62adc29d853902be208c20083870fee2ae461a8aac820b04a40218ac11832152c3d486ab020a208c55b853907f22ae43f0838713e2326c36b8d0f14de3102094cac3008630642be82cf033606fc55b853b0a72120455c812907f20742094cac115720fe40944481837e340a0e8cac10f522ae45d085750fee21ec61a89710b7504a640a8a4b0af21ea455c866d0e321204094897512e225cc6c584fa82530d6c0b9840b051604bc09485ab03a20f141c08af889032ae4336853d13e2213c5f18a250e9213ea1fcc82315821a742d285bb08021fdc61a41339a8604cc55e43358902133431c42f5922a26ec6594067951212846638ae48087010c55b84f8808715f403385310086172c21f85df14b60c8c1bb8d9e808725bc561854b00ce1b6c410857d0a62296c1e987a90086019c2988a5b1586152c36d88210afa20543d4881f08ae14a44538865048a270433d857b0822205452d86db13ba0c8c3af8c1f07f20ddc5cb82f50b12335c252878f066915ee3558105098e367a021cd9f112a0f0c5d681bf00861aaa298cac300ce1b6c1e9857d0a961ea41b98c1906460f2c2ef8959104206fc355804385360414411804314c233cc29f89f10cf21b5c5f1857b12fd0e6e3a3853080cf15f4033839b0bbe172c191843f06ee29646cf439b9586152c373882112de205452c8ab712ae14e44608a3d10360e6c2ac843b90ca1122033c6e715862af460c857d156e14ec1b985390646177c1e983cb12b2152c460881b102a06fc3d486ab00ce10ea2ddca4b0fee2ab221dc0250dae1462033c875157219b456184770842152c3d4853d10421aac5b184490abe1694621847900cd014e0df86068097014c0254067903615644d08a3f06121fd4033828b057607841f9843b007e0d0a210c42115850aa616781bf055116be3fc837a8afb1b9c5408d768af71fd45b4454b82121b9a1c3c329149621ec3fb854b16260e1c20545758dc6057c55b41a78aba069a11cc23914a115766a581ae8a6b391c68b45318c8a0a2a28fccbf143914165b48a3f1b7d) (q (ReplayFast.packedGroup 6 0x2b0a0b7c3710fc904be0e68ab482571a4c55f412996462af2087c369157d042e4fa8ac28213036c39740fd8342310a071c45d07a9036607180d881bb068442a40db8e562452052c37515310276195896680f71024238855c80f3255c47e406b94f2127a018c0311585019e0c98cc280bf1aa436584868063019c07e805f006201cc43a8ab880bf10343738b568063019c01886e716ad00f63d08d3e80632adc0338a4b01fa25d4211842508321484018818918a62c4c01e80fd12ea106403380310a422adc4ab887918a6062440a8a4b07b600ec22f87e1067e229c451885d12161b0c43b818d1a4d00f640a895707b600ec22f8bf9067e229c440885d06ce01aa018c0fd083220542908423084a22a455b895700ce15c4525897515721e9c33683db00be2ae433687a701fa106440a8521156e255c0338571149625d443c87ed0bba169403d8ab700ce15c407e84190fda16942ee887907b619b43d38521084610944548957149625d4087846113ce27a401885a5156e177440a86e30dca05bc61389f302fe0b6401e8aac806304bc018837f042a01e455b86c50a1e18740bb861a8063205421189750b660ce41478031114e0a1c19f885d082e01aa03dc627022a0d840bf812f0dc605ba02fcbf906fa15044408bfb0922125c3f7803106ce01ec2308be3067e229c0e581c900bd01ee35985a506c101ae43b8c2e807b00f45fa406781fa25d456083d700d6019c23b807b158203f42118425096615f203dc44d0dce28f42be8893112222542fe87dd0cde02dc6a68a7d14ee14843f0895912ea2ae42d2807b08c22d8c19c809d06960d1203dcab90cda1e9c55b8c250b0e273c4e8858d0c661872035cac107ae03f42068429081e11342be889507bd019e0338189102a2adc4ab8ac1078e00ec22f8c4f1b56229c290885d0d8621dc51e88ab0b1a04ac253406795820f5c07e8067081a103c208844d115215f444a83c280cf2ae456080fd156e019c29e810b0a421fbc2a5841b083a172c6ae406785c637d47618c6b19be03fc55c866d0f4e2adc4ab8e090b362b041eb8e4701fa25d433a810f00f63c542268a3d0afa3bac4498891112a3a0c2d2899100d60f0c6b687031a9a33d46a18a891da2331c3df850d01b631ac66f80ff01fa01ec2be8ac107ae113444a83c31a9a3b4455c8ab700d61b9c4c88cf51dd61c0c6b686751512331c2cd8e831e2a3b0c72382e31bea1efc2868d43016e224444985a50fce25d451e87dd14ee0024336881512ae043c23089e7014a2b6406e8067107604241c94067958226446b68e831bea38247238e1f1cb6019a06ec4611dd63b0c7048ac112ea228c2368be30c760ce465e809d034e037462b40db9b46319c08a86370f26315c0d3407b957219b43d38815156e255c56083d701fa25d40878423084a10641b98c2d115201ac06d807b047220cc28b891b121620c43728c69025216240fa8a3f148a292418589ed156e255c4d6817f0cc20c741148286861714144d080870612175c5698c2710521694138824b042204542b0833483eb27b455b8957158202145de89a30d6e0c244e88785135a05fc1cf87c30c020c740fa423980f62adc560837301fa0f5c0358ab912ae25d4094846c8453164c31141f59b0e1b420bfc815156e255c4d48b75103504a6560812918960c240bf41298cda2b0408480850a09042655b895713aa17bc3d8407b956e2b041eb837300d603f42118425115230b420c8ab90cda20544ab8975021e11844f389e900f620cc28b88310dca151463488a710ba0424018834110e217b42fd821110a50426418841908462adc4ab89750b661f7c14985fb184e169413885ee80f72adc06d806b102a255c56088a308da2f8c0cf83390fbe01ec185850f0c3a2c3c0fa87c30f3e2b4411c830911aa23dc1cf406b8bba01aa07ec6f5021204a4373810914962adc4ab8ab90f4e19b407e812f0ad2306455c866d0f4e15c452589b50b4a0d844b7412f956e15dc2c68719025e1872084c6f515822adc55c87a70cda15a411486e7147a207c2268b4912de224c44888950fba268c41285a5064619bc53e8a77139e274458e8a4312b218cc2c6861d0212042a114cac107b60dcc51e8ab90ad219b41148bbd061205fa114cac106e60f6c04282288ad311843f5410f957a18845608569157a043c07e8dc10c1a1c0c2ef86068ad32af43168abd156e165c2b4881512ae10d43228abd156e165c40a8957086a1b6c3e3856908e224442ef8d4d15d9191629087030bbe0c8a316cac10c432f0455b461f92ea146a2b4c91d157a205430f40fd8ad203f230fc5d3156d18662ee87c710a5120e2c28482889727ac22545058a0a268a30ac0fb0289083e193820e8c1b2adc2ee82e68c0308e44ec45fb956e17743818abd102a252c4f489e70f6217b46828b0e8bdf2adc0fa863f0b1a18722f6cab70f861ec411c89ca8bd30f4c5a645e39b6a15622e5c7a70dce2a04190860d0fe516ee1838af28b1321745c188608b0f045457b455d88ae359a290c043021514266fa896489e32f8c4d0449d9922149a17ac53d0939009e5f5802682bf1d7467e815f0d0a0bd42ae44e59496319440d8826893f0a1c2d28aee86570c9c5ec832a88b337fc708874a87cb03ec64c432d8036008c65e427b9ab209ec6ab4023804600845fb40fb81d2) (ReplayFast.packedGroup 6 0x116670484588b3339145608b330b32125e70484968bc72ae4227810308fe178a140c02300360a02108cabd04220b3c4d54799956a1eec61d441f899631ec3038711083d1e5e6fa873c8f2b37d43ac478d9bea12023bace4719591dae00c81ec8b1706840cd858a8b57019c2d5442d8d362df21f1ce5b0ed50cee3ae8067129a036c6638379123e0b6c7378e71163232b447c832b11b606a204ec75d00ce253400580db0eea331c3df83110a1a39bc7388b1906f223e404e42bf91d62caa141c8cd066637fc19d426184c20a0c216429787c60afc14b458b957e2a042c5418d801a06321b1c75d06c62aea1fccabb0cea0fe23c3cee51975081e77182068f0b3b8c65d47819d8e3b4a3becdff1409085677582148ea73bac3a942d99a4a0b623b5c78d05b1143628682d88ed334943ca47638f1a1e5233ec78d0f2d036e06d867c8ec332cc33e473d8e7a28723acc73d1ca11d4665f8e508dd30b0415786e88e5b1cb455d43e587ca2ada003c42b000d10a62148ab688df11bc56146278c4e2aea30cc619157d1d365b38aba8d0b0dcc60045fd8bfa2ada084c06719ea1a14526810915751d2e1db83688e8f331c23383688213339c4dd81088e8728c45278a2e8d5b1ab45a547399586108465146cb8d962ad21fdcac1156a24bc43c85cf02260fea39ac54b15751cce5608a4b11062602200c4010b5b29e466c412f956a2b042bc85ad025e316a397ca31149e28b2035cc2700d5051e62a8cdf0d06350c69681468c0b2ae429286048e5b2af40fb82cf02d21c92107ce09041d1c9e0c481bf17d11c960028da114b2143c247442d885a24ac49347218e9a2ad2204cac30812207a38ec89112ee144a38aca170dda1bac5e187f70a6d083e10785048e23033460f418b9a5a2aec62a875d19ea0d8c69a8c6b0a8a062a371c6e11b39089e59588ed17a50896113822507311b6e4188c60862b0bec18a46d1912a222c19146cb8a4622f2033c06715751b26300828a8ccf2aec3ae8cf506c629346b78667160d140629285008d8f29843214447914e091422341ed9cb607b213fc27f12311b0e55c8abb12c633d46708d6f021e32a235ec96f16a91aae55f85c10d551ae662a8ab5156e31ac51c87308317062c4b1836c8d6f2b0c20c854715751ad64c782668d5f18ac54846ad828a247a355c4f90d4a1d5c559897b170919260b086488d4f28ec5b246a394b225bc51d887d0a251a565bd88f4862b0dc418a4693957a224468f84c68d03170c55b467f947a1ae2300c601156d199e6b78967021e337a332c963157119865998d810c9d197e29c8764833306dc0cc854c8cb3033c066898282872af43708a5b16b2050a32bc5c5042d165616d8b4a895712ac2ca46538b8a170448b464f8e8a2e920edc1db10bd0b6e67d82da8c93055c6de4645961a0e7459a839883db31140f688ca830b0ab43224105855a06140824645837e300a321c9d518b118ee55b894f118118ce33c8abb18ea2af2316c97509ed175e52b85d6893f315455a8c12828f149c0a38005093d189e62a8c6b0a8a2d9a311cab50b821eb461d4621881e250230ecc87157d186e55f82cf0349185640f84091585184e457871c86c3255c448836088fb2b04183847c8c231bfc4498a22828f34b455e8d430aaa051a1f3cc5507cd18363908abc87cf0db458b8d2d19be1cac69a8ab917fa0f9c07b832a893f337c62a8ab50aea127a1f3cd2d18aa337c3958d3515722ad41b683e717f9051e0a385268bfb17042fe46018c5632da2fec7c70c4917ee29d861a8bdf138c30945778eba34b41778cdf0e56354469a8ab90aee2a5c1958b1702110c364458a5d061917b63ae8cf506c50db66968cdf0e5634d455c810906da246452b8d2d17fa24642ebc7510655172e00c86148b171bcc333458983ce078a2bbcd2d0aed15ee6248abe8aef339c1c2456f881a24022b4c87d170d11f61e9847c8abb0b0461d451798aa2ad455b8c6b0a2d151662a8bc5156909ee7048cc7181e0ee468b891904f60d921c2ca9717de0e1222cc4591c9d15064428b0a834b2afc0d280cf054114864b783028a2f28e41c7450b83c6326208dc11b080d14166fa838e89b7166c185449f8c861cc20f6c1ed02890b9655f82ad05c9125e5998d7d16321cfc3a0447d95820dd423e44918032051209acc270269121e13d8b2e88db3b8c7628ed306161962132c43904c911ae0fa838888bb341c68481f103ce07ac1d2442992a6170c638441d9586114c67743e593a2273c1f28d2e86c70d8c39543e58b1615ea1efc7c50f9e2b420a3c691028e2d9a1eacca1028a142a048ce6f012239c21ddc5db18090ec60cd833c875711ac6b343a5874a0eac56741ed87ca1d0209bc5eb03da04da02cc81500b10d8e4dd8b6c826f04dc001836280cf03fc4dd806682570b4c09543a992ae257427a439f8d2a207a1c3c40112510df60fa838885c73b1417143699bea1efa058c3b101610d8e7378e710bd60ec41d4836286c3203c4b440bf8c9e39e405f433f9cee0eea18ecb3d0f6d0c2e57187b685c72b8c76b42db9cd239f216cce670f3108e63b1876a8017002c3b442298ec61da210acf150f91081e78a875883eb3c5416d41cd83f2136a0e5c781070d07264ba8206834f2f5414341938ade2b0a0c6c013193905fe22b8610807b00f455f4177950e))) (q (q (ReplayFast.packedGroup 6 0xec42b78b63040a1a0404e821314b22ad455c87bb156e1a0407a858d1162241456a40f595862aec1678ab5157200f4056819b08ee112445b8423156e0ec42b78b63040a1a0404e881b0ab22da45248a4501ea0a2c09e8ab715722ad43c7877f14fe2ac40218b051185084e55e86d5042624344584213956a2af42e48a610b2e253c561819b0d02206c2ac8b690e1e1c5c38980d30dba2eac14582a5101a1fd40db828718122414159413d9586066c5ed40f5800a20340db87891712369c2878597182102764ba88b7157500f601e8875157500f601e8abf01ea25bc04e8b73156a2adc52c8895147a15a4560858117360c8c06883d314561c2c384870d0dd6224455c879b043218a444f88ab13d60d2c1a2409d813a21d455d409d958600f455f8213156e1c1c0d983d3156a28e46358e8301ea28f42cd896f1d8635bc72d8c550eba2ae466f866d0e56253460980db198e2aec67a819b08ee10745b1844918ce26746d183090bfe153c43e83770da2391c1128db910be11bc30e8091074a3b446fa85e7013a199c09e454f956a1eec1e98a3d12de296456186e3144e2af40ff86eb0e1a29c4329879b047a08fc10c879f0a9e15841cb44dd9da21f3a109c0f5147a25bc01e8abf14b22b0c55a888b0d7a19fc53d8a7503fe1bac38687090e162af455b8abb0b86253c3d1819b08ee2ae42248be30432156463384dd09d2204c3cd40f5807a2afc37d8aba807b396c52c8ac318aa2ad43d486e70f8a00f455d8ac308421bdc26b847d067100f676186bd089a1a8c1668a3d0e3a3a0c1bb88931c8e29f453b872107a62e6c1e18959037e084c55b8c6b14722aec67a84770fc2151455c8cdf0ec216943368df5198e00f4270809d0a961f1c59b8abd1a86045c1bc80e90b0e27ac4f38ad9123e2d2c18e8b331cc6120432a8bd9069622ac1a240e9956a03d407447c59582108455d449d957e1bec087849c8e0f2b04383842115751c1e55a8ac10af221f452c8ac3157e2aec0cd84770e0e29644b78cc48e0f2af40fb86fb0f8a043c3298be30e121c1c3858ab90432273457b449d893a2ae2403c2bf157e00c455d4805995e2006345851e8fef1a2c3b44753857e2afc0188aba858f1d4c16383888fe732bc3f7c68b19591f564ac8ab70b2e1f521aecab70bba0d7226ec4a505fa269a229c88b08a511a64a184dc8887289c2218453912a244215fc2bf157506ee0dd8ac28883110425585f4889f2b0c2298469089d1f960558ace8f9f303c4b2873f9cb6147c3a883e30f9d165658b893b0e7d0e9e2cb8a5d12510d1e32584808153166c3c2408181020e9c0544207835212041f18595040d04f61a38206815304f40544281995a0a0424042bf95860afc3808abc8f9f2d2c103cb37040d0afe55b82bf17822b023e4c097087d13366358cdf1a3215d426647c59586066c23b861f1b391cf60d4873c857f0afc3808ac2857f0afc05e8abd156e165c40a8957086a0c8a3a6c56111ad0afe55b8abd0b2e222c52d8ad4844f0afc11344cd98d62adc34884cd0e991af651e86bc8f6f297437146ad981e0ee44b2850d0f622cdc00c80fb0d5a081a3d9c87d135d1ec61f187b0804f2af456181690872009a3d8cb37195a165410347ab812e28f44c986bd0dd61cea208c3d31586255c22b881514b2066c40f84d704ce229c22384110bc21b442a684a5127a071429c81bd10b91c5621a832288d7382422c8caf05b60f8c23546d5956a010c17346af956a010c3814479956e11e435746418b36081a235cb3708d514a604b887d1482191c38a86bc837710344a0414d958221f45208a591586066c55a8579102a2fcc3208ac3033627dc561845f14b22b0443e881517e6255c5208ab50af225bc3d282670a52331419281ff14e22af40a6865305820434205828b03761b52320c96f157214a466285130f7607fc55e8653122e086406780cd073e27f440d8d8b0c4321945f1439f873e2b0a201c6590842134a0bfc66d14962b0c3fd840302fe1faa185cac30fb22afc0cd8620830b0614087420798520c2c103462d9c122b6c3b1449d956a170c5618a3b125e190431688d918750a46656802300360a4424e46218c361884639446b8f6a11aa310c621158517362868e63123e2cdc5998c45063b0b8c18e446b842a2d2c3d5838886fb2ad449785cc840f1e14103846a863b166c18e427b998e09ea0b6c16d15850c7618e837c8f5f166c3c247ab84fe07d208dce4508b2398c08d437d842a1e141be446d99a23b0c2cd846c8f4f166c77047a59586117c0c488a6872b0e541808cfe8f470b3c1a681bf1a0518b6561819b16c618b445b47a1969609fe614878484f70ee413f827a84332ad429282188eeb2b0c0128bc28b5b0d8c4af443789c616b21d5cac308a60eaa10cc62b080d06be10c81af086e278a148c02300320a422c7c87d0b1e24a22ccce5b0b311d4648f82db0d0e1dd22ccc75105b6398c1f0411b9c8a1662074c0e919e1045e6a1815f15790436086885d022e046a17ec93d05f917362e686ca8ec738243b18df512c91e5e7048caf0f2d1d863ae8067129a1d844dd80da86a70d4c640479f94b22ad43cc88a10c522ad42bc87990816153c3cd479d94b221f43cc89608f372ad43dd84f90b7a2d141434481835212021a4cab50b860d2233ec6870cf916662cc80f5092d) (ReplayFast.packedGroup 6 0x10c0af8cc700d61de41dc8adb1bea25941f18b370f6a08541c481f50f0a30a45a582db00a632b422f818901f610ea02bcabb158601942288ab9106e106402b8ac1156a1ea460c87eb08c2292c4b7866d023227ec4d184f70d6626cc372852b0fa20a1a032c065156a010c03583290f4a00f455a8057158215e43d48815156e255c086881b072501ae55b895701d1019655a805715822ae40bf8043156e255c31180e9051619b455a8a590dce28dc0a580f280af2aec561805506e60f4c5d68607037e2ad43d48057083211c44b786e708a202b455c80e90cda20dc23f81150d7628f440d803f1526268a02bccf5007a2b0c1b983d3175a205455a80430daa03a402b845f03121e94194885d0c2e1bd42118a5904ce2704421881b02d60b4c43b88451b5617a428780330909015e02b80550c0e06fc55b8ab9007a2b0c55a802509f2286c3ab405786e60f4c5d686d514b22ae455a804301d23b4455b88151832015c2b886231036019445688dc80cb292c56180890d96208c2ac863d1559015e02a8c191d862b0c52c8ab90cda181c0df8d6d18aa2ad455b8a3918d615143b08cc7007a382408b8adb1a860dcc1e98bad10a2166c3ae8067129a002c3a587a91d06391c1dc802512de2a9412084f90b4a29dc6fa896500a60f8c16d8b3716961ed461485870f0a279c1638ad91dc225445998e5b1cc501560328057158214a455d8ac300aa2afc1d88ac31576015455f819b156a01ac3d2832919da0b4c1678c81157901ae02a805715822ad42bc8879125e16c44738ab90f760df4089881b081603f402b8abb15862afc0cd82051582292c63a82cf045e01ac4b740fd957a172441186c680d7205456186c70ab2229c04e405580ae2b0455a857910f224bc2d88a4b0e661ff455d894b158620543d483fb0cd6241c4ea8abd01a607f41be812f0e3210140a58055049601ac0c1840103360ec428788d1138609bc3c48a6c80d72ad402b8ac10af21ea452583fb0cd624bc43c8abb0ffa034c0978405120e2af40fe806b106e04ac4cd406b956a015c5608a4b125e21e40978abb008601ac2b68ab680d7015c5608a4b156a1ea42bc83fb0e6621e449785a500d604bc13840d3957211943f0405780ca015c5618abb01fa015c5618abb007a2ad401280970eea049c15680d3040a15ec50082d3156e2af418784f90911049e2be8abe81fb15f455f82ad18ea19fc55e40d380ae041455e8224815b015455f405780ae019655a85c3156d015e02b80ad1586019455d819b1586115c52c88150d7a1bb43d58266815b00f40328097111629642be8d6f19be33d43418abb00ae1d74395894d00162ae44a588151c122b0c761859b0d7a19fc294896f03fe2f0c55e8a8910621fe4401891718ea0b3c6638df507a608f4117823f0e960e5c1cc893d15aa17cc1d9817117a6143c328813307fe1372032c0571576019455a892f0af22ae43dd8113085e02b443c881511ce049c26a40ad95722b0c336819b102a206c52c896f17ba099a04ec9c9189a2f1a032c09d00ae2aec56183b10afa31d411e80651586066c1028c75045e0b3c1d8894b111625bc276850f04de09ac0b5844513e20c9204ecabd129620544458231156d019653084b71296205455a8ab70c02165c02c8b89111e25bc56f86c70ac1015e55f857c80ab2b0c55a854b0a62010a029c03d1c12259466f8ab9195a0a04011801b0bce329201ecabb10ea2aec01e8ab500a61714340860700ae2b02029cabb00ae00f40298abf15762b0402a8ac115862aec23b803d00a62afc0cd856f15722a2c3368ab50f762adc4a78065056e15cc31d8629116203a41698a67032a24cc495853d06ae022c27781ef07e603f4575830905f62da410d89cf07be2af434b813c80cb2adc4a78ab515862aec23b803d00a62afc0cd8ab9151619b43dd88b7015a11244ba842300ca1c5c2ac881b08f204f455e4065957600f45618053157e22dc4ba8ab7129e11dc0cd856f15722a2c55a87bb0432206c5b48065007a2b0c0298abf1576066c05688b708462f6a032c053157e2b0c55d819b08ee112445b8975103615643878abd14c2165c069828b101a06dc46a40558cb2181a029cac3157611dc3f08ab900aa014c34f8a590fc61a742634053807a2aec2be8ab508422b040298055156e159a02ac05510ea2aea02ac05515822aec02bcab515721eec01e8ac31b3211dc210873908922f8c55f84450cda1acc32c8403156e25d4102829d157a2f741698a610b42165c40d871f0a4a1e6426885bc80ab027401e8607067a027401e8ce512b22ad430385c500aa03a439a8b6a80ab2ad401e8ac3013a181c2e28ab90cda1eec02a81a1106e06ec55d804316c6084c57b4055807a027430381bf156a2adc2e28ab90f76351455e8ab5007a2aec2108ac308ee027430381bf156e17141e98373157219b43dd82b30fd633042248423033e0ce43ef805700aa28242708493091a109c435839902c2019456288aa867b2afc32c8aba85672ad401e8d9915722b0c33687bb08c2161a04ec09d157e2a02112cab7129e2b0c36a8d470679084e55a80eb01e204543bd8b5a81eb03c4280409d958600f455d88b70846066c55c8b63156a1a04056866d0f762adc4a7809d022a11e43c7813d1579027655d8ab515721eec561803d033611dc2248ab7129e)) (q (ReplayFast.packedGroup 6 0x124c133832511fe206c0b585ff0cbd015655a8a3b10fa00e45d18421102a29645f98ac3004a25bc0fe8d990f5a188c4fe8a3710360a2c4f581490cee0e4c3f580dd0f4a124c6af8bc90c7210da01cc87d102a29645f9803d03fa366456184b7007200244b78a3b14b22ad42e087ad0c4627f41ad8055146e206c4f589e713d20a2c18488b31176052c5af898680732ae401c839501a501be04b8bca80af2adc4ab8ab50b8229842e386010e0617f429d88230c86317c4238ce280ab188c5784043957e2b041b983d300ce2adc01e896f14b22afc5608043096e0dcc1e98ac3156a2af40fe80550dea1f8414b8c93092627c423a83250726196c5d6816b13aa31042ff82d30eca07443ed830103b5015601e8d2d156e17b46a188fb1ada2af42aa89190eba0bbc6a88cc71c8e337c35c85270efa0ee455a8ab919ea2afc3d684670ef207f45618d991d8629645608043096e0dcc1e98ed1175a015c5608ac307a62ad455f87ad156e010c04b8a810afe0ea4000802500aa2eec55f8ac107a62b0c21180551b3211dc2248493157e2b040218ab50f5a2a042bf809711160dcc56183d3175a2adc55e81fd12de12dc230806f012e222c56083d3175a2ad43d68abd14b20b4c6ca84f50752182431c87f91b12149451b406f8a0e243c31d84e3141a068c3fa856a80af3a0c1e5806f08ee36e41b5835100f6124c5618423175a2af40fe8a59157e2b0402184b7156a11dc6dc836b00ae143c2c6886b04f209cc13a85f50892180c19c8d5f00fa18e40308003146d01ee222847f071a015c0b787eb038e143c2c6844100fa026c3ff815d02d6045451b406f807a34b435c8527156a2adc51c8c6b1c8e166c62a8e0908b232bc16d83e307222d2c3da8c290f0a0b1c77089510c9e141400e8bd919f60f52033cab70f8e25bc560804315862ad45d6870319020a6c29d88590a8600941d4406591f22a6a02bca59156a13b45d48893143628842b14055812e222c5618ab504da0ce42d784e280a703d455a4043956a17142e78606807b014c5608ab50086171401e8ac3156e17042df8957157e2aec0cd814d0542134c1698abd12f229842cb85a10e3e19ec33c838680a72ad402185c51586205455b85c112ae2afc3688969157a07dc48b8aba80872b0c0218abf00ce015c02980671586010c55f805500f62aea02bcabb00f6019202acab700ae2aea029c06700a601540218abf102a107c55b8abd09461d6a033cac300862afc01e806700de019c55b8abb00862afc01e841080df2aec0cd8ab703760532033c06500ce010c55f8ac300a6292c40a8ab5040a296455b84a312de21f45f987b31166238c47f897f0f3a0b4c1a68ab880cf2adc02b8aba80cb2aec55b895700a6292c40a8ab514b221f45d18bf300ca014c52c881500862b0c55f8ab710fa2fcc4b780570336292c087861b09a62ae4066879909ee16cc6c54065957a050c364405780a62d5c52c881510fa2fcc3708abd12de2b0c0218abf0336043c55c879909ca206c3108d8a80a72b0c0218abf00a6015c03d8aba80af2aec02b80531582010c55f8ab71586066c51e896f156a27dc47a825f15722ddc6d18c6715061b442ff83090a9d015e029805500862afc5618ac10e2208141b98419183610f40b781931575014e55d8043157e2b0401e8ab70822010c0298a3d00aa25bc52c859b1d8631543ae8ac118d62ad455b8a3900ce2534005803d12ae3b441e98e471ade3a0c40a8e0900ae014c5618abf00aa25bc62a875d158231ac55a8ab71472019c4a6800b12ae3b443888d6f102a31d4087861b059e07dc11d823d047e08bc55c8cdf093e036c663874b00ca0ddc1b883f7086a1edc287826f00de2072032ca3d0b363b0c55a8ab7147231ac02a8ac107a6391c741803d1c1231541cc8309060230842f38e5b1bea199c3564057957a35042f281430d121b842cb860119ea331c21a85450e960f2c2d5874d1232217c56d83b908d60c243618c210f7619b41cd405395862afc0cd82050c3a01545618ac1096e08141b987110c0e033c2d984a912de0f4c1e5819b0366362c43f88b915722a0c184885f015602d41af404380ae1a8c02b86e7156e014c02180650086022430a8aba81132ad402b8ab709f2010c56087a915860154226896f0cda28f444a8891064616940df84e11a8a0b4c55d81690a9611c4627806b0bc6009c21c841b17d60ce2032cab9189e2aea029c3ef157a1c0c29d84fa8087010c55e86af1575010e04480531586115c05680531586103c560830708ae00f455b8957156a0f4c40a8abb008601ac07483750672229c03240e995820f4c07480870ac903a656083d31586015c3738ab7156a00f420886ab14ee255c428840f08ae0c1c5a184f9001229643d48219130e18bc07488910b4a138430480f3007a205443689ed15a223c446a40f38f26111c23e819f136d03a64ba8ac1060e015c00489570dce296440a8ac30e0a289c0bd848b13da26bc1228560815b1fac55d408995722b0c22f8ab500ae2adc01e800912ae296440a82cd14ee2aec02181890f4a01ac428826710ba275431f850280cb111c42e886d0379014e6358c55156a2adc51c806700ae13e401e8ed11c8e2b0452c87a91586015474188151c121d74761859b089a225444883230b4a06fc6b68d45157633d46a18a890942) (ReplayFast.packedGroup 6 0x25bc24a8815178229b4192888d19a62af202bcab509722b0c2068975040a20544ab8bc106ce2af4167865309a630ec40d892d011a015c0e48173148e0cd44f389e907ea1f0c1b7408d93e220ec5f182d68067033c55c82ad12da00cc11b81c10c1501be02181771575010e046806f0192031c06280c3156e01ec03c8ac1158600e41028ab503762aec164835f1b3611145f18c0b12ea108c55c85e118fa0a743118b510085023603d841d157501be55d8ab700f601e45608ac3007201bc20c8423084a178405a8bc1157901be03c8ac11476030403d8ac300720814046802501ba06fc03783c10786029c1ec80e481bb00e41028079158201ec060881510fa2adc30e83d101ba00e4102807b00f22b0443e8a59156e20545f98d8b156a17140798a3b12de2b0c087830b14022ae42ae84f681e7320c55e40dd89a60f0c2e98abc811b04044f0861d0bea0f441f683cb011a0f32060cab700f22b040608bc1157903062568ab700f601e45608ac30072081426184a9182e108c21285e1157602d6269810500aa2ae203dcac30072066c55d4079958600e403c819b157501e6561803900f2108c21285e10c0e242c48d8abb122625bc52c8ab7102a2b0c3038419040a016456a893d05a22af42878c271806134c08282cf04160b0455c85b300a600b440d87890a7e368433b8bcc80f300e403c88b7157501e655b8ac300722aec1d5837307a62dfc1028aff12de12dc0d98ab501ba308c4ea807b158629b44b780e9064a009455a80b5158600e41028aff0b1a0dcc1e98b7f102a12dc52c82a70272030403c8064816b16f40358107075101ee40d853900f62b0c01c8ab51246023405a8bff12fd01ee30383cb037e171430e818300f633b41528ab9058230ec6c1821880cb23545b8806481d3152455d40dd94da15241c940c1956e2aec05ac20512422f3c5608aff011a0dcc1e983cd036635a451f891b1246242c6c5896f14b22ad437a8bf107562ae425c8053016a0e841848c79018218d45c980dc81830a2c1a4858d09e502d606080ab016a03961648b4681bb001431a8c231672123c4068abd02d6143c4e581b1164a3682029c0eb00a5035e52e8cb481670ac4323409d91321bfc511409b957a15546a18d2d0cea0bbc32e80dc8133026c3168390812b1cf410340779aa21d1a03acabb00e900c6018803c80eb2adc15d8a5d0f8e01d455a8ac30b8211dc2cb80770fc22ae404c81bf0a221b4404a40998dde2ad43e387f10d3e131c02c409592b235e2047c1bf064501de15d8a5d11160d7203ac6f30062021403a87c7150217740728a5d0116025403b8ab902ae090c04780e880ef1bcc3e38a810bba039403b809314ba18645cf8b95040608045cb86a1112e22642d2809d01b219ec04c409d82460a3c3b78284813305743944095958611dc2c5861e811725bc6c6407784ea092412181f702ae027455c4075806202143e382bb14ba0f5c2cb807501161d3c55c86ef012a01d4018808b010a1d3c55c827500fa2b0c2cb83d70f8e29742ef8099112a2244449836b079616944ac876714ca09342da85b900ee22a43f482fb01ad02662ef80bb057635e44ac866f06e60fdc3608a3f155102561e288bf12b235e45d481de811701d404a8ac30b2e06341eb8477006202143e386f305762974187860d07de02cc14680bb0bbe022c2ef8895142a281c4488893079625643ea82e9105e1b5c1458767101a1a34126890902ba06dc0e2899e8117354c337837306e20fdc19c81510c3e365c123407595860f5c23b87c70de60aec52e8075147e12dc25f84bb097a0874110896f0d82110c44a85df06d636e41e582e903ca256404c808b0a7a096c12b81ce81170c3c306816b03a620bc0c0818913ae0a2c55c8aad101a06dc48440759586165c23b87c700ea07e412b808b07ae021415d8a5d0176177c45483f7079625646bc887d05f60e62045cceb009a067c04540758b2e02143e386f314ba02cc079897500ea126c35340f394ba1bcc3e380951586165c05985df0062183414683ef031a0f5c23b808509be040c0e3876700020dc412183cb02ba05644ac8d530faa20bc5038a3280eb02ec1eb807511520fdc5ae40b387de0f5c1e288bf1ab502564b78031010a1f1c3798a5d1b1a155c0598031010a1f1c3798a5d1b1a155c4c880f300e217642ea8095057a039455c85d90baa10fc0e54095952a072c04a86930c922ae2059c99104ba19341aa855b03be0fbc05980d881e700c404280e510a6025455c86490de203a6018808502ae25bc6c68095176e076430640e585820abc37c40ad815a19941c240dd81fe096206dcac105fe0392069c2870bb614ba056cd2d152e175c1c2409d957e2a0430c409b8772247c5a58c290f8208541c481f5186e1e12044c7c119320f243c087870f4e0b1a03ec085058612f41244031857e00c455f407b816a03043f24039807201ec0bb8aba80f72afc01c86b7157220dc0388ab50f5a138455d8ab9106e2ad43d6807114b22b0c20c896f08e2366423f807b15862a1455e87c7156d01ee560887d1476046452384f7081620544ff8ab6807300e455d4057957a07f440d828b19ee0272021c4f7147500e655a8abf156e17040218ac31b3220544ab8057157a07f452c887d147625bc5f980391746015455c80d308be1bd40c487a50612)))) (q (q (ReplayFast.packedGroup 6 0xa82032cabb005a2af40cd832717b20074157809900f2252c00f808d156e165c0328a5d1af101e60cd801d013230ac05e8b9d03221dfc3c88a5d112a256425a402d803a0abc060401f81322e3200ecab71586007c55d8099003a247444a887d158206cc1e980c2803b035455c802d17a6296400f8ac31576066c04c8199003a087c37b80c6803b035455c802d17a6203452c854d11e223ac6838d090da61b645ec8099003a03145688231045a1cb4290406b958228ec5d1402d94b2035455c858d005a035455c858d14b201ac43e842c80d7007c2c68a5915862aec04c81b307a601ac15b81e707a60c0447c885f112a02b2035cb7d123a2254061402d958221f4216401f902a035455c8abb1a0e342436986d9064e2ad404c801f129600b416982cf157a2adc21485c30b2e2dbc4458a7514f61474604402d803e2b0c55d819b013201ac00f802d1b2901ae1508a80805b035455c8bd3003e252c40a809914b2222c53a8a7b00d6035455c801f15862aec0cd8bd9103601e440a8a590f12219418c853d0132099c22b809717a625bc4a5881512422ddc4318ab7035a164c01686630a6d01ae46f88f1044d007e03c8815003e035455c832706ca2b0c55d819b19ea337c3418bd906c616b400e8a59014e296440a80d515722aec1938bd9156a01ac16982cf157a2adc2cb862512ae03442c78715158101ae035858d156d01ae04c8ac31576066c06e80f714b2205406b878910ca0c6429e806a814f0cac40d802114ae099c3c489eb08ae27f45608e47014e2b04561881505a60b3c55e8ab70b2e010c4ab843506462ddc2a184f4814f029c2878ab70b2e03a2053ce83102a039476180151c1200f46968d51158631545bb81bf18d635bc2bb874707ce2b6c28480a681d32af40fb8da081cb1d7c38a407981322b0c06a8ab9157625bc0cd8bd91a0e111403c8471038629641c98cd5103603942c68ab681cb035c06ec79101a20a8206bc0d515722f6440d8d071a121b4c36c8327156a026455b89570bfe230411980d7025a13ac1118b2681af255c40a84a681ab258c55d40999576026456140c988160c32062cd090192341a04cc0c51582026405e8701157a114c02c8ab6819f222c32340c792de308204cc0c51582031c1bb80311a5a33d419b83631aa2007400f85eb156a391c00a81b307a6222c3688e5b1d061c440618b71037e2adc1cf8d6f14723b0c663818b0e8e0ee448f80990d2a3b42063c0150c8e28c451a8ab712de29644b18ab917b2342468381e1003a255c40a80ad07ba01642528bd3018e089a064c94912b61612063c72d1259031600a85f881872b046848d0703d607c459f836b159e0ebc0f3845d1a9102d652e80b4818307dc03040b59446035c15140ad94b2205449e8957156d01ee5408b8d157e27dc603896f14b20ab44f88abb18ea21d455e8325102a01ea053c51f1da2166c3d8408d858a1e4414f407b89fe19e433d813480f327c4222406f899610645e882f7182e169c11a80ec80cf2af4445859708d1019616987c7106901860cd82a9140101261ce8049165229aa02bcd2d015901562878597157a132c0944015802a0afa019c76d0055005655d8014805b06ac4e989f109e10056019896f005a00544488749154e2b0418483d306f5005601680cd05260054009800d158600cc55a8ab700ae2af41068d211572169402a80d50a46327a02ac02d052600540068ac3019a015c55e820d0026348455c819b10822adc1bf896f050e2e0433180550efe1f0c3e58bcf158211f425b83d304161c44368837b1536143c5e585150e860c244778a35109101561498015001a2b0c10685a505820c8460f854900aa2b0202bc02d019a0a4c00a8013001a2964561819b040a2adc2cb821700ae00b40668205156e2b0c0cd82170085015e26c82870cf619c41068d21153d010e55a8ab70a762bd2016c057158221f455b802d0b2e2964561819b040a2ad440a895711be010c20589790cae1802021ca59158625bc0214057956e00b4561819b00ca019c55b8533005a01844098ac300ae00b40cd88b7156e165c1028ac3084610942d985e1051e1b4410b826880c30184445823080cf019c445805880cf2adc4ab881507a60dcc2cb8ac300662dc42d98a6d01d230f46238c7680cb2ad42e286810c0d01861e9837316e2260a02bc02d1586066c1028ab5156e194c02b837307a62a1455b859714b225bc5618ab5102a255c36386010b1e019c30d85b314da0d4a02bcac3040a2ad455b865314b225bc560887d102a255c5f98601074e010e1d88642805b010c4f88abd059e2964561819b040a2adc40a87a512ae29b455c85491b361264211848d092616cc2f08bdb09fa00b4420805515820f4c368806111a608ac1df404380862b0c2518815157a0b3c52c819b12de00cc55b806500862b0c2518815040a2ad455b8abd0ca60b3c52c896f030a015c55c8ac111b212dc542806f064a14840b580030c56149406583011b11019661f8025188e044417a83a906060e4c153888b10fa206c560858d096e0f4c032406f8cb21b4202bcac30336100a021cab712de0dcc24a8ac1157a0b3c52c8205102a2234287863904220c92019cabb00de010c1c0807b00f22b045618039156e023419780cf005a015c019408d956e01bc021807b00f22b0401c820514b2) (q (ReplayFast.packedGroup 6 0x26640d3402d95720af40a98ae0800b00b43518abf158600140cd8aba800b2ad4002806b0a4a03c4075802d16ae07fc3518ab70a7218ac03c85c516b62b7416a407980d62adc29c802d0d462d5c0ff8ab5063e2aea035c06b12ae2ada035c06b081620543d9406b958625bc002866913aa2f74453810b072500160168b5703fe1a8c55f887d14b220545618ab515720ab4172834d0b8a0b4c55b895717e6243c002863313ee28da002c02d15861a8c5ab81ff007a2ae41a682d3156a0b942e28ab712ae243c43e881514b22fcc55f82ad031e117c51d897f00fe00143fd806b157a01e40da40d784e60baa069cb3701a503563da80d481a71ed406940d584fe0152069c7a100a903460328ac1010a055433940cf8e4e043a064c26304fa098202ac055001a0852063c17902fa0bf2062c03d028d030e61380d2804f009c55d406183ee0182060c7f70ec50276540809c817f00f40c540af92fa2ec2056c97b0ab5029e3f7845880af00c402b40a3900a1e5a04cc7f308b100e640a887d14b2025c3e485ef013220c401c4093806205440a78aa9147e2fb2044cac10602029a03fcab70b2e297440a89570c02163a038cc570211015602a838880df225402c8ab6809b01343e9406999ea2aec0188d2d066d01963a9803c80c700f4696875d05dd01560fa800c804b177c0688abe801b0034561401580fe01a407c400d80aa2adc0068abd004a1f1c3798a5d002a165c4ab8703128e14ec50d869306a901560388025802a2afa009c01d1ad9003655d800d00de1faa006cabb156e255c01885550026005455f800d01262ae403980251a5a1184032887d00c63a0c0388089002a35b401885550126337c63580ff1a5a004c55f8071001a028c6a188fb12322adc4ea89d30c6e273c55c8073004a019443e80631d063b4422b80548113115c55b896f1572291c51d835b0c6e337c63580ff1ada3b4402c83931a8627b447d891900ab3b0c7228d6d19be0bc41778c6b01fe354466383b900161d2c55f8ab700122ae472d808907ba1a1c188891f0fce1a6c1fa8b37169629dc3de8df518ae33d4199805481472adc00482090f8e29dc1f2409395761bd4037c063005a108c2128499185901960068a3b10fa018c01683d706e6003c03781fd096e021452c8065031a0f2c55b85b312b2255463d809300ca003400a8abf00e62aea049cab918a62a8c5668b0d096601e4127825104aa094c14a80ac80cb01bc016806306e6003c00683d71b821a6428780930b6631ec52c8085096e07f451d887d156e01640328955116623a41d180a3015e2adc01683d706e612dc0428063001e003443e8a5900ca23a41d18dc10d3223844598015157e002428780930b6600944b7807101122aec3f38d9905f6227450c40af95722a8c5668b0d115201e4127825105f202b60018da08147018c3034093816e082a037c7530059019640a854c801b2aec5608373005a02141eb84b7073a018c05683cb01560034016803107d612dc0fe806306e6003c2d984a90956132419c841d099d003e00780110f05018e4458a59002a2afc540802d12de01c4032809715820f5c0428da90ff2138c55b806f005a2b0404284b707ae0dcc1ce8da901460c2440a81fd006a2ae416885370b4a024c20b86e900c616a42f940499582021455f85630b4a024c374804881271d3c04985a31571022634e869f075101be403803c8027004c55d40559852136c56086871c8a116408d80551cc6254400c80fb0f0e0f5416340559c8a382408d8cd10111004e00983b5158200b4032859c80270ed45608054801b00b40068013016e105202ac01510fa11c455b8059156e255c20c851b032e067c55f802d082a02dc03782dd00a901be55b8957005a0fac1ed8419089e07f455b84cb08e2151c2a4816903262fec0818ab9079e130433783c3159e02bc02a82d31abe1d9c037812109d901560b4805509d902e601a8ab8816b2ecc6468984815b2f445da40a78e3a237451f8304813f1b6c2714099887e2e1a046c3f701b501ee3a080bf090e0cfa01cc61311b900d655d888b006a2afc01c8015056a2af405e896f00f602d201ac035157501461e380a108be00ec17d834103f60a1402881530b3d01e60ae815b10cd019e0ad8b60808303e431880ee806b00d455e86f314ba2adc5d9894f0f8e019a01ac03503fe07f45a44035831201e42a4808d00ca00e401882bd0b720f5c042881508aa252c0c4837314b232c425b811f04e60e740018035016e02ec2d98a6d1116148201ac03503ba038c1eb8085057a06244c680f9015601041af87e908f50236560806480f300e45a4888b012e138c3fc83c680cb1fb4540809719f1013e54080ce807300b401c845f1116025c4b78a590a262a0404e8bb10a6e262c40a8abb0312099a01ccabb1116043c55e8059156d00b600a803880573b0c7688640803f013c02880f8803b2b0c00e8ab912c62aea00ec01d01322f641938abb033600b455e806500562aec0168abd00ca081452e81ff03360c9c5ec801d0132252c00f8a8114ea29ec55b896f0b2e289c51f8079128a023455d8d071a121b4c36c89f108e220543588baf11be07145e9408d9172027c0648c390edd00ae61580bd03222564046802b00f214f43c882e6811b225452e820107ee23245604079803a341c05c802b0382) (ReplayFast.packedGroup 6 0xb6c02a8007181a00f4696804316f22afc00e8c5519ea2b0c55d81ff157a28041568cdf0d06078c2aa81091232018c32e8a970efa00ac3cb8019000a391c05382db04520edc3bc810715720b0448b8d43156a28e4741861b019a24340818c6b073e014c2828ec30e8a0e4406a85990922311202acb4b0b6e01540218abd1576001c5bc8abf059e2b0c0cd81ff122e11c4013844480ab3b4402a818718d61412015c019007a018c021865d02122af42aa8a97000e303448c8d2d16f22afc00e8c5519ea2b0c55d81ff14020ab466f868303c61df411483b70ef2066c48b8ab51a8628e434586f71002040c761810700563a0c24e8c6b1c8e32b416d839101aa16646fa838e80573b44345859b028d00660038c0d007a34b40218b79157e007462a8cf515862aec0ff8abd14020ab466f85551a862ad451c802a800f315467a8363157600f469680630452010c32e8109157a155454b83b71a862ad451c8ac302222b047238007003a066c03082ad0556337c341807f0ef2006423b814f037e2a042888e830dee112472d83f118d63b0c0488925077205246fa8480829f2aec56180190d1600f469680630452010c32e8109157a155454b83b718aa33d41b1800700c20ab466f868300fe1de455a81f7033600740888e471a8628e46b789170772039437b81031d8631ac1418cad05b60e4406a85991bea0e3a015c28318d50066021800715762b0c55e802b03ee245c0cd80190fb205b42f04019822200f469680630452010c32e8109157a155454b83b718aa33d41b1800715762b0c03082ad19be1a0c03f87791c8e0ee4072801d005635bc0f1845905b63b0c1c88e09195e07dc48b8d43156a28e408180d518d614142cc8745003237d40f6410380862af455d82cf1586066c01388f48057044401e8d2d00c608a4021865d02122af42aa8a97076e33d41b1800715762b0c03082ad19be1a0c03f87791c8e0ee40728957102a3824167819b03ee2b044b78a59037e2a043688e830232234c72d850f1bea25940818b4b0b6e052c015826511e9052e52c8ac308ae1ad2003c1111c8e2b0455d803d1a5a018c11480430cba042455e8555152e0edc6a18a5915862afc6b68a8114ee29f448c8e830ef2052c5a58007157e2a04741811102962d2c01e8d2d00c608a4021865d02122af42aa8a97076e35b448c877914fa29dc67a8abb0d1621d455c8cdf1cb631ac062877d01da16dc0a68df500bd001e1dc881501ca16dc0038abb1d06044401e8d2d00c608a4021865d02122af42aa8a97076e24643bc8e47077203942db8143102a2b041e98ac3156a17044b78a5911b2053c22f8189189e099c06a84e9131e0c1c25f8119168622546c4414f9c123a0c0a78cf519be1a0c0218abd007a155408489190222391c6a180f31bea25920a7ce5b1cc633d466f86830222391c5608043007a34b45998d7d1cde39c458c8741075a23e40f386511bea142a003cab9138e117c0c4829708aa1f84293826708ea11644e780071cb605520a1c14f0285055673181491666053e761805508123b42079cd2d0522026202fc03d00862af42aa81091232391c67a8d431a5a06a424080f30a2e398c6848bd900be2cca0a6c1430c1e01520a5c03d00862af42aa81091ada246455f8a7d14ee391c67a8ab5147231540a58ab919be1a0c0a6868b1cb631ac6fa833a829b00f40218abd0aaa042448c8e4700c6197454b8d2d1c120ee416d809903c634245ec805f1a19052e0218abd0aaa042448c8e4715822aec031865d152e25bc561829708aa313c3f083b913e211d41c989cf000e396c48f4149801a1732044c00d0111013e006804e8057003401540b3801a02ca0a3c00d0e7d050e006831c827b00342364135801a1cba099c00d0e3904be00686a2825b0034308412b801a2f92093c00d0c8d048e0068b48815f0034057411f801a294a056c00d0159046e00687dc823300342894117801a17e2089c00d172d04460068b56817f00344b54095801a289a02bc00d1445010e04a8abf0f8e165c4ab80571586010c55d84f508e21f8454f40958b2e255c02b8111000a2b0440a843515860c8c5bb88f51575015e08880051582255c2cb8815086a04640068005158204444ab8597102a10d41e9803d0226217c1838ec305f60164696806318aa33d41b18d5115763b447238e83156a28e408482290b362b0c6358545022e015c16987c7076e069455f8d6f128a007405f834d0ef2337c46d877d1bea025208cc0250645045e55a829b0086150c2634113902a255c2cb84a712de1b1c0888005158210d455a856106460094300411191160162084cc6b156e00f46968c55156a28e4084410f8b4a0eea086c7011ad9042e72d8102820f19f4072407f9a5a2af46a1855500fd04166b781bf1ad9040e3a885cb123d03ce3ac80f280ab33443e087af00a902a617184db0152015204ecab703be1c0a01cca5912962a0404e80388203177c2e0831681fb35b407140ed9cb603b207dc013069d03de7618b4b01eb0e4406aced11d86166c06a40f39cc61982077c51f0ea103b63b482d90d0e14d2074c0351d0503967238e5b0a19038e55e8d4303ad01fe47d807e81b72b041b880da80f307e403c40b590d6143c15d8161051602d206ecd1903c501fe48c8cdd1ada00743484079853207ea035c6bf1792))) (q (q (ReplayFast.packedGroup 6 0x4aa003c005000e00f469680630452010c32e8109157a155454b83b706d2382408b8e4718aa33d41b18abb1a862ad451c8ec31bea007455c8cdf0d0601fc1dc896501ca004c08280f3004e0b6c74183911696050c0c3820f18d5004e55a8ac300862af455d801d157223640028019001225bc52c812d0b82255c40a81170026222c057804f0246025c39d8135184e28d44ca898b019200a40138d6d059e0674035858513be1d540ea4013800a045c01e8d2d00c608a4021865d02122af42aa8a97076e001c1b48e4719ea0d8c00e8cdf0d0601fc1dc80e51bea38244b28ab91d8600640048ac312ae20545608abb12de29647418c1f06462cdc72d810b0d0a044c1b8843501ee2d2c51a81ff0672143c2388143088a09941678c6b1ada004c02f4027800e001408b803d1a5a018c11480430cba042455e8555152e0edc1b48e4719ea0d8c00e8cdf0d0601fc1dc80e51bea38244b28ab91d86350c07982db0722009a014c123015e2b041e98ac3033e065c1fb8090804f31ac00281171c8e00f40218d431bea001c7048c5519ea0d8c00e8cdf0d0601fc4b28ab901e634b455e8555156a28e44b7888b026a00640278a350012170452c812d015e309c0648b2b0a0a1d14031865d02122a5c1dc82db012e1cec1848a3f15820f4c55d8e5b1b2a17cc1f080550286194403d401d9bea00140038ac3102a00f469680630452010c32e8109157a155454b83b706d2382408b8e471576296422f8189189e033c01a82671da235b44eb89d504f60394015401980322b0c0218abd15762afc0fb891703361f640b685e0803337d4003803d00c6010c32e8109157a155454b8005022e391c6b7891907722afc00e8d2d19ea2aec5618c75055a337c34181e308b20b6c7048caf04520edc1b480e503ee245c0818d431d860e4406a85170e8a1dac2cc4007800a045c7238c5519ea0d8c55d803d1a5a018c11480430cba042455e8555152e0edc6a18ab514722b0c345887519be1a0c03f8779000e2afc6b7801d03ee066c0f189170dee1df40818ec31a2e039463582831bea32b428b82db0b3203d2009ccdf19ea2aec01e8043157a15546a18ab51472315406280131249001e002811715820f4c4b78a59025a2ad42e0803d1a5a018c11480430cba042455e8555152e0edc62a8cf506c62aec43a8cdf0d0601fc3bc8ab90d16391c6a18a39158631ac31380070336067c0cb88191ada1a941fb85270efa37d468b848101ca0b6c0488e831696396c1f4814d02aa061c7378e71163205d41c7400795762b0c23b8be30dee31ac002896f14b204b455a8043157a21d455c88d9022e2b040038005022e2b041e98abb158611dc2228be30dee31ac0048957102a2ad42e0803d0086315467a836310ea337c341807f157a2ae446c8e470aaa350c51c8d2d12de29644488133147e28d46fa801901d60aec4ea83270cd231e43c4864b0612120401385f300aa0fcc0148343011200fc0438413080e1b3409d4027800a045c01e8d2d00c608a4021865d02122af42aa8a97076e33d41b18abb10ea337c341807f0ef2391c1bc80e51d860b6c1c88ac308ee3a0c0298b4b1cb635b406a8149008a051200cc005022e391c01e8063008619740848abd0aaa2a5c62a8cf506c62aec43a8cdf0d0601fc6fa837914b204cc51a896f112204d437b8ec318d6002440a8d2d04520edc3bc8ab91a862ad451c801901e2274c3fa87730d5215ac41f8e830e36396c1138347029100660028117007a34b40318229008619740848abd0aaa2a5c1db8cf506c62aec43a8cdf0d0601fc3bc8e471bea0de40728a59026628d44b78891026a02b407080e70dee3b0c5618477088a2f8c55a8a391a86189c0048815025a170455c88d9003231043bb87711ada149c24082db0722014c39d88311316032403587890905001e2d28d5f000e2aec55a88751572010c55e800512de296409685a51abe2b0c23b844517c61bdc01e8d2d00c608a432e81090aaa2a5c1db8c5519ea0d8c66f868300fe1de446c868b022e391c5608a391bea0de40728057112a222c04783231d0635b40138e5b067603da02bc96f14b204b455c8ab50232015c4cc872309c5001e63c8061000e02bc041400795762ad443a8ab900862af4002896f14b204b42d28d5f0dee00f46968063045219740848555152e0edc67a836319be1a0c03f8779022e391c7418e5b000e0c4407b891f1bea0de2048cac11586013c04b873b147e138c184839900020e2a041c0970e75001e55d8ac308ee111400281171582010c55e852d0836001a030cabb158611dc0218abd156a39bc7388b190d520eb430289e480ab2b040418c6280532aec561847707e60a24014834280a7001408b8e47007a018c021865d02122af42aa8a9719ea0d8c55d887519be1a0c03f8379156a28e46968d430c4e149c24082db15723a0c5a58e5b00be0532015c043157a155408489191bea25947418005022e391c55d864909620d9465682db169616dc0158ac308be2b041e98abb00862af425f815b0862118c23e89b6805704f45998e5b1cc5006655a82d31881001e0138c1f137d001600c803d00c6010c32e8109157a155454b8007181a24646968b79157e007462a8cf515862aec0ff8a01055a337c34181e30efa08a41db87791a862ad451c802b0f2e00140838e47014e) (ReplayFast.packedGroup 6 0x119c3bc8cf51a320f5c009803d1c8e396c28680f7123e042c737800f07060f0a007c017000a02141eb8079001a001400b8ab71ce239bc1d688f3197a2c640f383d715862f844b78a59157600c423b800f004606340088ceb038e046419c8aa900da17ac5ef8047058604dc2af400f800a005c4b78a59157600c42aa8ac30e0235b46968cf5010a0f5c6358ab7025a003c2ab80ad1a860e640248d71050500f60068005002e2b0c3ec89b8802700d4002801715861c046b680311a5a391c72d86f301c61de401e850d0096004c07b404b8de6396c48f82db1cde39c458c804b075a1622025cdf50901010e0598004803700d46fa868b0352006a01cc00500ce005a01bcac1001e008c02c8ab6801f00340028abf07ae2974379896f02260f0a001c037157e000c01f400999ea0fe2001cab7008a000c01b8abf008600e433d8ab700122b043798a5d011629dc3c5800f006e2afc3778ab915762b0c23887e0801f150c51b8a730a72230a001c00d000a00dc55f86ef157200e4560867b15762b0c52e800f000611c43f04003800a005c5608065010a0f5c51b800300f21912022c89500b1010e0028abb006e2afc56180430dde03640ae83fc80872afc01fc021156d00e643e8037157e1bcc52e80be806f005c0028ac30e022aea01ace83001b2b0c0028017001a2afc3808aba802f005c55e8059156d005e00b887d1581005e0028017017a22544458322804700145c688be802f008c55b4011800a004400b89b880472afc55e86f307de00864ab859706c213d429d809c803b001418a81c70b222dea006c00d1575006e72d80ed01de034a00cccdf01f60db2006c00d023e2af2006c03102461bcc6968c6b0cea0bbc32e85551a8608e4022809b01fe0edc0068019000a003401885551a5a048c3798d43047231ac33a82ef0cba011404d83b701fe2b0c72d8687007e37d43df8c0f0e0203f406040199c8e006400280311a5a2b0c3bc810d01c5006602180e4801b00343438005003200342f5812303fe222c5618e6f1ce223cc47c8ab7129e177401882750de602d40498a6302c223dc477814515020f6c37e86ff158202140f9842b075a1d3c55c8c27021e25dc3dc880f02662d3c18480cb00360ae416e85f515e5006e0028ac107ee021455b81ff147e28d402d876f05c20b0414288a90fae143c4c287710f961f0c6988114801b01140068c6b01fe048c37980310136396c48f801d000a396c63580ff02461bcc0188d2d15861c046b680e3000a048c37f86fd156e00fc6fa86f318d600c404d8d430aaa34b45408ac3024a006c3808d6c8037001405189650a4e03bc011801b197a1cc42a08c56803b391c021400d801a2b0c5a58c4501d233d409186fd0dfe309c0028ab9158600dc0398e4702461bcc3808d6d0dfa1bfc2aa8038801b0fa4002803118d6048c3798d431a5a2b0c025804f006a1c0455c8cdf1ada03fc0718053000a2adc018800d01aa253c44581230de631ac561803519be03fc69687011ada038c55c83db00321bf437f80730b222b047238085062a00740028085111607fc5408a59024e28fc564828507ee22a4362850f15a9007661380971cb637d427187cd0e6e398c240880f00aa0014561803515721c046b68cdf18d6048c37980311a5a00842f3801c80ab0a2452c808880a7382404b8e5b1bea027c73189651c8e03cc67a8d18809f2ccc19f800d0246396c04b809f1c8e1d040278ac1000a021456180e902461bfc37e8ab700322ae461380970f9a14dc18484e3101e1cdc4458e5b12a603541ed8a8100e61644723874100a6001456184731bea048c37e86ff184e2a0455b888b0aa6254c0b487011ada03a466f8ab907b600642ee8c6b0de6350c0ff80310aaa34b40108b1704ee01f42f380cb05a60b2c67a838f18ae17c42a8850f02420204262835880a729640938089147e22941448ac907ed013e0028ac3024600c40748ab90dfa1bfc04b809f0f9a14dc1848df50e0235b466f83db18d61bcc540804f1116296409385f3147e0152027ce091a5a3654195865119ea037464c404b815200347614045958600d466f4043800a00c46968ac30e0235b4071803c807f2b0c7048073017100f66fa8378807300144458ab70bba253c540892718d6337c68c80ff006234b40718ab91a86396c6fa8e630902149c0f184cd0aea341c6848bd913b6315c36c80c90bee24cc2578039018e1ee201cc5a5018500de00281230de631ac66f80ff006234b456187011ada038c55c8ab71a861bf437f85551502382472d8df51cc625940158e470a82315c67a84cd0a4e1e542ca820e805738246b680f319ea3462006cac302461bfc0068029800a115c56085bb0025009e0a886de803b31740f14019800a222c5408127187228fc08b8ac1156e253c1ed8ac3004e007416e8019006e048c04b881509c626bc3fc82f306860e5c22d80b0804f05a40b581230dfa1bfc5408097102a1f24095873b1316146200ec00515022adc09186fd0dfe309c1ed89531586003404b88150f922b04271812b0e76000451f83090096029419c81d48033001415c81e90282035a009c4e7000900363e4800d007100160028ab6800f1e341dc82da800b2aec0218abd12de29645618005022e205400c812d000e115c3ec84d708fa0a1419c828f0892052c198811b0272)) (q (ReplayFast.packedGroup 6 0xd400e801b15861c046b68e5b0006350c11c8e4706360ee43bc80e51bea00a44b28ec302162cdc5a580f70152000455c8cdf18d6001c032800f0006350c723802a800f398c5998e6f1ce22c6416f88f903ce001c24b400980d21972003c1e319ea3462000c021002e00140b48ac312ae000c0008ac1010a0f5c15e8189110e028401d810108be226c17d804101f20d042198439003e1924144801500ba00cc0fd4003956e00340008ac1008a0c8a000c005000e2b0c0008d4d157611c4001838d1571000e0028ac300022aec2388d4d1621000600d8019006a001401080bd1ada31ac33a82ef000e00246a88cc700ee00947238df500021dec55d801100060ee44b280e5021603da000c01b003200840028ac31bea31ac0038009017a35b456083d700161bcc37f80e312ca000400d8005006a0084032800f017a35b4635867505de001c00480771c8e3544663800b0de6038c1dc80e51a861bf40ff8ac3005a1a7c55d84c70022010c07b8cdf00560b6a000c8a900020bec2d28c6e8007007400d8c6b01c62464001893b0c4a01c2005c005004229640038ac3158202b4045800b115200b44b7812d0b49002e0028ac1010a160a003c01b003201940078005004200d4635867505de2adc05e8d6d15820f5c5618e4700161f1c55d8cf51a8619741fc8cc700ee038c1dc80e50022001c0098df505f625944438ab919be00ac16d80f68027001400c802100ca003c01a801b1582001c1b883d705f6217c5618e5b1a9a0c4c55b800b157602f46b68c6b0cea0bbc67a83f900ee391c3e3865d198e038c1dc80e500223b0c59b8d431bea221c4b28ab919be042c0158d191696398c0548b331ce22c6447c81e703c6125a003c0050042005c55b800b15761f1c1698025017602dc56188a903f60ce41538163000e315c0098d4d02ce11c436f816513be2ae46d3815d158e112c1768115039a255c36787930a46131c3924013802e00140038c57115202ec0fd800b0036006401a8021000a019400b8ac31582021406f85b5156e2aec00880bd1ada31ac33a82ef19ea0fe403b8e470f8e197466380e30772039456d801301ee008c0a9845f014204742cf40078016008400b80050036007400c800f006a2adc55d88a902c62b0c05b8339017607ec05e8d6d18d619d41778cf507f201dc72387c70cba331c07183b901ca00447618b371a860b4c017816708e2009c2668da70a4e32bc0038459169602a42f58b331cb6398a017c019003a006c002801700ca008455b8abb002202f46b68c6b0cea0bbc67a83f900ee1f1c32e8cc701c62b6c6a18ac1010a0f5c56180130a4e133415e85d102a6117c01d8c1d0d1e06e2011c01d0042001400d8ab70f8e02f46b68c6b19ea0fe40718e470cea0bbc32e8cc70772149c6a185750962396c48f4011800a005c05d80b700222b0a005c005017a2b0c55b800b1152008c62b87f10059008e0028ac3157602dc0058339115214b400b8019003a006c0028021017a35b4635867505de2b0c67a83f900ee3544663802f01c62b6c6a1800b01762aec05b89b7156e2b040098527138e13343f88022802300444db402f8042001400588a9054e00fa005c005017a002c01284e1001a001400d8035004229dc53e8abb1cb62b041b8866f12b2004405e8d6d18d619d41778cf507f235446638077004a391c40a8a5912de04c40018d2f01c60ee4072802f00420034002801715862b041b8866f07ae29dc53e8b79157600944ac8a59102a04c400182fb10be02ac4b788a5012a02143b784bd097634bc0088ab71a9a05a4238889b089e05bc26f8ab90fd210f44d186630252131c28785fa805f03dc1c9891f13e227b456c87e115cd002e55b8021000a332c0108065006a0064007801d00360014635867505de002c379865d017a35b4663874b1a8607fc3b380bb1c8e33d41fc80e307720394017800500ca006400d8021017a35b4635867505de1bcc32e8cc719ea0fe40718adb1576002c3a580bb016e2b04561803912c60ef400981e31a3233843f88022805f2ae466f87f118ae37d406884cd12ca3b0c293802b166e001c5a580a9030e3264196820e8047005c0328005010a0f5c15e8b01005e0142010c005002e2afc0fb8abb15fa2b0a00ec555002d006e0328d2c8033003c7044013806a028c65783e3002603da007c00f1575004606d8004801f005c002800d15861c0455f8011157201cc560800f031a0072009c2db025e391c04c4011958611dc3f0400f802e001455d803115861c0467a8c6b001e02dc05d8011000a177c6b68d2d19be346407f8ab701c606bc3e3807500320c9c0018b6b027e004a008c0110fb202344db4011956e004400b800515862aec3808d6d18d6337c07f8675129a00c46968d51198e391c00d8df506f1006e00b8035000a2b0c55d87011ada31ac66f80ff0cea25340188d2d1aa2331c23387791d86166c7688cf51a32391c72d850d01ee247c7378e7116320eb40f381e30efa006a00cc005001a01bc337401398ae0062008c6ef0041003e0028ac31576013400b800515862aec3808d6d18d6337c07f80311a5a003c01b80e2801f005c0028c6b19be03fc55d8ac30e0235b433a894d006234b46a88cc71c8e003c6fa8378801f001400b8035001a2b0c55d87011ada31ac07f8675129a00c46968d51198e) (ReplayFast.packedGroup 1 0x812f0041000655d801b000a005c0018ac30e0235b400080e319ea0fe46354001956e005c0028ac30e0235b40018009198e005c00c8005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a000809000000040000000000004000000084024000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a000809000000040000000000004000000084024000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a000809000000040000000000004000000084024000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 74, 77, 86, 91, 122, 174, 204, 207, 215, 229, 231, 234, 243] 0x804a000809000000040000000000004000000084024000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
