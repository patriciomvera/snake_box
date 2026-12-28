import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3544a855)) (.fork (leaf 0x12e25449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11a804)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x105603262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xda19426845)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2bc558a7) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x102a03) (leaf 0x123816)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b899)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x128649276))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xc4581300)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2023045c8b1) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0xdfdb824c)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x5a034)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xbcd722e2)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822fc5b8af) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xd9dac248)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x1762744d893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xcbd9031e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844e899) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1a233c668cb)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62dc598a3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0xe45c1380)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 7 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023c460881)) (.fork (leaf 0x17e2e45b897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b452825) (leaf 0x11e635468))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xb7d68236)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1422744a88d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d45689d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xd5da4346)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b22844c889) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10e1b9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762bc5582b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xc7d8830e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x14227c4e891) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1a631c61883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0xe25bd24e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 97 [99, 105, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22a453889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xc0d7a2f2)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0x17e2844f897) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc5789f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xdcdb224a)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622bc5388f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x122814)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c718c7)) (.fork (leaf 0x14e29451883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ea3cc728e3)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a224447889) (leaf 0xe75c7250)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16625c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2b4548a5) (leaf 0x138840))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xb5d64234)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x106605408))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021f43685d) (leaf 0xd4da2342)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762b4558a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc658523e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x19631461883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2d459833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0xe0dba24c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(prev h 10 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11d88a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133836))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282))) (.fork (.fork (leaf 0x15224444809) (leaf 0xdbdb024a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xcdd94242)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844e891) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1be36c6b8d3)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec59893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0xe65c5250)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 8 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16a2744a893) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13a2544681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2b44e83d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xd7da8248)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13e2744d88b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xc9d8c240)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239462865)) (.fork (leaf 0x1822844f899) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3946a8c5)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e62d459833) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0xe35bf37c)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 121, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23646b899)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x101153) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722dc5a899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da394668ad)) (.fork (leaf 0x1722c454889) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xc2d7e23c)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce394718a3)) (.fork (leaf 0x17e27c4d897) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1428d4))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12681c)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2c45782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xd1d9c244)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c71867)) (.fork (leaf 0x16629c51883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xb1d5c2b6)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1722d452895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x16228448889) (leaf 0x129822)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa3144a855)) (.fork (leaf 0x1a625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a29451825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb4d62234)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ba3546685d)) (.fork (leaf 0x17a2744d895) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde19c27847)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0xd45a1246)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1722644b889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2b45588b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11f80e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1181e3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2d459893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0xe05b924c)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5d03a)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xbdd742e6)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x12589a)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1762744d88b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762cc5583b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x121892)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744c821) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62dc59833) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1288a0)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c698c7)) (.fork (leaf 0x16a2644a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5)) (.fork (leaf 0x1722dc53837) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d239c72869)) (.fork (leaf 0x1171a5) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xb8d6a236)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d45683d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x124818)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de33c5786f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x120810)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3a472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba354668c5)) (.fork (leaf 0x1c632c61883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2cc51833) (leaf 0x145e84506))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0xe2dbe37a)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235c6a859)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722a452889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11e80c)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2dc5783f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c457891) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x13623445883) (leaf 0xdd5b324a)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e2c45788f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x106a0b) (leaf 0xd0d9a244)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c71867)) (.fork (leaf 0x1c629451883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xb0d5a2b2)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x10d1fb)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x16224446889) (leaf 0xe7dc8250)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1a626c49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023fc60881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xb6d66234)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ba36c2e85b)) (.fork (leaf 0x1822f45a8ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd55a3344)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646a899)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xc758723e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c631461883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762d459893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x12781e)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [45, 46, 109, 110] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 10 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ae2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239454869)) (.fork (leaf 0x1622a453889) (leaf 0x13a844))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xbfd782ee)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846f8a1)) (.fork (leaf 0x14227c4d897) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x15226444809) (leaf 0xdc5b124a)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23746d8d5)) (.fork (leaf 0x17627c4d893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde19c17827)) (.fork (leaf 0x1f62ec5583b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0xced96242)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844e821) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722d4598a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x14224447889) (leaf 0xe6dc6250)) (leaf 0x1e634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 8 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1be35c69897)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x4f01e)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1da3345688d)) (.fork (leaf 0x1822fc5d8af) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xd8daa248)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xcad8e240)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f891) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1de39c678c7)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc59893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0xe3dc037e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc5a839) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22e454889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xc357f2fc)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x118a2f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x15a2444688b) (leaf 0xdf5b724c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x131832))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1622bc4782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0xd259d338)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c53867)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1378be))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb2d5e2ba)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a22c448889) (leaf 0xe95cb252)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea35462855)) (.fork (leaf 0x13625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb4561234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ba3546689d)) (.fork (leaf 0x1422744d81d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x104a07) (leaf 0x123896)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x1422644b889) (leaf 0x12e82c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a839) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc568ab) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc4d82302)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1622bc568ab)) (.fork (leaf 0x2023045c8a1) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0xdfdb836e)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5b036)) (.fork (leaf 0x16e29c4b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xbd5732e4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c6785f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822fc5789f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12581a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b62744d893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x121812)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844e899) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1b235c6a8d3)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc59893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x128820)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13a2644a893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x20238460881)) (.fork (leaf 0x17e2e45b837) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d239c728a9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xb8569236)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x132834))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023e440879)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd65a5348)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1b22e44c889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xc8589310)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1822844f89d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1a632c61883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0xe2dbe24e)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 10 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1622a452889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xc157b2f4)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc54831) (leaf 0x13f677282))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xdcdb2362)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xde1ac1782b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x122894)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c718a7)) (.fork (leaf 0x16629451883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1ee3cc738e3)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c691520))) (.fork (.fork (leaf 0x14224446889) (leaf 0xe75c738c)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x16626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb6565234)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a26c4681d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0xd55a3246)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235464859)) (.fork (leaf 0x1722644a889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b45588b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc6d8623e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da394718c5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1a631461883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x143856))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0xe0dba372)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13e2644b893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x73066)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d239464869)) (.fork (leaf 0x15229c52889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xbf57723a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec5789f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19224444809) (leaf 0xdbdb035e)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1762744d81b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14227c1081f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xce595242)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227448821) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1ee3cc6b8d3)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x12223c46889) (leaf 0xe65c5388)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1b235c63897)) (.fork (leaf 0x1aa2744a893) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x87)) (.fork (leaf 0x17e2dc59897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xd85a9248)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xca58d240)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844f899) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1be35c678c7)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x144858))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0xe3dc024e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22c454889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc357f23c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdedb624c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1de2c45788f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xd1d9c336)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c629c51883) (leaf 0x13783e))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb255d2b8)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1298a2)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb5563234)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ba2744d895) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x17e2bc5582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0xd4da2246)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0x1b22644b889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f88e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239471865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x110619430))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x17e2ec578ab)) (.fork (leaf 0x18e31461883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0xe05b9370)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744a815) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc53827) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11d80a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2))) (.fork (.fork (leaf 0x13224444809) (leaf 0xdb5af24a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b62744d88b) (leaf 0x130830))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63d479873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xcd593242)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844e891) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0xe5dc4250)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 8 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1be3646b897)) (.fork (leaf 0x1aa2644a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x85)) (.fork (leaf 0x1722dc4b837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xb956b236)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2d44e83d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2022043e871) (leaf 0x124898)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c4778ed)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x120890)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4e821) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da394668c5)) (.fork (leaf 0x1c634c61883) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62d459893) (leaf 0x146685286))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0xe35bf24e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d22a452889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11e88c)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc48831) (leaf 0x142854))) (.fork (.fork (leaf 0x13623c45883) (leaf 0xdd5b3364)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1de2fc588af) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xd159b244)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c718c7)) (.fork (leaf 0x15629c51883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x104169) (leaf 0xb155b2b4)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2e45a895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a224446889) (leaf 0xe7dc838e)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023e460881)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11b806)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x1822f45a89d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0xd5da4246)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b23544c859)) (.fork (leaf 0x1722844c889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xc758730c)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea39471865)) (.fork (leaf 0x14227c4e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19631c61883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x145683286))) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x12789e)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10616f) (leaf 0xc05792f0)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023846c8d1)) (.fork (leaf 0x14227c4b88f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec5783f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19226444809) (leaf 0xdc5b1360)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1622bc558a7) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xcf597242)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c22844e821) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1d239c728e3)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x16224447889) (leaf 0xe6dc638a)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 8 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 15 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x5602c)) (.fork (leaf 0x17e2dc4b837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139842))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xbc5712e0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xd95ab248)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f636c698cb)) (.fork (leaf 0x13e2744d81b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1da2b45288d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xcb58f240)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca31452865)) (.fork (leaf 0x1c22844f891) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0xe45c124e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 3 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 7 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xc3d802fe)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134838))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1de39c578a7)) (.fork (leaf 0x2023045e8a1) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0xdf5b736c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1c23746689d)) (.fork (leaf 0x1422744d895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xba15426845)) (.fork (leaf 0x1822f45d8b5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2ac5388f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd2d9e33a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb355f2bc)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ea2d452895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0xe9dcc252)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48c16743a5934626321d1c52303b10e862dc85bd06ed0e7e2908596873b209c56f88248737271c3e5881e873327944ce893f13f90e5e00489eb129227045054395933226e41c443918c7e0e121c7c68d0d2628ea1c5c79715ba1e6a1c4c99315da263a1c3c8bf118207621c2c7a70f4207721c1ca2502ae04e40cc438187961e9c3b2436f86de275c5114377905e0dda1bec28304da0dee118823303ad0de61a4880d06ef20cc0ee43758b360db4515831f06050db62d08abf0b350d6607880f303b50d5e3e487cd03b10d4e14c882f10510d26404818f10190d1e114822503ad0d1628f852114460dac515422d845e08b40eb43439d8e3b5a12dc25b1a550ce612d8d288667096c693433184b63492197c25b1a4508261048c32865b08246184327841230ba18bc20918590c461048c2a8437086c61243098436308a17cc21b18410bde10d8c1e85eb086c60e423984723012173c23918050b9611c8c0085c708e45ff42c784722ff2162c00b17e90b0e1278b9e8563093c5ce42af849e2e6a156c24f17310aae11b8b78848309045b442a984822d9a121c24316b5094e1218b58841f2d2c129820f16790a9e1298b38853f285c289429d93461094306429b9456271c38388fe852b09f4136428b8b422a8c2cf427986360c9c51582678a36167a132c5a50a1215a2131c4dd09be28ea130c6e912221c7a12fc1ef083a1f54208425d81ce287212dcd1f0002348212ccc070a22302212bc6350c6e18e431d81dd0f821f0c51d4251944607242928628848b2dc45b9823f884e288211ccbf903f22fea10dcc1918360496293852914460494515420d986a30dc105c547143d082661381fd185102de23580b7144903665f28be314d22ee206bcbcd01ae2f3a005c00b17be2f345e782070016091c1278bdf01b22e3c5cf8bb10016093c11b8bdf01b22f845e28bc717722eb45ce82571715081e5d18a67174903665e78bcd170229645c1400b84b203641278ba1048e2e4c1228b7f04822dbc1058209041a086c11c820700163b547698afe8017002c5864207840e2c6a11cc2391649086e10d8b32841b08345a1420984122d4a105c23f16c103661278247046e09041218bb5176e2e8c5d28b9f171e2e445c08b8316f62da45ad80d9041e082c59d8b3d166e2cac0418b2881b32d2c5a28b4701b2094212cc24f048e08dc5e48bcb177209545d88b9f1722095e5bc8b7114aa2dca12acbb9174629845d2425384a62c9c0ef8b2884a7082c5954251896e2872127cb9503f62e5a123c237048a2df211bc247049e08dc107820b169a2d3c5a38b3b167a2cdc59580811651093e1218b5c848f09045b54245848a090c11f8b5e848b09045b6424396aa000c5ab424196c607bc5b2423f841208dc5a84209841a08245a0420d84360834598421b8472086c5914239847208fc7698ed115f908fe0058b0a8473081c58c42378412083c59f4209841a0824597420d84360834590421b843608dc7688ecf15f508de0058b088437081c58b420f8412082c5964209841a082458f420d841a083c7678ecd15f1083e0058b06841b081c58a420b84122c74105820d1d963b2457a420d80162c0a105c20716210826104820b1d9a3b2c57b420b80162c12104cb13040f2864587400b942a2c02004c009152e002a102c009152a002a101c0091526002a100c0091522002a0ffc009151e002a003c00914fa002a002c0051496001a0fec0051492001a0fdc005148e001a001c005148a001a000c0011486000a0fcc0011482000a0f7c001147e000a0efc001147a000a0eeca1b142e28da0edca19142a28d20ecca17143628ca0ebca15143228c20eaca030015074e500800a838f27ec00541c593ee002a0dac8b1001506ce457800a835b1c7400341ab8e36001a0d1c719000d065638b8006831f1c54003418b8e26001a0bec711000d05e6387800682e31c34003416f8e16001a0b4c6d500050576367800282931b3400141478d92000a0a2c6c70005050e35f800a828314f4003413f8a76001a09ec539000d04be29b8006825b14d4003412b8a66001a094c531000d049e2978006824314b400341178a56001a08ac4f70005044e27a8002822313cc001410f89e2000a086c453000d04262288006820f113c0034105889a001a07fc44b000d03ee224800681f3111c00340ef888a001a066c443000d03262208006818f102c00140c5880e000a05fc403000502661fe8006812f0fec003409587f2001a049c3f7000d02461fa8006811f0fcc003408d87e2001a045c3ef000d02261f68006810f0fac0034085876e000a041c3b5000502061d9800280ff001c1d8800480eb001c1d7800480e7001c1d6800480e3001c1d5800480df001c1d4800480db001c1d3800480d7000c1d1800080d3000c1d0800080cf000c1cf800080bb000c1ce800080b7000c1cd800080b3000c1cc800080af00241ca800a80ab0e440044053871e0022028c38b0011013e1c28008809b07f4002403383be0002018c1db000100be0ea8008805b04bc002402b81120012014c05d0001009e02b8000804b014c002402380a20012010c04f0009007e0198000803b00bc000401b805a000200cc02b0001005e0028023000d00560028021000d004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x64063800303be28742ae80ed05260a640e881bd145a14cc50f85430d1213c4203810f0256165c441849f0a5614b42078403019a07743734407880e28b220aca2b082a253438389c7070e0fd448485210a36125c414840181f210022b7ce4f1ca2248c49281dc880b1c1c4e384048abb28740e580ec8a0b03b450e444d83ba1b9c408443d91320e72063c0c7084a288206ec52b143e108420d83b90dce03740ee81d90b4a15042b343cf889a288a06ec52b08420372073ca1d14ae039a0b0c98f15a6265206ec41b07721b9c0ec84ff03b9036e1378a8904d5031e00e8a1f018e101c51640c78036006400e80370076008450f80db079e11142ae816114461ad421e8a1f018e1a4451040c78036006400e80370076008450f80db079e0374063443d943a10f41f388a109b911f623e8a2c889b28ac292844c80fb01f421e8a1c889336cc6e34161944a295c0b08a1d0892066a227ce1503fe385a063c55d0036006400e80370076008401c8a1f01b60f3c50e8a5703be000c51281c9018d04467508504818f11142508a2300fa044422780c7139618b22aec01b0032007401b803b004200e450f80db079e111400181df0932287403e8a57143e111434484a108c21abc088840714590446511842b089e0ee40ec851f022218c22acc6311445037e3ee87e704d5036e06d88a701bd149e2938eaa8a0b149c75440df943e007406f894105fa28b2214c5410a420ea206fc42901b600e401d800301bd124e4828a2a81bf156421e80df09260f4c28284028ab3287c2218a210a1210aa264c4c9098d14be50f85710afe1592282c43d092612bc0ee841f144113d6344845b094512be0b781710ebd124e2438493095e132654f84c882b7288c0ad8a210c6e18c2095ca1f0aca04ac2b144f394562404579890487a704141e944bb827a04b42b044af890e124c26343d387a6077224dc505143d121651184af0bc20eaa22bc9c70a5d10a606d80df087a229c01b803b003a006c21486bb07ce1372229c4f5144510a645380df087a287c25d8a25033a1a642238882884f115c2084405892e207a1e9c40503461d7a1d8c5cb09f905964e984f281b7007400d803b143a01f406d803903be059451688a3143e000c203849b0a56151c512819d0d32288421585010a121064202842903b105965168a1d00fa036c011801d006e006c01d83d31146287c01c80250006077c0b288a3143e00e401b803b003a000c0ef86890a86121421384070856159409588830942127c32f840f08060bec29683b082cb0fcc0ce869914421764441849f082a101c21585090a1e14042078a29092e100c4128335073a1bec38489cb139a26ec4e1853303ba11ec51184e309c2181c0b2899d05a2114c20643d3945a00dc01d8039143e2894344800d07a6228c00e800303be150c203842b0aca04ac441849f081e100c38081d90a0228822a9c7a50819151e50f88a3080e14ac00186890a8610ac2b2812b080a100c37d81dd083e2882202c1050809126e50f849b0856288428085090832107c0ec853d83ba0e1439086db0ec914ee2a1869d0923169c2cf445388a2114a20aca2b084e1c1c4e38415092114e62d385ab14750cd610083348a6f393c1708e50866b0c1c16c8313066914d650f85750b061592299c95505f514c63ce8aa30f3514be383881e8a5b1dc43be87628a571d84570875e8a53210451d45279d4a080c75345138a4a23fa26ec4dd143912be5118497139612ba282c1170242158227dc51f092d12ee50e83e7097513e62f485e703b113de1c3898a89eb2724279c5250c4d125e3f2849689e319d4569867a89bf1e94499876289bb130455784c289772874355845b098112e608681dc896f178c2f081d8895f189c40f85e30bc21c040ec44998d12116c250440b88c612821f7ca25029e0fca087c3ef021e287c2a1846108161592229c2e108a5112e0878562879f11142258689079d125e3f181d8890b228c50f803b003a0a4c2038484892314844e3870703b21f8c40f4485943e077c00686890a860f4c1f78565021e102e2b9857108160762240ca230c622b44314447d92820bf223dc107025a0772235c59715861662227c49f0856041c0968385089d114e2d5895a88a31e8c3d28a3a889f0774373875e889b288c51589c9129a189c2f185e1070e076438188fe889728940ce825d08931a64223c4a1155e127a222c88b10f209ba221c6911441110608481dc887f287c21585010a1207640ee87270db61d82215ca1f0ac62b0c2b044298e02100a213ca2b129a1c1c4e383f5082b1f9440f43d587aa288a207c109070a07740c7875e881b26ec4e18a3a88171c84204c7010f250ae615b8a830571101e4a082fc880b063c0ee4403904e2bac4104401835a07720c0ccbf030233021fec79515c21e4a1dac68907690fee377899f11c50fe60ce8a2487ef140c0ec87210dc61d821faca2b070e0a6a1f9c19914490fc63f585e308c610421f7ca1f0ac615bc2b043ed8ab2157414543eb8fd207621bfc20306fd01f603e843f14450f562ef83aa87a71f9423085e908210f3e1da825d04de116c44584a087731c841dbc6e10ec10ed643c846909410ece0ee83850df61e6a1d8c31d063e165a1d7ca1f079616a42b543ad903e05e441243ab9446272c31343a983f2174c28084fc874f) (ReplayFast.packedGroup 6 0x2e9201ccddb007237723a4ca250ce62b1c33b4743944210944d185110c0507de0fb81f5073628aa3a0c0b3015e075a38ec685084a129238dc28710e209ba38cc707073513d61e684f48e2f27c413545ad98ce16b463443fb87f628a238ac009072503a60748a1c8777077c39283e50775099e2d282668e27211c4268a3a8e230c0451646cb8d962d22157c2af17ad110e2218e9a8e1f110c74c470d855e2f62122c24516e91a6634c8b848e171bbc44288088deb288431c86068de70a1c37788108dd732fc31e8cc08daf288431b85090c151b566ed88351bb91b4e00281da8da333f40e08cfa8d9f33346678cbf198232cc53d8caa8d9b363c3d48d908c4f189c51146b784d6297c13946af939a271c51581f505ad19d635586708b2f1a0c339431f929e0c7c515447f82460b52168c37b06950b16516831d05f50ac6211888505570e1433a81dc84ab26744cc8a3a849f20c44168a3a8393288c21d83aa83831abc51281c10392288c35b8a1c848f05640ab81d6847314942cb423794520c34159421f85a228aa10dc1df07750826510860b1576181a06bca230a3a18dc31540d59b1e087c6c8400b8d9a1b3c104821b0482305c11c82b10556002c11b8247049e2fd45f18bf71746095406a8ba517ca11fc5b940d596f22e4406b8ba517462f945f18b81170603542568a1c81af2e7c5c58b9d17662f1406b8bda85570aac5d682c501b22f02158c2c501b20ac45e28bdd00162fda367c20d18811b366218c5485cf083461f424185ce1b341578bdd04820ac45e346cd97e60abc5eb8bcd179e2fc45f28a6b17c50abe1208bc317820954121c20f1751090610782ab175d083e15786cd0d9e090412186cb041d1b3e1228b768d9b1a645c346cb968a0fa45a346c99a12001c68546c79a9a00146a746c38d86287470482991c151b0e70488a71c151b063608a291cda24ec73546c19cd60c3c73646bf9d6e081475c42c39d7e002476042b185562ecc1618699048e2e3a155c2b10d7e091415546bf8d322e2a35dcd3d0e1234fa35ac17314451aa651089a10d37143c3014699970201f45c144e597c62f9427584e503b91a560ee81fb03b51a3e1e3856a8cff146c2ce46758dce1da2333c7630ed20f2c0b781dc8cc7220443d8a3a8cbf18e431b83848cb3000432c464f8f56193a32cc1e703c1195e20f860c8cab182451046518a1e1822174ce4f05d23942327c7b103b9193614082870fb21074378880888b311641e083ba8c47049403e862302e519265108127022e1812321c59b0c6202640ee46418c4a190422846018c022882318c5970242166a312c6450c920e1230ec6b10a3e165a30cc98b15ce264a307ca2d06360c0a2b2c565143d17f64da8a208be7287426285950be313440ee45ef816a0a4c13745ed816a09ba2f4c70710511796512814b027206660de81988bb3027c50e45b785ba0b7c0ed40a78146029c0eb45b3914e28722d1c7bf0f8a07722caca1d098a0334260459386aa0d2a2c8c8e3145110064148401103d163e72789151ca11636425884f03b90c3e1878a2c8b170bf4516457f94460d0419f81728afb32fc0c48cc08af713b42778a3a8a8f106c250452d8b7e16f451d43eb8fd60faa240c72703b100de5128689006d110e74a8e97134903761c281dd0db61d9a063c59f153e167201dc6890ce500e6422883f03b900de512854308b61aac2784023922e247451d4021890e120406480cd093d00761c28762803731b46414019806e00ec00d80190042031c01180eb0072111400e8a1f0886111c00181df080e037227dc42f0c59132e55084ca897720a4555882281d703ac50e44b7944a150c33d449b945a0c6c0db444b92a20cd221ac707129a0ff2207ca2d07a70c740db419b90522ab441340ed87a6103c24f40238896008c511803b003a006c07686b10876066a076c023144603b42e38a2081db008c511844b1396006c00e803b004200640638a1d01da1ad450f8407082a1a4451043d594461ac421a85e308a5043e087870503b1066e51189cb0a32287c313862907aa17940968a2503361a64203842a8897008c24d81df0006229c51186b10876112a24dca1f003a126c4a082fd1459126e01180210036006401d80c703be000c50e80ed143e126c3488a208937288c35a88a3089610cc1c281dd0df6287c14985310e4210e40ec842b0a022882243c10701fe127a242c19b1449112e511848709f61212177c2ef1471045608a844a890f288c4e583ad104a207c0ee8701021a12dc31644159446287c24d84bb0c5d0fde2a4850309f90cd617d8a2c84f328b418d82fa83a30c9413c41b785f628b2087ca2b138e0e1c48140259cfe080474040238036007450f8443018e00e40108025004600ec00c81df021e287c00181b7080e10ac50f81d10a1228820e8ca2d0afa14cc4538a2d07ce14b20dbca1f0006287424c80ed03a2289402a81b70a8613c4230847f090e28b414c828f082a101c2a3842b0256159429583f701920f4c0ee83850b4e16ac36d8a29116613e419a867905fa279c4f6830b0af5043e50f84430036006401080c7021e289424c80370076111c441457d883e28822bdca3b040628e22baca77033514b60ee86fb07fa085417d4499943a06f4076410f943e00dc01d810f0932220a087c037007600e400e80210036))) (q (ReplayFast.packedGroup 6 0xd2a1afc5fd06be28a2449c8b505fa22361868a28807b00f409a8034911311b43384887917622f40ec48778b8e2882439c8bb10db1c043d647c590e22022307ca250a861a0c33c4399861a183a102c877040a1a4c1cc47c19c5e39123dfce2f1c810cc67118e0106611ede6ef8dee8de736ec6e846d99b763732368cd951b550aa61548d7e8d9735ac6bf46c99ad63612363c6c90d8d1b066628cda8d7f331467046bd844632ba35dcc99195d1a5664c8cb4841b083464145979892318228acc4918b50cbe17b87c51b2d0bde15486d11b010aa628a82a905ee0cbc69a45158d7635b2154c51505521f04679451586221efc66e431185ea1edc66342f584461bcc658422384461b6464d4223841a1b2c642420d826e0c446374137826e0bd462e4137858e083462540a38266289409b8597143d017e0f780a300ca053402f422184461ebc3dc82210d290ec62a688b903f2148428383b0884f1f9420c81ef0bae10dc21343f783f222f42f383f688871a4c1028881127e26c44fe432d8d7a1452107c20f0659094e1078bd304a61b045f542c7841e0b1c35f8bd4804b009422146c38d86110a3f0c0250fc1218e36187e090c3392c72e485f9c9a396a42cce4b1cb5215e7148e3a90ab38a471c48539bf20ce2428cdd71bd5213e6ec8de8909b375c6f4484b9b663722423cd8b1b4121066c68da0903b36346d14819864e35da12dcce704b52056674825a8fe732f466847ef997633423f6ccbd19a5002e0058c7a865b2f4c163420f865a083c5d5432d974e2efa161ceaf05850c2675682c285cf3abc75942a79d5a3aca050c0a118c5002e050800b18c909061538c4c81431fb4173832d061202841208c148fdb0a9c62947eb854e313a161ceb10585149e751852688873a4c22147e19d22110a387ce8f0e1d1f46746870e804b39a401246c39cce009234cce630d311a3e730868e8673381c19c43339c0a0cca227ce03089e1b0c707444f889e386a3e2cd7d0da31aec6b443279a760c9a18bcd39062d0be669b82f88d8f34cc17b46bb865e1b443638d310d763502363c6c71aa11b466ad8d5c84b733e412d42e399ee0b8a156ccf505591b2667882a8865f1f0419786c919de1b4467f46c98d9234323e0ccd90f7f330c3dbccad0de7325c36ccc810d9731ac188cc5905eb083462342c797d2094a106c6c1041a0c4417a8c0b17ce0b1a106c20d18711b065e886bf974e2eea122cb3704890d0e59a824485870d0c16186bf1d790b0e1618ec486870d0c36086bf1d751b061618ec2804b009473e86c11ce500960128e868d331a6473d86c11ce11a660128e848d1f1a3c73c86c11cdd1a3e0128e8286730ce43618e128673113c70f433386661b0c7084333889e3872198c3310d863832198c44f1c310c9e19383310d763522198c6c71ab10c9e6ad8d64862f0c5c19386bb1a8d0c9e3638d56862f356c6b142f985f20c5c35d8d44862f1b1c6aa42f99ab6358217bc2f705f21aec6a142f98d8e354a17bcd5b1abd096e12d82f70da2341a17bc6c91a350b8e19c82e30da23412171c6c91a2d0ab619982ad0da2340a156c6c91a250aa619882a90da23402154c6c91a1d0a9e15383270142304417c42a7841a30f2129c253062e0bdc1718c0c84a7083461d4245855a1a6412282a904a60a9c365467f9cea0c7c73b460b917a141c2e984fc821707e4098811f021516ce000872b0e061b622a3c2810de5105e140899f0de510460f78417082111662d2867e8533116414c85b288b3214413843f1943e16a4347439383be11620f0c00103ce0782166c4610a8d0b264e38a2b139627341d38a2284cb07bc1f8415b829e056a130c265143d05ce51182c9059a05ca128c1bd04a10016002826085f70bec51640098642002414883928953128c55384a88c1328843058aa90c111ece35c800912a622a45054115822a287a073c0e701d50ae615c8a288853230421444f189e22892167c2cf145518be3178a228c5718ac51146078c0e2882302c605144118b63168a228c5318a451146c5800e1b122b5c56b143d1eb600086d8840308044ad47ab91ca28a23c8c90114551e364848a2a8f07240c51542038406278a38fc0050e3d1dfe47f8a2a8efb241c515438d840a0e3233bc677144919ce3398a2488ab07ec22a439791360e5a3bcc00103c10ffe00183fe83ff07fc45942b3856628a229fc1fd0a7d1dde0f7805e806b077c01a42bb857628a215bc2b714510ad615a8a2885af0b5c51542d585aa28aa169c2d314550c061808a2c8eeb0bf451642ff85fe28b227ec1f909f905de0bb8a2282eb05d4511417b82f6288a3b9c30314591dc64748a288acf159c50f45618ac2287a2b4c569143d158e2b18a1e8ebb23ac5144759840a27f23a5c009141519e633c8a248e1b180c510467b91c228a2072c0e51439038e0718a1c833f067c51241a1834228920cec19d1449131e2638a1c8ce307bc20844c189822872261c4c31439175633d8a24898b131450e42e58ce22892157c0090725090e0fc85d5029e13f428f8a22840f28a449c85fd0b21028617280a117da03645f18be517de135c50e8bcf17a62ef41218ba3016e2e92050c70d055e2f3c5e68207055e2f3438680a104862efc5d382ad0d32091415482530d960a9c59a8a4d166d081e5dc8bbd040e090a050cba30142) (q (ReplayFast.packedGroup 6 0x36610780d904a5163631883e7143a06f451189cb0b1928365068a20949b0e143b24a4b9ade360a14ec5090d220a72518ca31144529261bb84bb073a1bfc21881dc948f10dc0ec4a458d1a093a521ca2b043e2a1416a4a35906610c44124a199c62390a50bc8a30526286450e4941854e0c22357c2390a4a285a326cc951939163651185190c5e04f42cf42a383860fe2086cddb0b1a377207fc10d01fe20320e8c62d024e189a082c811020a20220e3c6e10f59053651189cb134624d451340cf944a02ac067826d050622140e381d1029e052c0a68a2113461adc4518293143a28b447f83db054623fc51689c7146e28ac18d81b70ee604ec51a81d70132082c0fa89a70b410a8e4c782a30276287c0eb85a904160db42cd8a2b063e07d43b987791282290a151ca1d144a23fc1ed8a2d00e201b42c581b7146a0c7c18d89af0c8628ac50f84370a8a0e1a0e8c0ab04da0a0c5118a2d0d6e228c1498a1d11ee10ec51589af063628d43b941c7944a02ac067826d145a1adc47f88a30526287450c814f14ee052c0a68a211346289c0e389a3145a271c515831b036e1dcc09d8a1f03ae250428485a5041600040fa87790d5e159c32686f105460f140ec8a29117a16420e3c991131e291450f85090b4a082c0e88773128209842b386930d1a0f140e381d30f15291651089a3144a23fc51681b707f20c7c18d81a9141228ac50f812d04ce1c342a2841d070d290e37889308f171e2c4a38a3f849e20a250cca230392272c21d89e0819f289405580cf050609b2067c0cf144a28fc50c4a41829605340eb4a3f8156228c1354a35923a287a50cc0ab13e609b24dac79715b61e6248ec3cb12821d92324c50103b1033e51280ab145a28fc48e8a7702960534510826d1346289c067813b143e075c2d285090416000414585170c9210740ec83e5078a18c418f89b50acd247648e8a211345247651189cb144a02ac48e8a23139624d4510491d923a2882067ca21144a0fe40d480cf1412287c093812d027a283c386828b07d20f9420e8541006a28d40ec491d9446289c13888a3123a28642198aa3076528fe5168a25015604cc51f8a7707f228841368965120a28ac18f87071346289c2798a08947f28b451f8a21134528fe51189cb144a04cc0558a3f1442289c13888a3143224742198aa3076513ce093814109e528fe5118a25039228740e183f9147b288431b8a08937b28ac71f853710b2391c72b89bc946f271c1b98a2a946b00040eb4a339a5a1bc469741c7944204ec50f81d70b4a00042cf8517038d28c62198825021a18b216cc2db05b128be41480f9103d289e14088850899286e37788ec89ff13fc27e41c9939610ec0e481270c592866511891d0866277250bc08b0b3d280631a8a00942b077415586e714272a743b34a1187ce2872507c5a50b42166410585328a3b288c31b851c941b143c50f4a0b943e06a43288a20838f192420e81d88287050c0e38a3a941328840d486550a12287a503c4fd03b128160978654940707741bb86fb1055280631d8a3a93ff374c6f2406180c21dda4fecde51be927ee21c81d893f30a4c50e49f7944a070c4fac13307e527ce442897093df0c6c3b949e9811e021c26149e38df620a40d1879c93b7276c4f0c3771049277e0de83ee93bb0e140ee86fb0f39276e556843312a12766140826c939b158c0488568870324e41c049c1956e15924dfc2930d6d26f643186990a4e1f441538111061126e62878560936b25043b942d985b228e24d7c08d012e130a4d5c2150d6d056e0a78a23126a2ab40ad49a98c7207724d3c125059d26960de8a1c92f715042a281d892ef327465948a5914a28b24b8c7a700da01bc29883df0f2e25543b98a1f1282199a3b2c76315aa1d924b5c41d0ce12596516831d120925861f384348883287421d8825075a1104263491d944624744afc6390c592576211881292b7045c30449598a121c324abc639086618b24a4ca1d114225224a8c37703ba1bec4144949943a10ec1f384c091d30f243b188e9012e2a942534943883219c249bc3cb0ec602642b243bf877e086a49aca230a3218dc31749318ec2024c3b4444d86f20ddc211844c925f0f2426884a692530ddc0ee86e7101d247651183ad0c5a18dc0ee4917943a133c21884c682b7053c0ad8a22922b1bbc4d9880891ff23fc516490f886e19c2484c883079a241e2128691094124165168133036d240e20e8604840f081c183834d1471240651281a50362067247fc133064a06da103ca290dde143c10348fb944a06940d7819e82b714640ad48f79446149421d89d30c4d23ce34488de91d7287405a81bd01c523a604b80930945239e38680ff0ca91d7651488a90eb923964d9870a91c71a0c25b451d8a3a18ba470c68311bf150c33e48dd863e0c6c3c9467785ca2b1433b48db8786086a46cc54f0a9a076246bc5510ee923564a385ab0b35233e2a5854903b1232e1e2821a8f8b10744d986ef0f8923260ee83850dfa1e723aeca290eba1dc4374850d03b922e63b881950b2122ce286860491631b8c3d648af8846181c086880c915b04cc50f868304161752455c30d11490d7e1af8355132122a6488891303b900ee0998a1f041600ea453c0a9007922963ba8a730ee507960f2877882a705540a981d6913707a43bc45fd86aa) (ReplayFast.packedGroup 6 0x75c053803487770f942a283c104350e4e2a283ba85df15141c942e99c9e394417482ee963732fc3238cc08973074431684b910452bd61c38af4963320d41bf45118a22287a580c2e105e228ac0ed892316012c5e5658e34962b10840ee4b1394560c7416a4a6194c214c2588c07d103d2c3e03e8822961b225440f4b0b9396265a55fc6a70c4d1e0e515878d157e1e0a584c04301cd2c1e342842509412c162e789a3132d2c0e4d1870c9603000c0ee4a578e0a1eb2458c895086905ee45d88b082ef288c0bd8a5702ed22c639388b095ff28942e786830e912a5e51281c103962a5c33b4afd929a0a6a2f4c8950bd12bee0ec83870e0a1c9c3d649319262289257cc1c10c5d0ed61e683b495ef22d457ac9c7132d24c6352860e8057097401580e2921f1b346cc47698ed224c40d181dc8b9311bc48741518b92054451145f1899e17c2578c3e7098903de07a80f714712ba650f830d1452143c49e856295cf1aac47044f7939213da572c34713b1232e238854b07c6232a56ec0b5016e175256cc9a3144d29fe3788a7d0f5928564a387a5136926f650a880a90a7289423489f10e911fae22d85d486870d0c4de46c386861b0a363ca7f10a50cc67108a7f06611a3e1a1868e889f29fc227425984b21faa188ca330d8d0be651982f8848b0964122831119c10c5e5198316903328cc40c424184b20902050c25901410bde12c8a33048a0bda154c24504b228cc15446bd84b2091435e42f584b2091417a432f848a0964519832f1b552b4612282590622336a106c259048a083209bc259048a04da163c259048a0b1a06cc259048a0362111c259048a088c65a48638686218a012c34300491f861a187e08d330d0c34c48579c42215a42ace2110a90cce53f8332867329fc6fd8338959f38847124acb9c42389a562c46108ca07620e7c37106320a5c0e782ae8ceb19d451247d983b21f643708808958304e409d81d695771b3c6498c9c954b287c1f883c70b522a92323c64b0c8e07724a7c94f036d2ae638181c6956f202c56a880c8fb31f5c3ec81d8955727240ccc99f03312a9e50f856b154b2ae42b242219b1e08846c84aa1945a0c9409a81b6942f21d450b4a9b87ce25343c94a978bbe288a54ac43310452a4e51189c90a4a18ba548cbe509ae2f8a547cba308be2e923b8c8b511521dc233fc8870cfe0762546ca25026606ec0d04a8b8d22158a544ce4f12563942542ca25037a02740cf4a83848a096409b85ad00352a0644a886a8c5318a4564862694fb1c8439281d88b931724510467f9452267c372859087a3228c44a80da801709646218a7d0015096650f825914410d0e33f8a2c848b09141e8834294ff37fc4458dfc94fb0904050447388e60f84465492d86360b3a495c92d1256077237cc6db0df21eb205fc28104e9020e05f808303b129c6237847303b129a6200867a92af255c5114a63831e05bc4144a61834605c44144a55898e0224260492f89a20f244978aa50945257e511842f12bd289e3788a17884a202250acaa7102122ce50a8aa5116517ce50e81dd07ba17ca182c31d060922ce51086371165285651086370a1a1952509c707121524ee49d89f2941f287c49c850f085527ce1878a28935f07a44d5418b8ec6062c3b0412d8e1a04b4303495994421a444ac49ab83ea1de2049c0970126127a26eca1d0876137226dc34d0695136626d84d9147516362d28519051511561c28a14829b05345114199916a263a0a6c9c90a39015651280ab00aa09aa087ca130ed1033e18f879680ab28b451280ab019e287c451814d11f627d402a826d05260a34148828305020a1450e888508aa28844d181990b1a28844d181a9143e28245358509024e05042a0820b0a8a1c3413c841d021e28aa2c6ca270b1a150410585450eea0c3c48e8931135e1b84523445588aa268c5104455944a28b406780ab090a287c105819f00aa0a4c148828d029a27d447d88a3015609b41418281110a28840cc8a1d050a26ac1f3877314d211545138385123916362c68a2c8e171e9c48e421d843a076a2c6c5a907b616842cd836d024a0c7c515877305b20c1c5218365147111562d2836d0b19066651489390a1e1bbc38583fb0ec210741e2888680ab28940558a2d019e05344fa88fb1146287c1368283050209ec14289f3110a285c02a8a211346289c50485a5024e283c14583e70416066450e4055945a27d44518a25090a067c1058055037a28741f3843511aa16341d9837714e2295453084311336209422a84db14c529c61d98a5506f129b61b5834a80bf01ec02f4a6b943e16942848261153a15aa534ca5514c2094a531c4d90819163651582d9037a28741f38a2d0b1a298c4aa836514ce1dca531c58d141e25545314a67860e28e2531c12505a9285e51280ab1452105c49c899f0dde0ddc2d2850b0cf605040948a0b14c527d651281bb13e905364518a2d144a02ac50f8a23029a09b41498283143a10ec47b8a17145626bc18d891d0ee5053651280ab04da228c14189f3029a2882531c28b04161212530c0ef020e130a52fc5a503b9278e40f89e3105203e40ee4a5b939610ec40f4649883a192252cce571cb214dc71e8e4294ab03ec06484c294a7390c729460585b20d6c1bf44fb944218e421182539442181455b8606841f288c1c2865f09f5)))) (q (q (ReplayFast.packedGroup 6 0x22143f3881095bf21c440844738e5211ca3beca2d061a1dca397c72f0e661282249c49315be1df25e1c131026a0dea5e0c28d04f609ba47bca230d6223da46dc46711b51d2651285cf0e912ef61568cc919bd2c1654c8e30932b26544c546f58dea2c12519c42517790ab651982ac862328cc18842e394660b8a40aca331029096e519825a85ef28cc17b42a994660aa2197ca33065d2efe514835505752ef64d18808932b2b344ca40cf8636033a5ddc6070e1a127c044847a964b28842128b24976f28940dd83f2816702cc02280348c1702d422f89488053147c3054027804e00a435a4bb59276062c5d9c3cd143d2ec644183cd09412ebe4d187cb131d2eb61928334874b1f4c1d2464d999a1b3c375864c95f30fe42ba8af8938b177c4f689c513212eae1c282ab07961d9259ec3df1679191e3238a20951b274c21c882094bb28945468a5d13e92ea637d882f033518c61f386ab0c611ee66c787b91b212e9e6658c930d752e862a18a1e973f24ec186867a966b273459a8568929325243588a1c973b1cb41f2879295df28ac3bf8aef0f212e6e009800f06f52e6641980c9104908767278e51124a2c0206acd8f1b22035410e4b978ad62a742b44b958b4a2e4452f4b93856614462888a20972301c403a8928971f288420e85d70e192e3651a895097171a043458a3a971314841fa476f87be16a42cd46438ede190a5c3c9f10b9e2b9a1cec37714f610cc1ce4b85813a2872016c02d0575129e253849f08f22e12260c43709812e1634b819e962b2c541bc4acb905e2b2a496c92d14552e0e2d285669703016c03385410a06147c5ba4b7f80f2294212fc5d704bd2df62e985d703b1168e6c785a31b212dee28486370b4a14fa291c52309f90cae515832b074d2de627084e70add011e50e8293008e00d4060825c946733b434b8cea814328cc0508a7518bd02860508c7494eb319c6348a7518ad2c067278b011ca12dde23288da96eb221c5034b73844e27622c8ca290a1e1bbc33d8aef0b212d7e35286b116be28925b8c09503b92dbe05580da96db09d4142827b14712dae38481f50f250e9e515836b074d0efe39483be8ba317445104b6988da11c40ec4b67883619c25b2ca3b0c7626b43034821903e2b8c4104b6390ca09b25b0c8a3114209ac5afc0b514392d7651089a30b8e094a592ca2113461a442e98b488aeb28942ba83f893bf277c5124b05825a077241cca231392171c28e89a90c5d14a641c8528959f287c2d2850b0ad12b2e37689bc94f70ddc0ee86ff1051215e084849e90ab09f413947f3943a228426e47ed8fe61fb465f8cc1196e32ac53d8ca8894728a44d0859081f7128c07d84a0840f053c542404f809e081a15ac2b514511b1e363885686730ce442b42f986722152156c2ad05f128ce0508c7690af2b2c42b444f959638da193c44f1bbe37ca18bc31714660c9c6bc4ac9862e35d24ebc3171ae5113e2278ace866737dc19940bb817202ea22fc0b708be28721b9c9d706e6288a23cc0b708f2287234bc697144111de05b847714391436037850c9573019c59247718ee228a233fc67f1451056e0a8815a915f22bc51045c98f8e10742e449af844a26ba54bc7d3160928363e58ac892ab070c54b47eb944a1aac3f544738a8a11ca0d4c1a9141a15a2459c9550ee51a7e3908ab889a722cc51041c98392288a262c45b0d3e134c26248e391c62892439c7e310e522262e6841d111122ae4558a2c86070c7c181447f94560dac23f42ef87c20bba3f4c7df0b9105ee3f4817a87270f141c94b0185e62c020d0c1a1144919de33b8a2496b7172c280854909f90e661cc8a2c8ccb0544105866507e5165e12c859684cb106c21c826481d3287403c80e896b307040de86298c52288a5abc1bd14452d564e3899496a7228c4508895143a02d41384b51934626425a7c9cb13212d3618a8a3880a328b43ba81b700a20c4c51c4b0593e22c125a5c3c90ecd2d26280870c968f11a435285df11e506663e589c703312d1651084250d221aa25a1ca2d16830c343ba4b3f9bea0cca0aec35703b20574414450d8a1a28a23d5c7cb1396209205dc0bb03ad1436454850d0f552cf62d4859c89ff025404485a0861f145c27f42b5856a0aec288830f0ac52c2e0a78a6c9593268c2e38b0a949f2884564870c81630a4c13a40ad815a02c40eb40eb943a03a452780ea96771b1c42a4b398b1e28aa528ca1d01d229442824b379bc22a665678df1089d135e07e84d71439129e2528a99094d297e2d48a5e8bb717742ed81d8966b04fc0ee4b3397ca2f8c07e8a9114392cc63538a1c93fb374c4fe8332965f14dc2b78a2a950f363c3d48d908f6f363c5438d9086631edc1984b2d944a150c352867889031ca42404b2b87ce1e5a594ca1d113a1302558ca2505ca2ac433c462b8c5a2af431549b7936e2882593ca2b05be047452149438b8a10e44a14b1d88c610642e28b1c964b0d5c4b54ac995921802591ca2319521bac6598cc89517287c1e68a8a942f268c50b42cf8afa060451c404d859e013416a4ac78a3625342cc8ac70b392c8651086910dad178e514850b0b21167e2d285190b3d05960b28a228757288c21c85e307552c7e3ed87df03b12c763ef84390ce1299e1858a668d9f333c3678ca9196506860d08a5d07e513262648a1c814f) (q (ReplayFast.packedGroup 6 0x13a40ff4aa99552203a4d5c833104d2456039806d162920562308c108beb08c44d540a98bea2fba023c0a9008d178603585e117010c5e40a831684b7096c18b4819902a2062293c25b10310b9e29382e6854f149c153484b922a212a5e2c9151b892ed648a8dc28143028460142e399ca0b8a5c9cc73172522be1a488ae8f1f036c5e2478b92a61e3c3c5437592760dd25d6c47717f92d5e2e78b568137026c50f486d8f9221b24fcc46913f12e4603f8b9093df27bc5164b87861a2ed223ac475170d2ae65d68a2c840f081c512450d80e6143253fc0591571236e034806b14fd1ca639488da861f150418748cb8e4a232a262c4c514390a7e288829e8623318c18842ed85d60bb41ac48e5850223922eec227179506e650e80f7037228e20b2ca230bba10e43528164961328740798b0898d7089c140826c92b7049c4ad492192423942021c0430202097255fca2308762afa0f8c1f10ef1316603d80e295a310e44b5491b95a20c42178c2f11c9d135e48d8e5081cb287426b80e4985f288c4e986a518b1273e4e78c2e96cb332435f45d196ca1742156c2270529091612282ac98d30a041a3826c8f3f1e9c1ef879e98cf04fc3c84c6582ae0dec35b401b80361a52631cc9315a12156113885498c32df45d749418d321a3c4a04c5d886e132262dca2313a610ec3588c598a4a18a2602cd9b18092d9e3528ab086872c5c1a14b658f1a3322387cbe502022f8a088c0250d1e149c38782e702220b0a488c6e70f421d9a2cccb6703b113be228879689db288421284ed09de2d945104089812a02242cc40d583fa03523c6c6eb195518f665f8cc1030b061431e46fd9456244437e878c830f32fc6608b1b030e061436947b9889e391a3d7cd8f1b221ee43d7408f811e1282487c90f180931566c18c4e98a7338c1714c5198e22e4a627cd9918090f2644183c885e30bc47284c4d8036327a35dc01b0d75312e3478c498e1e044254cca991ade37846c18dcf188f36646028dbe9883337c15642f38036327c65942f185e20bcc0ed43c9870a0f2261fc37713ba07741c28adb187b1b9c38f46258d4a1632082c6ef133e041204dc5a50a16159a01ec045013600f20dcc1b904b90e46312839094a3142430449b186b229421dfc3d7077d26b64d889ad147530ee0ec8889886e222261cc92915521132368c6cb0da130de3708a5682df05e40b788108b87170c2e281d8986b20cc55b46ed8dda23b2619c0db156d1a6e51089b30d3500be1f9802f090930c655e859a985f1ab43a54b57944a05442e38b5707e530b604a849e915f28843488959115e0772615ca250bbe2cb2614c1bd016a0fca613c3c709a212a2612c51f09f92e364508b8c922f0aec15b89b7122d308e37f84ba9843289405a89f6983f287c2d285090ad530762f884a8952b20cc54a4c118bba304260dc07d12d5306651089b3182f143c5274c15816a277a252ca1f0b520f1c2b2408f811e1292609c88b10ea09b2608c43916cd2ff622d846917f921b6372886c899710942654c0f9676216231ec63d03b52506012870f1281303637288729817022404a859a87931d941e482aa9813268c51040ff869203fc0ee4c0791061f6201fc36309b5006600c803e85530aa43684bf38112127a490c91b124228ea5f8c467078612825b0c89516c1248e49181dc8f5f1ebc0ee41b183620fe25f4c70717d12506293811112812fa6450843b13a620823e8c7d102210d361a6835114712a0e3808530816f2fa405b8a8286872fcc1a146d197e21b42122c0b717d20912425cbf1109511265f88448855302dc5f482a88d7b02dc5f486bc85eb02dc5f482f495a302dc5f48ad0841b02dc5f4820c826f02dc09b40d9816e036200dcbe90035088e5f480b70445002e5f4800b191e329a293cbf30a4d04465f98110980b2fc46d74c0397d2322a5c9cbe9190d24565f88db08997220c48a44c7943a1a9c2f884cb098d024e0498794828305043c8420984122e4a600cac512851906383878c872319041c88450807f00fc01a4bff8be212aa5feca1d052609aa5fdc34917d929961368a6504e52fbe1a48bee97f30a4c05a826a892728ac28d8913092526a631b89a881cb01e40724b938c0e18244db8b92922f144438645f38e8209aa197ca1d08b6228448b85f285ef2fa45f880b705ee1b443db832e97ef2f2447146bf8d7e0ab256fc6ef15bd2fd63e98b508f6f1edc6bd4bf397e628ac74e89d51d3d2fce74e83731d3d2fc66d287cf1b4d1b3e65c86ce91fb04941b988fd148527e623b845b13f2036a502c141140918f631e818714452fbe2fc871d0942023c23d4bed8e1a11ec3034beb8f8e21d44064be998fa054463f4abb944632ac65b8aba97cf02ac141826c97c32c5c7234bdf8e561cb40ec4bdd945207b411b46c18d820c425edca2903da0d5415d4bd988ce1cb41dd4bd78dfa1e625eac17103561e0a0d6c179035a1e0a5d3c15115a629725d2ca2b0dfe1e0c0d684ba963f0a4c04f826e8f5b076458f87ac974708d413549f5944a02d44fa4a8f816e28745e68a91026d0b1e16380b797462e9454780b71439174664f8cb3174d05460a885d114492f4e1f388a10f3d2f464eb8d86900f220c212880697970a0404f82709793172c2e681d8858f0b1c06c8a91179d2f1e1e1872910f21d9a5e2c26f04d6) (ReplayFast.packedGroup 6 0x279c0658683144106e60138ad30012271c5d78a2081970f34065812b01d60a1c5874009804e0c940db832b11fe1dcc0248cbd0fce27c456989ed13ce11fc50e804b0526027c58f8bc1050a06e44b78963053e0c1c1fd8a1d013e0a4c0258a2b064a00221fdc689019609740e084f109120f346198415050d0a7e1418a29082e1bbc418882d053e1a045c58547124e331a14fc83114521bbc14f41b9943a2c7c141809f17820a4c19281b70ee632f43f381b9050a287404f8293009628ac1928307001214b20dcca2908420fec4cf86ef0d02142c2a340098012072c0dc8c5905b600cc670452d9446272c5948a20853f229c29640999186026414f45678b52159a2a3c71b0f1e093c1bb83cb0ebd11fe47f8325197a116c67886ab09e110861928a2907f6267c377850b131e0a1c16482110f1d0cae1958bad0d120c9465e804908fe22ac5d883cd110610840958565095202540ee86e70a5511fe5148ad316890cae19589f1064a23fc65e89bf143a33c435584f088db045c2b3432d93461132195c9f1137e116c50e42d18dde267c6488769078a221c2f14027804e27c2150ca2303963162143c8310a59009e0138231046632ea0aec9d31529009e0138a1d052609ac23b89bf1212288204cc32d1189012649d8772804f012422d8689130225cc5698cd3064a32f447f8773036e175449d8bc303821a9c51180270d12116c613815c804f28ac04c85f506d6048c4518cbb004e09aa0aecbb1079a10840958c22809301241928cbd11fe05743418a2082bb1aac2784099944628ac19585f50e1232ec40f815500fa3322024c4770ca619a4238865d08da259c4c0897312fe2b4c4f689e7064a1dcc0db893b02622f0c024871704da228c1438a350a8e28a415083cb139a15942df80990b7a093c3b1815d0a022882150c3250ee628d449d8cd319e628d419281b702621dcc49d8aa10bea32ec1508ced18450a86150843b14b61eac38488310a5a0cac0e442a194460dac0aa847f05420b42679ca2b19da308a2a3c5470dde20c4417852d0a162cd44764c2386ee308c0ee459193661642024c04906f933c63418a2099df288c2ed8abe983b116c344812b183933b651085090ad204f43044c7d8a1231f2582cde1160a203a675c4250d3530763448c1c99d324e428783fa874b173c4f883a48b2328a449c859099cf173c080c9a3195d039650e80e5020118664e3861899cb220c1e6852a8a0728a449c8503117a0fea5a7c5df169d338e51581231625220666c8564839b22040e6452d905a0ddc1e5852c8af315e42b24b518b9e2d42413c8270e120b224cdc3c502551d6621b8386839b279c4cd875880130dc40e6800899c328ac09182d28f871a2422d84f08ebf1f0c3af4a538f8e2572407ca2b1c7e14dc52945ff901e17fc4084cdf840628ea66ec20b06690ed621283b499a7334c4558cdb14421a0c378832519b210945458883079a14242b2875f01320ddc4d187cb10252d262e58b4899b7082c55c4cd992761dca554c44d06ee2aa261dc3571875334e514832514862884287854315151ea609a87a885ff24ec17f4cd18b76093a667ce5f0d31046e08d8b128a5b14b42b24cc994460dac09186b4998f142c33d4cc5870e295a661c709103d2dfe50e80f116fd290e49e877285bf28ac08d82df148532f610581b699770c9455087a9036d135e26b8e4e98b3287409a813103ae1d0462c45f3852617ca453ca2900e601fc2858b350cf51ea609881d680930124453421980960a4c3d4821897fb16fc29680950132093c5fe4cb58b9e1a0c3394cb1917e1a7a657c99115e62632656ca1d01e203a2339c673156619e2653c4690ce5329666482e2992f18e432b4c7193ae31c21e1c4650785040608081da97eb0b1c64b420984122882571c9f117e90c7e18f8a2c900f2b8c4034c9b9b3a212a64cc6c10dd6288235eca210d7a1bac3604c978b2e3142648c6ef0ec11dae377876a8da335ec36686d0991f0a0c5324c8d84f60a3c1384b23993a2c8a645c43b104932266448b1498c70d1c63145b586ee16d41274897912e2744359874a99131b9c4de4b298b8e2eba508ca1116511a1e4418a3285cf279c343867885870b9c1614c87904a2b6c4114c8580fa03aa63fcc7f14411e661c2879884131094342820899070f941c3461d94461a942e08b06898328741f388a10982252430e8b68807b00f41be4a9b810e1d9a4b0c8a112c11e3638388a115351afe35f878d04891306355854d11b22da42604b7787ca2dda61ac42318690cce6f083328163027c0584c819592361a2d1c1090991035606a85a28f330f7c3cc4c7f884a1a140964b079446146431b8b0692bb20cc4ae49dd870a27741ef89b4955b04f40ee4a0791b2281a2accaad0ab115ee5f2857b17c531f62e089a90c1108e646c81d907ca1a9411c46418b8226a430643099456271c32042a7854e0c22429ca250b9e1a144294c7b8a361e4263cca250b821a942ea4c7798160772583c559155a24d22d8cb23188116be2d785b114750f0e44183c3160d31d656d8a948fd71a143f54c7381b21452638cd8718df36745da4c6d844e318e13e8a649703193c5c047f3943a0f9c35887f29823359c5f74aef9456274c3838aee980737546f24bfd8cc607fa5f7c6c90d9a313a088ce5302212f2e15f89169703))) (q (q (ReplayFast.packedGroup 6 0xdfe1bd8b6085d70bac0c4837e84370ef41ec821a838f29f40e344a3894628a24c5c9c716aa2b344c54bd3842e08540714b8b82a20682396c72d10d20e4c50f472d8fba225443c872d08ce21aa5bbc3e508692dc6219883313961f2c63a87aa96cf2de42b44b4f943e233c2b14b4b8d4a12da594c4a901f62dc2589cbc3081d2bae11380b08e3b11a443a8685084a2c4c38e439f87ce25341cf40b7816e287a4eac31905b10dce1b989d51455202e036807306ee1f2c40549a5914608541fe47c587d20f9c4d280e28e6301f43e245fb8142310c1204287850e287a013c7310dce1ccc01345bd8b7a2ff2054c5fb015116fe2df8a2095a3307450f4a9591063222122c20d0489281e14988a30e0e0ff2111ca95144908361068222882b016c20a45478f52151a453c20d114d194e3298a248cbb19745164a0599da287a49bc937143d11fe23f8a1e8f3301bc3cc49cf997628b23b6c0691989190e3b686428bb322542ec45e7940e287a1cdc5e7073522de45b8a04932732d451244af88b612ba195c32b14491f0e3e18a248a9f153c5bb47eb8fd628924c6c7cd15a10b9e1738a249297252c4e7491580ea24523e4c7c9186d22264c98aeb131918ae3158a228ab3288c2ac862e85ff070417f40cb927e032a339c67314491f5e3eb8cb0902b1f3440a45538f9a222214cc88b05310d0e5148e2d068513f63d185528827104c27e4b13811e2fea3aeca29116a26843ae4945861a1dca100c94504010f4e5168caf07a628aa587c7a9081d13fe27f81dc9607298c0ee4afb94be0a2a537cac1036d0b5e4e3882885a728ac16b8a6f05a5176645188a10bb209c257bc6fb07f92b9e50f8689079a158a269ca211342134a56fc89b15812b4e50f850115152a560de8a4107e5295e4e98433104102064da80810ec927ce2e787799342263a0ebc77903ad068e44a89c70e0e1f74517417982f2068c3ca40998132288249ec93d13e5295649d8774946f28844d18909084a2c9423384630fb1285e1058774940f1a4460f4a058dc6295a4f0c31f0ef9258e239842903b124be43c892e92ab05440a78388924325345e9491b8b8e27241c4439b8a920e6a462c41d04a5039651580e503b5230e51285cf0c1d229e1118c4085a321c4514899f12722b7c08282d090ef22540cd486d94421a0c3c747d59452079c11b47c5912a115a08dca2b03b616dc08d47bd96221412204c89508111eee2db8a2a8f1f2c0c51046a98d522882251c50f094516ce1c381d907d616ca3b4c7dd15f51d8650082548ebf1f4c50b47599342221c4cb46a98b9e1a0c354471593421c52283c5cf03b2221c2838a068e2b1f7457b46d18d3a1ab4127425791ce28140ee402b80561eec12b464d993a2aec65c864c8d6b049429286b48d7f28843488c168cbb002450f45d1884a220c4094223858e096462f8c51193e088c2e88a208ca723645b34641943e150c5354619879a24e42b640b1850202c22fac5cd0ce115462a881b68393288c35381c881f3032407c8ab68be729f443645e38f4e2d2a2dfc2f50d7d1646655891a8ad3248472745478166075a296c8830599148e516831d0601142e6b386d089fb10b433844f58faa1f12259ca21083a3062217c89919150dbe2d68a1e85ff01f425f80e285bf05445db887714450a864e4842f0c65095612a8cde837328741b7836b144610ec0dc421987962a9a03dc1d113c1012e2c88a28805728043de825680130a84510800900561f2c673402b80f628ac1508a2104320024192890900562884004807b0b9e2b9a015ca1d0096255414987cb16a20dcc16f809f143a28ac015825d01e60d64072c5b703e60b5a03dca210d0601ec21281f508b6287414984770542288410c8009064a03920fac883079a127a072ca1d009628ac4d187cb169e2d4451183730246072c07382df009a039203dc4771456288434182a10432002419284b31446048c3e58b51146e0b2416f804d16261c240fa807b144200242e78ab311fe183a03dca1d0096072c1ac8b7f01ce15742db88a300fa01ec00184030f520ddc17f854304c112ce1508a21134600243e58b4e8837106c5d844af8d5623ca23fc883079a12bc370847e895f118434488cf158a044c2b1447f82d21d82220c3870c3110864458a6485430a8451085ce805b00b41594415870e148a1fdc5090c810e6e46084fc85430c94150833486d30a441b4871485430024150432b8d12329a150cbc3175a00ea14fc37b0be5086610c8a210b9d086651086831452109434d41cd889221320dcca550881032e34581cc8133107434d40338d06143c2b4402794be1592004c09900121a24013832b0fce2b4c4f689e7064a32f402488ff036e04c40cc89c7145222ac1e6812b050e06e450e804b05261c1c414882300fa032c019874101c6070410c84f1118222fc5624219938e2ebc51040cb84321e043b2409980121a24013832b0fce2b4c4f689e7064a28ac14f8cdb15720e6409a8133026201241a383cd110604ac2b1828703722874025829301960a844b1811311a62adc40884250dc20262150cbaf14410a7e5148ad3168906e644183cd0f8613d460e84b3096212bc20140cb943a0b244e580330541002619587e713e20c9465e80490012032c00481b90e0e228446587590735032e50e8293013e2c7c38389c713da) (ReplayFast.packedGroup 6 0x31ca62fcd0d18be2e4c6778c4518e52fd650f8c430b5a2fd2403c6ef1366201c2654ca38d2a2bcc3f68abb1a1d2ed66cf8bb4978b367c5e2484b9b3e212a564cd9d17892076564881c99432b246c449d793ae207264fc9d71b110b8e66582e29883332c62045fb8bf63282613c5fb1945002e2fd800a814302846504af38142328a34ac0a1001502de05b86948b2f02dc64f42c7858e165a12cc2c704b1036606c8596916f24ec18f87728dbf24e445b456d80e615b22fcc6df03b108361068cc4804f009c50f40a98bf202a22e1c5c315e506b602c81ac8e3b1c745104c1d97be309a0e3c06b038d2fde5fb8a248b97172c60e45bf841a16fa675cceb14412d1e4f88b468cfb150c34e86810cf91e8e43f87a28a4323042904bfb861a341a57ec54119f9269603f8bfa87b30f645144925924a28aa4c6cafd14551e6603687988edb01743b64217863e085a323c31f1349153e392854e8b8b17144c6459580de191a093c595024d1d6e1e5875b0eae2aa245bc50f11521bbc4d988ec8fb71c9c3ed88b695031c8c5404d11934611322b6ca5f0a1215b2685c45b179d2d3e50f8683169d250e3f2894284b717ec66b8d0b1946096c6298c930c99343e629825a9a1b036412c46b9944632a437586b8882b170403385490a02105246fc9f10d06170434f88de9a17002c65187ec9a131c1c16b439f8a9a1aac1cf4c99944210943c7456b86261dca17ac2f50ad527f66bd8d83121d0d0e716884f167627f41a147a38f46138c0ff4b97972e287a5f9c31f063a0fd2419c833019a321a34fc69f143e2c9259ec94d16791a7e2308465070e1f2c34f81d88a43148457e4bb397660ad2558c08717e525b64b689671561278e2a18a1e87ef14841fb480b91462174141c28304dd1ef662e89e28c1325343b7826703b903263e581dd06ee202c06488228b23097445187bc8ad732642c8413d9442287c34185090c1204f42b546d396661c3c36984e49a0f24ec5d9852a8473253411c46c580821572346c1c111850dc634686c4855f0dc41574d0596fa1722681ca1d013a06f45bf4cdb944a23643f5476d80d6125c3b64ad7832e11dc2784ab5943e297c2a1868314d607741e583af0ebb1594288893b0565175633c8ab50ba9143651489a1116a1d740ee8ad70a19317666d8792984b1c8c4ee46298c52288a602c3cd01f511e623c846907e52c46008800d068e0a52579c1d90a023092537ca6f14592aae2e387cb15551b2e6278c050f6e1b2a56cc14f10a6288245cc1dd0a1e268444388b893e71f2c56c47779106178a057c0af16221dda4dbc9c713e51e5e4db835502c10e2e1c2838b129a0f7c464474d8e761d343cb4ae398ba28721d2c3a515e62b8a55ec76f157a2cf2680c6970d06067a67fc293016a089c13a4cfd8a3e0ea24dcc93b061a28a450f86911371191e03f86468ca32884348865099f71f2c5a84cf987b60ffa266c3e7099933de1418b1e981330244064cef98ae16b46784b9d992619325c4c88b04d9085e1f4821707f928e65158b890b650c4e18983191471240e51085cd12052c3650f83c1154d2bc6383894d173921063838b0c83e728ac0f982dd05a5207640e88410f6e361a0b5caf11439058e28f8cee81c7058c0b580e28a2b0b1c28a4cf58876133645084cc98cb0a4c6324cf387be281a591ca2519ae2c8c6204cf198be3142676cc5305c62c8c66a429f97f208c414f4ce1863e32d266fc7e70fba2fe246fc6a511bd01960328776999b271c3e58996996f0c7c18e85430b3506be0d781bf147131562a18a1e982b289435584b68f5b305451246df8dee1b7c3d646298d6210ec31446b9996e3332351c6a30d7228ea5bdc51916f52f566bd86cd18a912ae21284aa979322a448541ad8d1228845e4850f08321c32002ca2b0dfe06b45ea800483e307c450f4cdb811a1e72669ca2d063606da668c43b11320eb2664c1dd135210cc31941d194461a9c21d81d08ac3287c1e68560998f28842e78654998b324c2df4cbd94421f4c4d1871c876f220c1db48db917e1c0c46d4301863e0c0265dca1f119e2d2649c850f151520f641e871e957f288c2ef8abe95a3287c2a48ad28ac70e1c4c541f1879a158a0f1c1e303e10916649836f04890ee65a48a2087430e8466841978156065c05a8a1d145a1dd452a830d143e1a241e6852d110633941dc86e7119e2b425a0cb41145919ee49c867a98ef287c3418a0e8c6328843418098824f18c463b4117822e049a65cc1d914fa153a65ac20b036d049e0938654984b25ec6124b4f8a1e2d3a317c72b0811189e31780ef0c4d2ae65168133157132c611385fc817b02ac05e8908955f24243488425155e07d2653ca2d061a1dca648ca1f079a283a645c5a907ae1672644c07100da287c52f83cb0ac931ee37f8837105131d61ed85a906d90da60df832106d124864508707145e207c1c2843714fa2482492c92518f5316651589d30e0e1e42261ca1d07ce2284358843b098530de123834a85db0bb407b4b23829e28846498b22871b069c1c64c2783b21c043d64c1d9446147c35289a90ab1306651089a3084a181a60bc1c10d4a0fe25fec93b063e0c025fdc3770df61f1c43b41eb945207ac16e891692af255c1c24acd8bc20762251c88713422222031c06300ee1dda1ecc93909450ef6147827704e1)) (q (ReplayFast.packedGroup 6 0x268c63f4245962a09121c6c3cd11061d8a085c1f9021614441aec9a30fae2e3c0ec428986160d74144838c8bf7002c3f68c930bf50a864d482a096bb359c6bd86cd18e12d1e1c8810e966335bc5ea4b218622243a3dbcac90f6e2f1258acbe509d62f8a3bbc8830eee023a585c38517ae0772582c68300de01fc63e4a9b9af6320454d4185830a181a487cd711b06243a154c6cd055116566608595197d2b5e1bb87cc809b26441b9804c95371b346374837906e2802046c08d15350bfe4cb82ff01ad2b3e3eb89fb080921064e9843910811fee1bb87fa8f9b10743e68ab687f701bc03f83fa8eef1ddc3708ac49567271c5d74a8b8e4229f445288cf0a0224ec5454a8193461f2c40949b7916a125c4db401b80363102519c20b03e126f63658dbe932f288c4e9851c82a7077c0a94979940215624b6c9330ac925a60908c6690e7173c0cc88ab145112de65584b68caf26a432b4117822e239c0ee42e3989a0b8a3fdc6fb0e3d1fe611383551615004e0098c628caf195c0ee47a3989e2f12347c8910f4519ee234867a865b1f2c196467b93e219ea15dc35b05750b8e6558cb30d1e0b8a32cc36f188100c632c803117951c0e6b787028e930dbc626408b93b62ea41fd40878116021c2b247419b9e2c1225bcc4d096d1c9e626801a8e0732845da420991060822362ccab19660b8c1b7868f99261aea0f8ca1f0a1e07c230cc50f0c3114366248e5f0d1d1416037807300fe1432122cbcf01b2324c64e8cb3144228741228b650e1e061a00bca1d00f203c42824015802e005450e8359013e1b1236ec72110e519ee3ee8a808c83227c3a5416b8d5605aa312c7cb132d18463a48a248a471c9c370876c898f2de459784e90ad112de6598c4089571f1c226432b8276214c51043058276289410589f1060a0cac50f4219943e24e45678a5f04320772182c13b144a173c51041f394560c6c0f942958e063172139cc75184508fe35c8c950c9908de6b78c9e84131a1425541b98cf628a20a3c68311960ee40ec4145832e11dc25b4061893e0334315401f9442018400f87210fc61b844d185d10eee0dda030c061144a288405dc0bb143d03262a1862480c31f8c3eb8a2b00c2288c1b5814f19621b843438a2081771a0c32040af9276148a03bc4330c5501863f9860b13961c8438087e3110601841e8819b0a6228bc1c289cb0fe6220c03087010fc601a40e387ff130e2c8450f40618e021f8c000805d00d201ac37081c717f61dd44b48ac11a5a301c119823f16c202ba00fc7d7145600041868d270f96007c18288b30e02272c6838b41142e28745608d2d143e08cc55e8b6113b6207c057859f0c2208fc5ae401f943e349c00f8a250a8607b43e586f1061a1a944b688ab060626f42cf8abd06ed007e50f87d714560c3469380611156285c4598355044e1f2c0008b41194e01dc13e822708be007c5af859f01762d1c6908a24817731b41398a1d114600dc0dc8c3680ef0a543958b47144a04ec61b82bd181a2f6a030c7cb1a4e0c343eb8a2b00022d0410580bb1682082c3e58d27061a00042ef80c91a4e1f5c51582370f9608cc0088b4104160004510868500c21d045988ad680c3177c5108685061a082431b84251346304c519834901fe051c0a286e50006245c2db806100fa01dc2638a1d15660cba030c061197a09ac451830318b903265608a1f0f5218943448b2d11661a945a3803712ce25cc55e8ad7143a2dc438081dd0dba032205dca25060a2b0409c80bb0466287c4598c131a5e2af41198c13144a1f2c0a287fb0ff22d840cd47fb8ff625e45ee8a208ff71f2c36e8145157a08cc6098a2516c22c540cd88210b3e1fec30d88ae9a5f28cc510423780022d046968a25143e1a2419e81510d7e1d0c11b4d2d82b22b02693c7d714562d04511836b1a5a00041a0815315b2007c51082951106349c3708a329a5b32c43e586e10d0e2882408ca210b9e3262064c0c906ee0d4c4088d2b911609ba694ca250b9e1faa182c13306090076602801c950321e454046c99ae21b22693c05d00d6125a692c1c1033d144e4e485129a4728942e788e29a4302e45604b9980da2e641bc42a3944a027415148738dc621ca093ca1d07ce049c0b545b58b6a289268fcc9b0f6e212a62fc4af143d02960528ae4988b0b1c6778c4498a3315c62f4bb598de2ed43dbc7b71b052c2650e829316112ffe23a8a1c97bb10944574b938d2e1a0c24243b789020edc0ec4a75943e21c422e83cd0d0e10943488c1f0dce2ffa4a2c31b1289249653387728a9b14442878a2906aa2f720f8ca1f127207c2014c54d0051248e5158791124a248a163c2c718a22e4c53a85149a3b228c1374d078876341a68dca25016a070c1f94c41992628845de8c410dd632ac35d4d198b8224c24c5c8950f791d2634f87488ddb077445486ec911f125c4c5486b911e21bc4354d17883211842504d1594560c6c16949ab886226aa50dc9391435344e06c8037179d16d634484b68b5f20c42d785b49057287c49c882a806700cc50f47138e26297a687caf31575341e450882099231a446484b4f8a2a1aea415c3c5169d1f7e44a87df105521063ef8840984b22546124cfd84622b043d646bf944210944d986be99970f3443c8762998b289434f85df05c917ce2f981d881b303646288b9314ea) (ReplayFast.packedGroup 6 0x218443185371c79045e5168131026a287404f8ae480f338c4428401580f228b45158a1f0d060c742e78117145a28ac00a831d0669045e19a8133041619ca00ac1f11452005403c811713da28b451588ab13461f2c61a831d0416046c66c8773143e082c3e585530d06048450f820b0196268c3e585cf11421a0c03f8509172e2ab459a85b90b76093c412820304aa114433181ff096212b44564121870a2e3448e89cd0a0229f208dc9ed13461f2c61a8a1f0196232c450868314560c741b9896f13760b24671870905c2071c61d850107522e5c09085bd070a11341bb81dd15aa1c7a08bca2d1456045c18e8334822f28b40998b6680f328b4515831d066a01e451681f1145228ac50f8015001222ac3668d671b96310c1208bcf01b22bcc3f08a1d1af61b546db86830a6e38fc72f8ded1c5a04cc10588a519aa24f429388470b9e1f2c4d18449186a213408a8b3b18a621645ae89ff167e2f8472b8699004a0b0c31e85dd14ca04f44428c89089903ce6bd86cd108d01e65168a2b063a0cd451681f1145228ac50f8015001222ac3668d6700f2372c6218241179e036457987e1143a027c6bd86d51b6e1a0c29b8e3f1cbe37b471681330416335429388470892213459d8859114a24f42e787cb134630d407987cb13ce27b45168a2b063a0e9c4b985dd0e121c5c09e88a3050e20a2079c7d1054e18f434c8e5717c22cfc4ff8b5d01e6314a08ac24101b22bcc079c04d157501e6515807912ca335203ccdcb145a07c45148a2b1c7e14dc6f68e2d002a1b546db8a1f001235ec6218241179e036457986b90fc222ac6b388190d9a211c2248c5316ba213c59d88591cbe27fc59f8be11cae1a6401282a71896203c7188b371b9e36fc5ea8d6f0b62324c64e404d884a205454583fb07910056515801503e228a44d78aa10022273a020c3ad03b900565158965008200542e78a1f0d06150c3394015945a03cc5158a1d039e072c04f81f11452268c3e581230082173c50f8683063a2dcc00a8b51132e01341b982d502360b6c03c8cad02ea0a3c0bf860481e701045118a2b0b9e287c4b2893081171c0452d4041945627b44f3808b022a07c45148a2d143e1a0c2e780150246268c3e588ab05020c7408b879b032e200200ac7cb000628b450f831d143a005404f80f3008201f40738543114604f41bb8827190d04563e5800303e228a44558a1f144604544e58a1d013e03cc2ea89db06ee228c56d8c851045257e4ff894596762cfc42fc85917c21f44402ce57028f0a9c34c863c811728ac04581f1145228b445589ed13ce045409189a30f96173c1408a1f063a045c40080bd0f35045e50f88cb1142154c4d187cb13ce27b43418a2b06e625bc4dd82c905aa1c2417081c71356076446781470752140409e87ff100a2e5c1c2871f0b7a045a400ca2b145a22ac4f689e713461f2c2e78a1f0d060c743cd847718291e6e2a98683145a2f5c3cd8509025a200432a479b914228d45c6838507ba1e6c380885f028d20064008805168d217e4008805021d04f650f8a05153a04f2193cde1064d1efe3df8e54889f113c42f4925889e3922431cb1710bd214658b8e48905737546f347ef9ba621423f6cdd31bcd1a5634a87ee8fc31a543f6400b80161fb23e8ce8910c51d2674487e08c7b3a243e84605924a28b202bc0570c090d761ae8a20809b32bc0264147828e288231dc073173116be41685ae814b2c3c5164011802202922b6c07f0ad917362e68a7e8c5b2d2c512461981b21d221fdc68307f5185e348861882d705ac50e405980b220aa2f1cc291449144e2898a2a835b01a40d645dd962628b20e3c069038d17565828a2083cb08940f245978baa2892290c94514590d0e68c8a24816f072405b420f8a4228aa0f5c071134907261638596822b154c45087cb0b9e287c3418a230392272c353843b041e2afc4af862d0c76280c1ee83cb0b7a0ffc13189330eca045453e408b850207c45158ded143a027c0458b7303d6259466a41eb9af628a45168a2b11561b3462182410d2a2f3c06c8af30fda359c649864d1032211c64e8e891b961b542e78a1f0d060c7472f8c5317a2326c1a18ac917aa35bc0f587cb0b9e1a0c51689cb16e22c145eb8883183211542f186170ffa321a0f5ccab19662ef4212863d030e150c0f5893b0949022e515808b12ca3352045cd7b03e228a445586cd1886090434a8bcf01b22bcc3f68d670d7220644238dcb0daa397c6f68c5317a2326c61f8a1d013e288c5b889cb13460a042e781f1145222ac50f8683044e0d542ee8b63084a220c04583fb08aa178c49d86f10e860aca61fce8906862b245ea8d6f0b62324c64e4b67943e288c2e086a708b616d2169c2d305a9017e114805e90071a9c22d8b668fe3287407980410b210bfe51189d305fd021e1c28c3f010e26d2045c683079a109467287650fe2200c3d3808a8abb28742ae80eb07d2281a63ec449109d177645188950bb92cc66b38b3098e330446df4c6791420ff2556cb97139a2ab20f8ca1f0a86287c34181f098bb225468e4c49939a239c50281dc85a70dcc66182d2986f0f345074bdd884e336a4cbc9cb19f5255e51189d3132e255a5ebcb63045208943d481b69797173c2514bc58872207a5dac52119712d9e1ee84d119e929fe2308a7e898f2d9c27184c696f3))))) (q (q (q (ReplayFast.packedGroup 6 0x106a20ac53912da28ea1cdcc5707350fee6df80e6874f0e141ff437f957a04ec09c837f13b50e8e55e81dc8743227c4a5439b943e310c2d68b4e872311a44f888f286c7243c6df41ff89ae131c2b4824f10fa1ec444881fe86bb2534292846a86b304e40db434d9b9e20ac36a8025967e38b44278b3705f2009208fca9b1bda38b45988dbf0daa213c6018b3b167e38b4514853710c638fc5f08e571b96047a180c3771529039e7168a291b961b5442689ff1b9e2cec59f8b3701cd0bb623184f685d71c3c17a42db8a820eda16bc6ef12723392164c45b0d5610c426784cc858714a434742b19c662492154cd7b05510abe5ec8acc855701d40368a231396125c2198a3115b612e214bc28f0bd90a4629b8b3884c715c44da425f9456253428940259c5a28a4718892514b21a6431e8025054d09562d2846d0b39086e292894d07ce1ac42354203942e2af20fcc9cb129a1c1c2928387121507c606284a083970f7c1e8843482cb288c5158525129a05941fa41c78532065408741b184b231120cecbd90b8505fe4e5817e832f272c5d74189984e2aea0bfc7cb132105d671f8a2b145238b429b885e82bb268c2e389c90c49051e14882ae81ef320407b413f8c7a0a9a08cc437023104f60d281b0826b28940a58bb68263272c5e241239b9e300c19982f910bd0466237825e82232f8472b8699109e2cdc59d8e31089e390c088411784c6077208acb7d0e2903ae2808c48807b00545168115007a316c0754115944a053c52e40eb802a28945168133081e28aa01ec03d002a28945168133064a06da01ec119002a289450e809d0386287c3838a2d070604cc4fb819d07de054434b8a230242274c01e81150f8e225439180ea822b1b546e58bcf002a287462180d9144a027451689f71646335c6868af30386324c3268c531af6320408c838302660fbc5118a1f033a1a5c0a88121007a2cc408a89ff0096096c07980f7109a069c4808ded16e62cfc6db894f067236fc6e78b371cbe103c48288a51c7a0c8c08b87b90e4a1c8443081231c5a38c41a08a591c8632344a082e91ca5048e04c83a315dd00f64e98707007a1f1c4a787231315048631b8a50823f1d044a04119802a28945168133081e28aa08ac6cd159103de3668c9a8187187c310881e8147287c0858933049d021e4dd8cfa8103287404f8b08802f14045cb40158cf6287c00b8015145a00244b0404d9142291c20240178cba2f3c686804d143a072c04f80151cbe28b46f681f11c5a28a46bd87070146173c4e386d5175e33ec43987cb134623044f689e71ace1fc445286cd1276287c621868301b22bcc3f081191b6e30d408a8819108e112400b871b195a0bc46e5884d167602045ae8c5319aa19b4337810b02421f3453e40818f96268c61a85cf138e2ebc50f868319f6279c4f688c1117e1b543838dcb13fe2cfc43187d1054e18f434c8e5717c238f418e88f911ea337408582d70f9a224453e81d9010e03dc0404017823236dc6bd8015014621cc3668d67179e343451689c719f6310c06c8af30fc207c451489a3143a229449d8a1f0f9630d408a8819108e1124341804d03961c1c04f87f113ce27b436a8e5f1bda38b44518dcb05ae21340858b3b196a19b418e821719aa38f400b8c5305e2030a08cc0a30b9e00544e38cfb143e1a0c45288731276279c4f687cb0e0e287404f83d105ae1ffc3fb87fd021614ac2aa886c8217287c143850907422e5a07bc5090d06268c2e787a50722183420e88cf172e16e409f824f04a9039e718844f10a229643e8814681872d7442c89ff0fa22cfc5f088048147287404f804d002a28b40f88a291156287c34180e70fae1a7c5b988a51276028c4518c5d04d61c6c061834102161c9409040a3943a027c51689a30f9607c451488a506160c1c00a89c70b9e013450f87070396208416b807d106a028c19f834106762f0c2ee857f0c46253419a8119023e1dfc2ae832306b20dec4bf80f705d6077c4628af48147287404f8a2d16e609b444286b7052e323400a8707138e208403e87cb05ae268c0f88a29114a0c2c455893b060e1a7c2e7804d143e1a0c09087250246287c06585cf0d06082c051813d13da0a1a091c94f0aba03d407b82ed069a0d8c58c8189198e192412941218f96268c61a85cf143e1a0c5d581210a12256c1cd835c8243287c341854b043604f422640eb945e1ef44a8870b0601039e0f88a291156287404f80150d061f5c34f841516e6229449d85c514fa04840ec40c3846208cc50e809f06f6151c02280c301cd013600a8c5b03e201345118997143a027c5168b73145222ac4528a1f002a187408b8123114631741358233046203ac617412383e228a40268a23132e22ac00a8a1d013e2dcc4528a1f0c3a045c3838a8d15150486467899b022f24ec383870b022e228c62e8ba30e360ac40ae8928822f1c1c52b89d3073a0aac3e7888504d9013600a8a2313a628b40f88a29009a1c1c19a831f063a27b44f388ab14aa048c3eb8a1f02421a0c20a8287143e1f2c5b88117190e10e453e40eb943a027c03e843901d629f406181f90a8d048e50f868314461704284851d12d2196c5cb41218cd217144674117870a0a1c3b28c87078a27ea026ca23145a07c45148a73143e045c3e589a31156012461a804c823718f41534025804a) (q (ReplayFast.packedGroup 6 0x66c0ae802f12e625fc4c18a25011221e458e802b041604e409d85b9031e2bf406e8003126e0ebc0f8893b0a220d5411682b305721bc40f4808d158202b439480630ed21eea06ecb1d12fe0372015c02f011227ac4f28a21144621e450f83cd0d2228b40cd89830b1624ec5c38ccb005603ec23c81c1152609e451540dd90f20f3406e819c81f703ec0e341f1946e287a0e3c8e903b9066e51485bb144105763f98a22829b10941bb85da8223297c30b40958f963442017ca21005e287c04a8a21143e00bc1e686850a5a287c01785431442173c342815d145a16ec514801f017632e400b8ad10a02089c658893b127e24cc1d7837306d60d142e58a23051e2d6c37d86a50ca626144598b6103361d2c41b409594561a7c4844017943e1a14310842511060f0c4d181f50fb2025400b40518dba32ea014c6dd0a9e00a424b8c01197100be0ae8a21005e01445158a1f0d22258450e87ad041629ac0ae8a1f144200bc0288a2b145a16ec5148961143a28943d6820b098e10a41e686910222164c1b9814d0e4a29f45b08883080a10640f8414d8d2202f420f87cb106607d2088ca1f0d22253421288830f96268c0fa8ab706922024084802703ba1c1c3cc40bd96c20e2a028c02f144a05745108a1f0b761a441e68a290ff2109444187cb13462abc05e81f508862adc1a48809143a277c084820b14d6009c0ee838507be139c311402f9442288c2e3802f145601440a681c116be0fcc0cf820b0aa90146511802f145614940ae894d0d9a35ec66b8d6719522ee412c8a210dd61a5429388470bda06c457986b918a62f4464d8c57144a182c1078aef1452287c62185ad0a2a31342d88d6f16621edc028872514fa2b3c1d5889f07a21a843108111088607fa028cd671442335c2f68c5717720574512802f1446171c51589c9031e0e1462185150362287c2d68c4d0b6235bc6bd825915e61ae46298bd116621edc4a6852515de28a462c87070536182c3668ca90dd61a5429388471936277402887990222077411381c680c30f343488a23139214942e38883122201840ee83c9167a155c64c4051929a394459788f10f3100be5168a211446171c512815d06c2007c01786371396182c583862b038210e40cf8a1f12f61552017c3610a6e05743668d7b19ae359c6548bb904b2288451186eb0d2a149c42385ed03622bcc35c8c5317a2326c62b85c7144a16ec4e5860b0fe6287c62185ad0a2a31342d88d6f16621edc08882270b260d541a78367031e189439183d103b600bc1058a1f079a1a4421287cb03ea09344a880950a3900be017805109091896510815d145a0d842dd8a1f144a288c3058ca90bda1b346bd8cd71ace2ee412c86eb0d2a149c42381b115e61ae46298bd1193614dc2d68c571886145462685b1166235bc3db8111079a1a443f98385077a082c08788828aab1a5c535418f944610cc31c862a821f0d5450f89cb021e137c3b186f1127624fc5df851d05c2169c52f86fb031e14c444f88910ec10ef61c282270b260d9c1a783cd005e189443c8299077a277453385548c4b043c3b186f112762efc15e871085df0bbc0ec4111943e16b41e68a210d22310c0ae8c5719ae2ee46db8621084a220c3e589a30daa2abc22181f51b7e01b458a87a707be2adc4048bcf09ce300c72f86bd0a161bcc19986230e46009c6f6820b02220fcc0e0835c8c47137c4da8953049d1886441832c86c328842dd8a28869f0d3c1b0834a8bdb28b45118c210fe517764e985250d4a3322166cbfd1369057651084251106057434283c31346287c1e68909059a1a7c5158a2d063627e466c8ad1180d0576510815d143e2abc50e89090d22289444184250f5a268c51684b908362fc443385bd063628ac2588ccd0f922df21dbc5bb145105765108a2302ba287c484869f1456283423f893d13dd05765118a211106109450f8691121202241328bf102ba28ac516831b0b790b6e50f83cd076e0b6c56940899446288450f8aaf143a242422f8691084a07d451287cb11060a4c5168ab901b62fe425c8b91099a126c1f9831f14560704292808910710576258815c8bb71b9c54045bd943e0f3465a8cd915a60eda2c7c9ad10190a8629286b10541062e2c78a28822338b471f81110da90186511841f0c72018203bca1f079a1a445118b1d196a33641308ad3094a12040c589a900ee07722ddcc91143d102e20c840a8b732d2450f4291852238aa2bfcdcb0fdd156645182930f790aae6078528811722843f1808a8083288c4e5849705560102147ca230d4a153c2ac424d844e093453241db851e076a095c88312762fec09585650dce2ca22acca2303b2176c28f8558885f1f744e5842e864b28b41928133066915de4f8829301b515a63e58b5489a313442d48cf88abb02843f04555863e1c422a3ca5f0a3914a671f8e2d145237046e7882b167e2f8472b8941101e38c459b86d48a272b0419a4021916e33842b285130042297a236c46d03b112c623384b08a3b1d745cb4513916e15dc2b242ed90d2119c1764275816a0a4c06d41db84ee09d2021c0fd0086076a264c431099113de3db84d78fde251436a89fe899b08cc1188a6e898f08cc67e44b9827204ec14f40fd943a03f407444b188c60e1a256cdbf069911b6382851288d31cc45e942db879a151416d441b88c6) (ReplayFast.packedGroup 6 0x2f6434888950e462c74535838513ba14c45518701076607640ce811307e101d6511806100ee023c03a8a1f079a1a442dd8a231396171c0c788950e461f7443c886906be047c1058a6b070a14c43b386fb0de2151a08fc8950e4621e423c81c1160e0e144ee8bfd0ec501de030811f02ba287c2148a230a4a1a444e585c7031e2c740ba8077063e066c2a283bf14d6077437f8791035606545e3419b870e11b20baca2d063601da0aeca2300c228b44e585c714560c6c03b411f8056288c2e380610fba0bb45118061145a272c2e38a2b063601de43c807681bb1fcc511408d979e28741b782ea80eb21e450f8691079a102c2e3875f084a268c37386e117e21f644bd85c3022629ac1f8865680c3287c3488a25145a01840158cd71bda397c6218bb917ea16ec71685ad01ba314c03a808d0bc6082c53580b51842315c3668d6704b22bcc3f0852713ae35ec5e88c9b0daa372c4268b3b017a35bc59887b713fe2cfc01281751b9e271c6df811f039636da05ecaaf179e2ee428a84b7114e272c58a811e811b2874557407599ae359c5dc825917ea2bcc3f08527144a287c2d68c4300c2037462989d70b7638b41e686911cbe37b4047802b1572315c04680b50526178c13a8cdf037a082c6e58db70d0e29ac21286d513462abc0fa84490dce213461a8bcf01fa297c27288a7160203b403a408d943a02f2030cd6719ae287c2d68bb917ea310c5168a2302ba1fcc6108c570a2a31342d88d6f04b22bcc35c8c531af62f4459887b70d9a1f8429389d7193600ac4e585c70d2216ec72f808d0daa066c45f806101ae29ac21c897a80c3288c5dc802b011a28b472f85bb143e16b40ae8a250c161fcc3668cd71ace09645fa8af30fc2149c35c8c5313ae35ec5e88c9b1886308462b8515189a16c45988d6f0f6e1b540cd85251182220c2e389cb031e018453e843916b20fcc1058b3d038f05340ee419b9bda38b44278b3b02ea2cfc6e589fe82bb335c6b38bb904b22fd457987e10a4e1ae462989d70056288c2e389cb031e32a42dd8e2d143e16b41e686911886289472f8ded011e2ae462b8515189a16c46b78ca11a3e066c13a8cdf1b6e1a1c36a8aaf0e061b9c5e7884f14be03b471e8dcb13fe0d344a28dbf02ba2cba0cdc7f3144505765f78b150d7903b65168cd30636082c44040ad91060532046c5bb1bda023c66b8a2500562ee40568a2d1cbe287c5fa869101da0374629808d143e2aba046ca1d0bc627d405a820b18ae29ac6e5815d138e02340e5811e811b287c3488a6b13461f2c046856882bb310c5dc8515143e1b346bd8d6704b22fd457987e10a4e211c5e88c9b0b5a38b45158e3f0a6e043c25b85c7032d047e348842511061f2c0fa814d10660772087cd671af62f446b78b3109ed03ee5dc87f3151e12da076c02b1446171c0cb40dd977209645798c930c9902b6512802b015a287c3488ab9017a28742f180b5052609d466f820b088a29ac1968425134607d425284e709d230cc49f8933081a028c4ca81d503a6302a05eca1f155d02b60158a230b8e065a04bc6910a1e180a047c5bb145101d63818e3d12bd00be03a802e811309ac06d87e7099500be2e382a08057288401580bb144200ac342802f145a02244f88097003e02b40478227196202f41b58a2b176a258420c8a1d01ba222c53240dd89420f3450f40bd944200bc0158a2d011202b45118943012e007c4bf854f0b86287a056c089005e00ac51084610cd21a7c5158017044e0d54536802f011200ac5108a2d08c2025c00f846512fe288c2e18a1e812f00ac0178a21012e242450f408f8c421094441808e812f11844fc8669002d022651085bb1451018e127858e805728840158a1f0d220f3450f850914d610ac49d8a168057018c5108a2d005600bc4b9897f1302259c5128097144228940178a2d143e02b409c813b06f60222056c02b1442287c3d68a1d155d025e04b820b027204ec1bd808d0ff228ac4b08707143a1e0c05a81cb16c2100204bca1f0f5a2874557408d943e0f3434886870c4230d4212888303ea025c2738ab1094a009c55b81c50c4502265578909143a21a45fc4063944216ec514402b805e260c4b38a21144600ac31b8a1f0d22142432a402b945a288c017897312fe260c4c08a25144205740158a1f0e4a1c84610818f0b8610e4031820b027204ec1bd8b6102620eb43bd83a280c700ac03187231bda28840ae819b005e28b451285bb1c5a1b3466b8d6714461bac5dc825919521a542938c43058e2bcc35c8c5313ae35ec5e88c9b1b96287c61085ad18ae145462685b11ade2cc43db87ef167626044b9872112fe1c942e18439190e260c2138bcf016a220c1e686911cbe29541f980ed03822c5422983cf192638fc29b82f710b214a2031c02b005e287c5108a2312fe2bf40448b1d090100ae511802f12e625fc4c18a21143e00ac0318b1d112a063c0ce83851505018e01586cd19ae359c5108a230dd62ee412c8ca90d2a149c62182c715e61ae462989d71af62f4464d8a1f03360574516802f12e625fc4c18a25184216ec62b818f0b5a145462685b100c6082c09c813b06f602f44418a2b070a287c1e68691021e397c6db811e80c7063c5118883070a16ec51280b5143e0f343b18bfd136a27743c483df04be0ef4310402b9442288c50f8691145a))) (q (ReplayFast.packedGroup 6 0xaa46df89ff0de60092076c0210d9a35ec66b8d671442288c3758bb904b232a434a8527108e397c5158e3f188616ec5fa8a291c5a2bcc11f853718a62f4464d81111442287c00e81511446272c0c7802104ca2f6407641119bda010c2d88d6f16621edc6e581d2821f00841c28a21084a220c00e815112220f245dd82cc820f053437a40fd94461a844ab40ed8e46039c583811f12f616142c1840881cf225439189dd070a332c08f820b17f902f638389c7016a0f440ba8b77092e1562042c9cb0e0e253445a852503962f2203ac6e9021d010e1638c93193900865108a1f121200740108043175a0d02021c021003a288450f890908be2abc50e8293008600740108a2502ae288450f869102a233ac5148aaf143a0a4c1928a2d029e288c484845f084a07d444187c70836119c43485bd05b6110c18f831b127611f449988971456285c09d818d1a5a13b429289d306f609740c783e90426167444d8b94808709ac1a040219442287c5578a1d00420edc03a83b5008628b203ac01d1442287c5578909004228943e58bb904b2310c1638af30fc2359c66b85271926193462989d70d2210940fa81511832041c64e89a312b22d1453b8a1d076e117c5e78883052603f4580836f1cbe0c9462b8515003635bc6508d1f010a28b45108a1f12121a4420d8467022201d451540859bda09d46db88af0e062c5407382f518e1008651089a3143e2abc50e869112120f342128883144628b401083c3076a14b44fc87d90a060a4c0d54021944200740a88a230322272c0c789a302fe1f2c5128a2d143e1a4448483cd084a220c43480bd0692202452f86e101da28ac29284290042065421c897b033602142ce4195803a05445118a210322287c1e68691144a272c0c784250f96268c44185bb145a05fc4848869017a0d2452f80ed14562ee462182c704b22bcc11f8cd718a6359c5578bcf18ae145430c85b11b6e1c0c6f68d6f19421f8440c89d71a3e16b472f8ca901ae139435e8c111b9612b20c8c8ff14490516258891a82471c1c3cf410f8dc6043a05ec275143a288400e8a2318b6272c3588a2b0c520c6c50f83cd0d22336429784dd114602f406d41118fba119c4348562821f143c348897b11ce044205ec19119a5007600e8a2c80572134091401d803a00ac33d40518fae10944d188830a9e173c342870715661f2c460838710122adc56280510b9a1cbc3a288170a6100ae015801d14421a1450f83cd08520142056c54f143e10a424b80bb0b9e1a1435281450396177405e8943070e02b465c40bd88c22b141c380ad94fa1be2028c7d70a5a32e201dc6cd1af6359c5dc825917ea2bcc3f0823f1032211c6298bd11936310c08785b103922c5405684e4805700745108685033a287c2a1802b143e288401d801d0cde2422015ccd518f207c462981950d9a35ec5dc825917ea2bcc3f08d670a4e211c5e88c9b003a0144510802b0176287c2d68c43033a28a451585371c7e397c7168ded1b96043c05e81d518ad07c65dc825917ea2bcc649864c833b0144514802b003a065451085cf1c5a37b450f80bb0a86067450f8a21007600743378908833b33543f58bcf1b961b346bd8d67177209645fa8af30fc2343c40c884718a62f4464d8a1f0b5a310c51585371c7e397c08784b7026e2c5427280ac807700ec00e802b1442021e2a783a103e100ee00e8a210056265c0f981950d9a35ec6b38bb904b200ec0d88af30fc2287c2d68c571886145462686cf1032211c1718bd1193600ac00e8ded00a238b45108e3f145228ac29b8e5f0b9e12bc5e789a319f6021c0658889138611fc499857b041a06720f9ca1f1442242201dc01d0a9e00ac510803b074207c201dca2b0056007451085cf0d0a00ec18e85cf1346222466c847e83e3173c3428a1f079a150c214888f092e22fc1c38caf158a10644ce89990cfa128443f8414815f14f465c403b943e150c1e6803b11e602bc2bc41d5803a0c74510802b0b9e065c66c847e83a71fbc4a286d513fd06766b38d6f1af62f4403b4195803a01445108a29032a067414981ab8d4a173c3428a1f01760f342a1814501b609ac22287e7134610941e180090a5a2adc1a481f5180e0426084851f09fd06765108a1d155e287a0cac01d00a22884514802b14460654021c685143e02ec1e689090a8614b422f80430aee005a021ca1f1212117c34283cd0a5a10940fa8543155e02ec1e18293002e010c0ba868c8087173c2208cfb03e60dcc5938042832b00745108a1d08b6242450f4175816a036a0aec3b1136d03366e58ac909ad01de6e58bd509ed01460288a1e80c32f3c6558bb90a2a324c35d8a23048a16fa028c01d14421aa420c8050803b28840308879143e1a441e6840b00ee1c8c00e815d003a2894030845d143a06f42338879143e1a441e6840b00ee1c8c26f82050fba11e4105811f083e129c27184e1021203342068c8682bb30141dd811f041625ec2f18701143a24bc1f3843f17fa319a08fca1f0d2229ac44a8723070a30942988aa30e020ecc0ec80dd8a020fc203bc077143e242203bc06110d200ac030846708c628b43ee8563145601d618d85bc803b018451185c7139601dc0c7808f0416018451185c700ee03744e5818f00ea287c1e68691144a02d444a872310f20fcc0e08b07003a2ff44ee408f943e) (q (ReplayFast.packedGroup 6 0x16ec5148a2d0a420c343ba8a17027204ec0148075004900a65dc8259002e28ac01481b115e6289450f85ad1886315c28a8c4d0d9e1f8466b8c53062e16ec514852101e628b41868775027604e450b8d7b1cbe14dc71686d51c7e28745e687f301f62a44655801b19020c446b889fd0f6e01846db8dbf1b9600aa012ca1f0d22268c3e5888314d6113401284a480eb287c348801714520c3450b842518c60f3443a840b093e287c5ec86910f96081408f84e3106613844e189bb082901a64d185c702fd01861f388a1143e1a444598425068e2bdc1e684470bce304c2f8845f0951015e3e2879280a31cac6064037884e0bba014c9651449009600b87550d0d00861e08906803b169c2d58712803735ec07b4017804a288405d801d1442008401280170052014400d40298042005c4b08a1d004a153c5108037044e287c1e6867b0fae10a40ec8a65111600a201bc0250a9e005c3838a210d0a00740a88a1f010e0f342a1842913ce27b424b80370e422b8453e8ac50832104c014872f10fe1cdc252856503ba169c29c8023107900de0108025002e28842a78a1f0852125c04389ed13ce19ec00e8151006e015c01080170e0e25343cc8a1f079a00942a78a210d0a00740a8806908c210642fa841300522fdc1c289dd1616077443f869d0a6a205c01187530e3d015e2a78a1f0852125c2a183cd02ba28a44e38685070e07644c787970eda236c36d89990a3a2ad42d385ab058614e201bc961143a253405e4029944200943428d16802f0094510801d0052005c00dc883100e0cf431089f300da01c455a401780421b346bd801d002e00a40a78cd51ace2ee412c8c930aba149c4238061036202843268ced17a2326c64e80250a9e315c72f8e3f145628840a8867b1bda287c62185bb0b5a01d428a8e2d003614dc6b78b310f6e15fc59d885900ee00940148227145a28ac00b801d067a19ec030814f143e00dc50e8a6504ee09fc5e781511442153c03a85ad0a8616ec6218c571926335453c868517720bd40468be517c62ccc36981030b6e047416a8bb30626092c0c1805680ef142c6e5852880c3007400b8029145a28ac18e802502aa2884342840f014a1dcc65a8a330002287c49d8a29079a2b44562812a80532ee412c8bf515e61f845158a210b7628a429b8e2d143e16b46218025004219ec6f68e5f1c7e1b346bd8d67015a324c64e864d1032211c01480210d9a35ec6b38bb904b22fd457987e11926193440c8847193a28842dd8a290a6e38b450f85ad188600942a7867b1bda00740c9896514aa315c568851501d229f4362842717a2018464d8d6f00ed00a666a8c5317a2326c0768a1f079a28840128685005214b2076cc570a2a006c6b78076815b287c1e68a21004a1a1400e8151110610944d18b2503ea24443bb8bec80eb28a44d08075035a221a03aca2913420f640d68074802f2884012861d002d00a653e88a512762b4200bc025144628b451080ad100e28a440a80210052007c46c8016815b28b40128a23004200a4510801d015a16ec5148a1f0a9e1a14074806715a200ec23e8193185503a63908497180229f2056ca1f0a86288c0a889cb031e187434287f30d4a2b741c283d1071a22dc4ee403b803e25fc2e14029944628840128685003a054408380250042288c5108029145202b401280ed08b62f3c51180e91cbe335471f8021144218740148a290a9e059429b8e2d0cf637b46e5803a820f220c2128197078620544d187d902262042076ca21144603a401286a51a46287a074c02514462884074866f132d03a65108a1f121100965108025143e0f343488509183e10ac1058a54816f053c51189d302a2035c21c87d703f20e1c0ec812f0485010e39683f4804b009400e8341004228940a78a231442287c5b0804316ee10a456740439ace00846bd8cd7144200745128025029e2ee412c8c9301421ae46298bd1016e310c1638b23166235bc3db8a1f01d2397c366855d0a4e211c64d8a230dd632a45158e3f0b7614dc4b28e2d07361b0428580431bda372c3f782aa80872c7402140e99442289400e802502a2053c51189cb031d039e44181c6816f28842dd8a28804b00843668d7b19ae359c5dc8259144a00740128c930aba149c42380a114ee28844d184251106054450f8c430b762fd41e68aaf12121a440fa895904a628a43268487143a2f3c22f878f18a6397c5e88c9b01da2acc4a684b11bda039c58a83df039613ac05b8137140e36dc074865916ba087459881cb1b6e0fea076c0210d9a35ec66b8d6717720964512801d19261574293884701422fd43268c5317a2326c4418a21084a268c50f83cd0d22397c0a88253090e32742dd8e2d145225642d68c43145638fc29b896518ae145400d8d6f16621edc0768a210d22008420d804281db37b46e581d281cf220c0a6847a80872f6407340259442268c2128883144a00740a88a23145a03b44a68a1f0d220484012820b02662af408340259442287c3488a23003a05440108a2d1396063c076890908be04846498d671af6335c5dc825917ea2bcc11f8c5317a2310c2d689a3028a010c2d88d6f16621edc36686eb19521a542938847193637b41e68961179e066451481971182149472f86d51106043c53e877514aa0eac5fd85350dce009c21a84e50b0e0f4462b8db71b96) (ReplayFast.packedGroup 6 0x6c00b88ab0095004e5108a1f0d2228b40f984250036005c05a801302d60a4c01d809103e602d4516801700260a4c01d816b1442287c3488425006228a41868a17134620243aa80768123288c29286bf14520c344f0858b142e12e404889a31442287c348842517d60d2403b8177149d004e3e5801b129a1c1c00b8a2d1442287c3488013003625343838a21143e1a44212809303e602d400b8a2d182608cc1188ac10282201c5104141968228a2049c1410042225404989a3115e06c20a0ca2d03e6005c0a781bd0036253438380b51442287c3488425006228a41868ca7142e2d0409d813906f609ac4e389a316c22adc1a9863b103e01dc049860900fa05dc53d861f02e6180428d81408027288c4e986bf14520c3450b8b41157a04ec09c837b16c2207c1ce80130c36099a018c1f3037a02d45108a1f0d2210944d98acb0d36202448a8a5f0cca00c20f9ca21143a2abc50f41f185f204fe5f08863027d07566bd8c810321062e42c818a8393373c4ff8b3b166e0ccc08dc0790235062e0958b3f03920a9a010c8750041054e3668c46827f05340a9813e823706b408d8e3d0a6e062a0e9c6b3072d046e227811a835b1ee4430812b054e18f40a68155035a28620e4c1bf0c79046e095814d0235071e72981ad0f7d06fe5f0814c8363006c3eb8b7c835b0a44716400b984e002a0d5c727188106764ff86d481232ac4048859c8337324c2ae40939562024a093ca1d1142049a0caca2f1605064e44a8af08043119c01041918d9a044208ac7db0229061654381108307287426784c882f31b244de410f8daa043a0bbc6910a12157c42b81dc82eb35ec1b1416b90ea22142f741658c8a247c29f416188b22a7c133415d824228641538e530a19006e510801b143a287c55741599352077428c863282af372c08e402f80da00ba0a3ca210b9e2de2008c329037e051a006c00d0021055672c8cce82a7395c3a4414d9cae333a0a2ce331c8504de71887c08257397c3e841219cbe1b0a08ec84b0fdd044e22487ee8223326c426410f9096213a083cc4d0d9d040e3658dc081f7313c6e040f7882a287a076caa70a3903a60cd8a2a81bb144c51640cd84aa287a02ec3591459004e0908a20801f003c009405980ba0162014c31701e5006e00d8029002e28b46368a2b019a288c1b580dd0b76288206eca2914422b644298593045e2e6c5608b40819b28ac00b80cd01d2005c00d8029019a28b45158a1f063603745218a210b8e1a442a68b1d134210ac1cc8cb5192e0f1c1e08261117103a61cc8a2881bb0a4c42a40cd8052006c00b8a2d18da288442980cd145203741178b9b15822d0206ec0290036005c5158a2d019a28a41868bdb03da31b4510885301ba05640ab8b43194e0cac15f81d681bb03345148a2b0052006c00b8a2d061a2f6c2fe82bd194d033600d8029002e28b46368a21163a22544e587dd143e2f642a686910b8e26842f08759110e0abc64b8bdf13ca27ac2fc87010a6226842e384d30ca2077432780bd8f6a280201dc7c7174500a6014801b002e02f401d8a251442037451487cb1396287c0438a2d061a285c06640dd8d7e287a01dc0bd005228842e0803b01ba28a450f80c90a86005c00d89cb019a1f2a06eca210d0a109434d8a1e807700a451085c10d4a28ac00d8a2d002e287c35f88e30c1e28a42328461073200ea066ca2d061a1dd4459837e817b00a400b8a1f0d7e22ac51440b9905a224443e8b808123024461640ad87be1e52014c029144102a6348887500ed00a6014801b14461eb410580248063287c212869b0dca2c345be402d86ae2b142cc4029805a287c5168a21084a1a145118017015a00a45148ca71346005c00d8685084a00a4514830d02a228ac1dc80a9046a0d5c01881528153054400d8341003e02a2056ca2d002e287c51086850f96268c0568a21143e1094342869b0b9d02b65148ca70b9e220c05640a9958a02a2056c01714520c34515801b084a288c1b5880d144e245c16082dd02ee180c284837700060612018c031145102a634284250c0e1c3438e8421015100b600b8a2b005a0e64514402d900e2882014c1510d35006e510802900362e84012401b802e28b405e80b900521a142e7827d14ca287c2a1801b005a0c340f680ad04921d0c15940ad91a62334573402d8b7628a200dcbb904b2005c5158029017202f4516827d14ca08941148bf515e6173c06e80ad179e310c50f854301d2315c28a86190d9e1f8466a8c53062e16b46f68e5f1c7e03b429b8399061a07b46bd80f3079a179c2dd8e2d01ee32ac25b801b1902092401682210da62c8406640f7802e02f401480b904fa29943f389cb02c2268a076c5bb145103a651687a9058903760148685143e037433784251761037600b8a2d017a02e401480dd08c211943358bcb14522d0409c813b18c6009206eca1f00521a142128bb0817b19ec01440b98052173c5158017143a116c3558a2d017202f41cc830d11420f9c0b584c509aa235c4598a1f18be235409389e7081a1bec0bc87cb105102f62dd8a28817300a450e8a2d0d56116c2e78a2b115a0c7417d40ad88b61aac2da8a1e814b25f42eb85d316fa1b9460e408d92f60372043c5c70c6e0a7203bc42504c212941bc407596fa0c3a030c0b9162100ae2e38778805328845128a2b002e)))) (q (q (ReplayFast.packedGroup 6 0x60e68a892b0371047e50f8393143a109c0c1811e83d30a2405585e500be06f40e78a1f02a22d5c33288fb1a0204ec56083470002226c0f481db16fa1c2416c83e5078a1e4c15a88b306b6299a0ceca1d0fba1c8c4d086dd16fa264425189bb086e11bc508886b0d450656670862f12f5061e4ff8b3f0375045e26c81168233046433f410197a2292c08041238d921b040c388950e4625340914157878e26e2080cdcb0f4606740ab8100808728ac3838193138e083c44a87dd0bae2df40218a3917be0a5428d819483e3272c44a87dd0df607940988bde83cf28a44ea82bb0625079637d8a60837706ec51541df88520fac65741c7934632ba0e1cd0503b105ae45d816a82c322d43e987db00ea05520a4c4290fae1cb40ec408d8fa6268c3af869117b221d42128265010e05241bc808d03b10556287893910e21bbc0b08aa8828b0ac40a2886102aa048415381c70a1906ee71f8176836b25ec0bf412d94561f4c39881bd0e0e1cb44e3820f129a268c4ef87d7029e082c5be81d91a0207bc20e8099171e2b040968a290a22079c3ea830d056e0cdc35a8b3d06ee248c21687de807b32ac62b8c43007a31cc32c40a98382340204ec7c70151025e4d98003188609046778a230b5a315c25b8bbd18e632fc6608595179a192c04e81bd084a2b2c348809703ba199455241b19956324c4bb419b943e14245c1418b92720ecc1c283cb0ed505fe50f83cb0b5227040b040c3818628a20becc730355039659380e482c3058450f4177945238b429b80f082cb288c49a8a3d1a49043660b810c82b3288c28c893501a21ac45c2407f8b52322c1eb8c3080df01fc039806f0d62056203ac93902ca01d20b5c939110e05964bd83c5013501d603a81d88063268457685a500e601bc49c850f116a146c4e387db115214fc01885a50a1e01cc03788a90a3614fc31f89a1127222d447681650fb610a44f589e515da260c0a08a1d1132258c53884370fd22b8c21e85f7036a283c0b58a3a8063263c0188b7d0bd625ec1e2856c82d71d1410040c389ea030a0adc6ef1342143c0ee837702b6221c50d82e102fa05ec0ec8c6112f623f41d441618796159a0aec8710955056e438841d1025054e4d988710dde294a0a5c6b10b19050605d809d027b06f40a789df1a02082c5354135967e373c5f08b3700410376515831b029e0d541b5834b173608bc06e413393461132094c6a1092104360ad848481a318dc51e8af8806b034401a40fd929a058449040a198b6287451186390866063c1288b8a808b22543918a231396171c0c7819310821c1c1c581f90a62247c07e8450807b314462b8a1f188616b463982f28007005401e8a2d0266268c05582df008a28b400a81330156287c16f8b45000501163e583d28007000c4558a28800728b400a8133015600f416f8003033225945154003808a1f4c51680031446005409980ab066a0c74515831f11fe0b7c0dd83f91346216c43289c70e0e1ef42798a08808b00f447f8045145a000c5118015026602ac5148335063a28ac3eb8e3d06460c7c7168d7b188609040cd8cd71ace149c3668847192602840dd83f9034e0b7c09e8db71bda372c36a8ab3039a23040868a1d179e036455d8c5316ba27fc59f80f105d209ec14b410d8e0e319c1f1804c82032cfc078cb3b027d000e3e580450996000a030c7ed00c1030e3e9850309020b42001ca2d026628a4001830d05f902d642080a6800738b45148c93007a171c02289a31b6e28b4099801519ae359c0558ab91af61b340618ded1b962dc44e586d50f96065c4b28a2b1c7a2fa43838a1d179e070c1518d0d147a310c050855d01b2149c326884718a607345ae8b3b13fe02d459f8003027e394417888ef01e216441f48a0701a609ba05ace3d145615bc08680b4818700f42e389a302fe065c43485c5014e259451540a78e5a0e1a022ca2d008a28ac18e8904808b011450e8a2d0266005406180a7015604d44ec8b6f15ca08ac45181df138e115c3838437070e0cd418f831d17e60c24094840107ba191a053c015145a04cc01e810101560b7c0534101945a030c5d38045143a00f439689c7175e17241c340c3808a316c50e40c18cbe068c061838506e2125436b40b38fba21043968562814f1f4c0804045813a070c5168133002a029c1408d1b0bde0a8c0a0814b13b22b9411580450166030419a831d14561c1c4e389610b2105065168015014e04cc64982811b9617bc01e809d05be37b466b8a231396063c0a08c430482028435c8c531af6288c3758ca918b62f3c06c8977177a32042ae802903961b34042856f145238b44558d6714961e8c0ab819d16762cfc09f89651c7905065158a2d063a04cc19a40a791fe029c0d1809d145a04cc00a82a30d2e22544a688b103961c8c464858914d500ae4e5802a816b27fc0c540a7945a28ac18e81330669024606080a680c30ccc0f840318bae1f944c74021829a057200bc91316f5004e6bd86591496054a007c00f0f8e006c5108895143e2c940108013002e118c2d987fd1a11005e510869110ea10941e684a0801f004c5108a2d002e01840488c6d001e02d45608030812707945604091943e28745578a2080772cdc08d40258cc22d42009c1f30026288405a803104160092018ca2d0036005c4498b571565004e5108a1f0026) (q (ReplayFast.packedGroup 6 0x1aec0d880310fae1c1c4a687cb0daa271c4518a0706a62ddc1ef8b1b16fa1b040cc8175000d00c6141826f1ace013401840619456335c0018c57144628b40558a1f00862f3c01e8001143a015c6db81390276082c6f68dcb0daa01840a7837b0282081c47d8c8d034e0dac0a787cb015609b4442804d026628a40bf84db06263362030cc430482287c2d68cf11946062462980f31af632043668c6f022627fc59f85bb0375015e09c813b01562b92021c961008501460bf86de809b22143e58a1f12721b7437788e502fe2aa420e803a808728b45158a2300a2073c001820b1c7e010c0268cd70156310c1208c57143e16b46788ca30312314c0798dcb0daa36dc0e687cb0d9a35ec09c813b000237b402b89a30f9630d445083e7061a22cc1fe874d0e0205bc52f859b018e12fc25e84b507262df44b581d90a2e07743ad83a680af359c5ae89ff167e0ce402b814f06f60dac53684db11f632341a88a670ad5015e6db8e3f0006315c6218241143e16b467881b119ae06ec0d68097153101461058e3f008601346e587cb000228b451586d5027204ec1058ded144602ac50f8051029e0dec1b58a6d09b623ec1368351110a09ec189877319b20c1c0bf81af02663404535405199ae310c120800318ae287c2d68cf11946062462980f31b6e07345e6803d153627fc59f85bb0375013666b8c430482000c62b8a1f0b5a33c4651818918a603cc6e586d51b6e07344d187cb186a00046f681b1145238ac674850f012e24e436e86ef16762a6c0bf81b913fe2a2459f813f12fe25d43d98443171a00ec5358927148a1f32021ca2d015604e409d800115c900ee0b580748063004c003ce2d1b9e00ea000c001144602ac50f87dd000e01340de8043066a11a421484730061010e02b8a23009a06f40038293145a02ac2f28a1f041604ec01b80c31346010c0a7836902820dec01f88fb1a0205745b68c89062a3362021c00300ae00045118a2d0156287c1058007009a179409d803700a238b466b8c57188609042d68cf10312314c6518d6713ae010c5e7803d046e02046558c9318e61aec0918db70e06043c36a8d030fba268c61a80d5188e300c17c80c305e2018466c831b1c7a04fc1998dcb1b9d018604e8a1e80af001c02680ab145a288c0de80010fba287c021804b061a11a43b9405189ea0582026c001143a010e50f842908e600c629181c2800f00044e387dd0006288c51680ab143e10a466b8c57188609042d68cf10312314c6518cab1af603cc0c9894d112a1c1c0038a1d179e1cc4639803d1926320435d8031000628b451180010156287c026894d008610a40038a1d0e0e064c4e387dd134604b40ef838910ca029c4c5841d09e6094a018cd6711621c8c3668a4b07be1f143d185591b96068c2f48595027a141408e856f0daa1b044ff850b0206373c1998339006238b4030811b064e1b646db87ff134625640f48e3c806300c408a404d945a288c3ee8a1f0852001c50e8731037a1c1c44a894d138e01345168a23037a287c4d088b50a1e25540b98d010ee632d452189cd061a068c3b8404d94520c345a08773027605cc1658151029e29040f081c704d2219402b400783261e34395804c800328b40008a2b063601744d18a1f000e09e465a8cd90276027401bc3470161001e5168a2b00020c6c0db8a23143a226400087d30416001c5148a75145a28ac18d8773061604ec02e801101560d1c4d780bf15822904146806511f601f430282d905a60d6c1b28d1502be1c2458c8402800f082c50f8473145a28ac18d87d3000e1dcc1528037145a28ac1058a1f127205fc0a987d301ba056c1e6809a806f345427a81550e1205ac0bd8074800f24e42878503023100065168a2b0b7628a429b8e2d19ae000c62b8a230156310c1208a1f0b5a33c40c48c531af6001c6b38bd10d9a1c8c4388ca301e638fc36a8895000215d434b8c9300a2277c4b88775006e2f3c01e8a4b0f46043c0338cab18e61aec36680fb0a161b045c38b1a80cf300c17c813f0666372c6e74051800202ac50e8a23145615d434b8037943e11cc1f38895145a1c8c4d18407066a14cc46e80cf0c5e05c40e18b7d0a8203aa000c8950b7638b451480070e4621c471f8a2b0416019c0288a23145a324c09c813b0daa14dc66b800318ae310c1208a1f0b5a33c40c48c531af6359c5e886cd194603cc0d88cab0ff2017c1a38dcb15820614000889b12e21c2429887a116362ef452587a300c2373c07d850b0d821aec6398037179d019e1058a1d112a117408f4051943e2254391887112e20cb43488a6a800f288c51680ab143e1f4c4d18a2b00a2179410287230b7628a41868b411166285c3b98895012604ec514830d116606f4055805f068e076c14481ed00ce2b040f3870916d6001c07a8531042e0f9c27e8590812730d44ee869114d500de592803680cf017c0494051945a28ac5118003143a019c514830d142e28740338a29145a0c34459872307ce22743e989a300a21fe43be8c35019e27743a8874f033501463918871143a0f9c44e87d31346033450e83e70e46285450f8473040a21c444e819d00a2054c05281c3031617240fa40cd94520c344598b2b0ea21d3c3a380cd12ba0e12033ca1f08e61c8c43883e7113a01440a981c30316019c0fac8bd00e907ce2a285410cfd) (ReplayFast.packedGroup 6 0x28b400080ab143e150c34180071346010c18d89ef099a24ec130817f02ba2e241964043943e001c00080bb0f96268c3418543186a0e14441830100ee1a1c1ef88b7004e26d2012ca2d168204ec09c837c800f288c51580110002287c3fc80068023009400880010b9e288c0558003143e150c02682930f960e9467382750bde1984337888501762acc021832d0b520db41f483d711d6306c1c3404d943e009400080ab000628743e580439346150c3558c7508ea173c2a989c715660e1c1f0836d0b4a0ddc5248c231146108c6194025800200445158025143e150c51687cb13460c6c66c80bb02fe0ddc226849d156d00960128a2d0636017413a8037060a334a012ca1f145a02ac18d805d143a11d4634813b19a5004600889a30002173c00187cb0086271c5598caf004a19bc336894d1346287c05d876f07262b5c1c34043943e00042a180431452004451680bb009a000c62b8c43048233bc0c48001017616b45158043145214dc71686cd1b9638fc00886d51b6e35ec2fd8d671032211c0e680510f96268c61a8385079a013a028cbcf18e60b8c5ae89ff05f204fc59f867b1bd9013e2688300809b1f2c4d18c3501560c344598c250506228c4ee873d0e7605fc196404380221f2c26540118022000450f80ab039602ec21483d116ee125c6848376807f1c1c4e3894d16ee00ee24b87bc80271f744c54011943e000451580110026359c00185430b5a1b3471f82811af6315c2fd8cab144628b43ba8407000e0a2419a8537060e0c6462180bb02fe090467781891032211c01f8c9312ee16ec716803b1bda0a5c1678ca502022d9435d8c73179e0f3456882c9084e02ba01fc001002202ec19a831f01560f4450e86ab07ce0ff437d832e807719ec000400794521a0c00340138d06150c2e78a2d01560f443ba8407061a2ba40bf8a290eae1cfc3a889a10a1e2e7c29886fb04ad004651680ab027604e457280010cf5001e61b8a1e8003335c5118a2d0156310c120800318ae287c2d68cf11946062462981b10022001c01d801300960cd41908575034e00045e08315059e2ef440e81a505d209e471e87cb134636dc64986971bda32ac36a8c35007e38b402187ad1b962f345a081cd18e6359c59d86bb0e06216436089ff02f204d2021c0431ace0854141404399ae310c1208cf119460624629881d1bda1c0c63e80f1167e372c4ff403f943e22d401f8a0e807702ac0008011000e036c10a8334802700440038cd31455004601d8db70022335c5118a2d0156310c120800318ae287c2d68cf11946062462980f3000e00046f681b112c21b5450e8bcf13be2d5c639803d03322acc54d8e2d112631f459d8d670026300c59f811b166e372c6e7403f87961b7a01dc011144628b40038001001b02ac2ba89d916de00343f38225114610d422b896107d201f450e84990bca0242008c011144628b40558003143e001c01d87ad143a0f9c1f781c10f96268c61a853318ce1c0437d8a5f0b36109c4bd403b80221b546db8cd7144628b40558c430482000c62b8a1f0b5a33c4651818918a603cc0038575000237b42038775007628a41868b5d18fa372c0c3403b8f96268c61a8697143e143c36e8a0f171e0f2c1e2897b00760cb45be81a916ea0e14018c7390ae6098a008c0ab00022dcc14086cd1c7e28ac66b8a23145a02ac62182410006315c50f85ad19e2328c0c48c5301e635ec0038575034e00046f681b116de101c3ba801113461a5c50f850f0dba283c5c783c512f62df40d48b7518920cd42b886fb0c8d00465148e2d066a14dc186830700a6359c0808bbd007a0b3c14b8bcc800f00045118a2d0156287c09d8139000e2f04018804b0022053c1b4837b007e23ec533826d0ee60a145a64011800628b4055820b000204e409d800718d200c44d187cb186a004450f88b512720142008ce2d143e012c4e384290daa36dc6e58bc11bda010c67b8b1f1ace0a1464980fd19ae000c62b8a23145a310c1208a1f0b5a33c40c48c531946275c0e68b3b19562f3c6818c73007a087435d870313fe2cfc08d80f1166e38f46e78011063605e43b986c1060e0b3a021c003143e03f450e4031945a02ac00081390276001c63486d51b6e372c001820b19ae315c5118c430482287c2d68cf10312314c0d88ca31456010c0278cf7163e359c4eb81cd145a28ac18d801101562f04018804d177a28a42be818114ce1dca027ca2d0156000409c813b000e31a436a8db71b96335c5118c430482000c62b8a1f0b5a33c4651818918a62f3401e881d039a082c0184043945a0c6c00880ab18d2268c3e58bc1143e053c1bd89ef06d60d2c47d8cd91712013c0bf832d130e29ac0cd8d01078a070402a873302d2202420e81d90a0600fc3024031934628b405587cb186a28ac36a8db71bda287c0188b3f13fe1c0c6b3828307320844514850f12721bbc0bf81828063268c51680ab0f9630d4515831b1c7e37b450f86c702ee24e4026817f04de2a24108813f1c561dcc1528d14800f000c5168a230002010c030894d143a015c3e589a3186a271c6e58cd701562f3c01e8c57188631cc09c813b0416287c003837b028209ac5b08cf312a1001e6db8cd70156310c120800318ae287c2d68cf11946062462980f31af632043668c6f02261b544ff80011bda2cfc19c8cab1926))) (q (q (ReplayFast.packedGroup 6 0x1c0008003027604e41bd87cb1396287c06485430d4a2d844ed83df0021006600c86208043008400680ab044e2762010ca1f0002000c00380c90a8600ac0104013943e29ac054858c8023287c2d4837502fd001e00085c70006315c6218a1f0b5a01441208cf10016335c629831701e600345158e3f1af61bac0558dcb000e324c0088db713462dc436a81cd002637b401a87af009a01146b38b5d070a27fc59f83390fe6277c6548977177a292c6238dcf166e051419886d90a161b0435d8c73179e0f342688620809b001c0018011000200643104045800202ac5f38b4114aa0d045148b930a1e12cc0f94035800202ac51e810c802700343e589a30002272c2e38a2d143e02ac0018895006a277c0ac89db07be00840098b4105f633840ca8a29087202642e28c870c561a4c4348867105a225c05e80ce8043272c44a87cb0032276a008c00d01562dcc006822705022d4c00089cb0b8e287c0558003006a277c0108045143e000c0068a2d00422b0c00085c7139602ac01a89df031e1f74113828116a615345a0877514aa28a44d0815902ae0042022c2050e46004c58381590d661a842c28583133213ba009c723040a171c4e5818f184a004c4a989470b0a16044378978804300042e38003139600340558a1f006a277c0c787dd044e0a045a98723003207940ee85550219001e00085c7001a28b450f8003041604ec09c837b0f9601140038bcf0296272c35888a114b62e340268054800f000c003800d145a04ec0558139008a0df462b8c43143e16b4028824119e2002c66b8c53062e03cc6db8dcb0daa07345ae89ff1bda2cfc19c86cd1ace38fc5158d7b007e292c6238dcf166e1ee443085bb145238b429b8020809b1dec55e404580022dc4105808e805700040f58b71041600aa003c00d01562dcc001820b0002272c2e38a2b143e00d4003818f011d00ae61281dd116e05fa003c00d143e1fe40a780071451009e4488c7a8033009c50f400d801a00640018a1f000203242a18b7101ce009e55e8bfd02fd006600c8a1f0002000c00680c90d06150c4e58027145a04e409d801901562b92013c9a316e201a43e589c50cde279c0138a1f0002000c0648543145a02ac14188a31752276c52f8abd116e0c0c019888c804f1a1c1e686210412109444180b9004e139c26f80628033287c000800d0d4a171c1c840138b8e272c0c78385184a14c45fe8666801b00040018c571886090450f85ad19e2002c66b805118a60c5c079801904362f3c01f8013001a004c6f68d7b19ae000c62b8c43143e16b40288c530002006410d8bcf007e32041208cf100160c5c0798dcb00561c1c00080030a4a082c59e894d1392171c0558be705061f9c45189db0262065c64184588057359c3668a4b0f460474022804c801b37b46bd8c810002372c0158d670d9a292c3d1811d009a35ec01586cd1ace1c1c6f680010a4a27242e38a2d0156072c00680a1010a15bc71681011c7a268c0cb80d111ea0e140ee8377187900ae0008a2d11262f9c3f3877500562232026cdb715561b546238e2d0391011602b8a2c8027287c00c800103a610a44a685251392171c0d18841016a02cc38387dd112a07c45ef83951426279443b80130f3a297c48c81b3071e28ec0608044807f315c6218c7319ae090450f85ad19e2324c0d54019807e000c62b8c43143e16b4028824119e2002c66b8c53062e03cc6e580191b6e1b540268ded039a014c1058b4116ba27fc59f82d70375014e6e580190daa36dc0018c571886287c2d68051048233c40058cd718a60c5c07981cd009a37b400085c7032e2dc401f8053009a00fc001800116e21f2c50f8a2d01560a0c18688a311662ea455e808703b9014e5ae89ff167e06ec46388cd11a22dec0bf83850ff60772028c24119e2309c649864c809f287c50e84c30d620f9c21d88a1029623546438a03075a20b441885a913d22af44a98117028607142b2404d8032287c00085c7011a065a01aca1d12920134045854114e100660018c571886090450f85ad19e2002c66b803f1456013c5a08d670a4e35ec36688470b7638b414085371c7e309c00086eb01561fcc5ce8c53006a000401f8a2d009e14cc3f98a5501560f444e585c7143e1f7439181e500a228b419a82891456000405581fb145e063c38485e50bc615d40b68167034a087c4ea85b703b600641a34051984a297c28486370a322be434b8560806b37b45328b6f020208945de8c9319ae090467881ab12ee31cc6548bcf0aea088c0708034809f28b4140813b02720d1c2ec8003041600044e5803f0b8e287c0558ae50fba0134047813b02720d1c517818f0e12017c56f404d8fba272c50e84c31292022c358842f029633440848a70807f16ec514401183ba1bec5318a68800f26842878003000217842e38a2d015606f42f18a851a02239c1058057141607c430a861315f500060018001143e150c0038011145a02ac2e7869f007e02ec02689a30f96032c4e38c35009e2874149871b065a05fc4998a55097227c454b83bf11c20e1c36887cc809f150c3558272809b02ac1408cff17fe31aa01fc007143e10a400880010d3e173c3eb80bb0726076402680bb143e089c21480ab16e602fc39188a3007d01364d187cb083a25ac55b8043929a1c1c56b881707be0ff2003c0111456) (ReplayFast.packedGroup 6 0xdc00c8a2b138e287c0218a250a8600d400687cb005a009445a8b1f111600140828a5f0066288201bc0cb145622d44a68309121a124c38389c7144a150c04f87cb006e28ac45a894d0612243451283f70f96105c3688052806f09bc45185590e323424517803680a728942a1899f0f9628ac45a869f0fae0e4c27c81d90cee25cc37e860901f2104201aca21004a007c01a8a1e808f28743558a2b129a22d44e386fd024d00d60218a25003228ac012869f15d628743558d23144100b60238a20801b003400a8a20801b00645158043144a1a7c0068a1d005a014c4e38035174a1aac50f8c7500aa01cc3044055943a077421888a10b46209201ac981131219d2016c04313c62892009cd1318ae3354512803503562f3c355802c801b00ac00c8a2b0086289434f8a210026173c04f801f137e278c57582930f960cec38d89a3186a287c05d868311c6032c22683af0d5a1a7403880a3001a2ad2026ca250bbe1a9417240478026003a00cc0250032004c5104019808e01340218a25004a2bac62a8b1f1116288405d8018809b28740238043144a009418d836b143e150c51080130b9e264c3418cd914d627b44f38967130225cc60a817f08ee1a7c2388c6b186a042c0ee84bb0e121bdc49681250099011e023801f1441014e4bf89870ce9014650e808b0981013651286ab11862fdc4bf8b5b16d100de3688036809700ac0098a208023150c0ee8a5f07be00441454047801e2882022ca2300d6058a021c02b0002288201fcb71149900f622a80711756077449d88b7040500ee352858d1396276a01cc9ed12a627443204037905e0ddc40b881b0c8602b200ac015001d00d606c8c570b5a05f2017ca2513ce1a2c596402d98e61f0c5e7402b801e288200ac001002a2892012ca21001f003c512801b0d3e00940078a24804b10943428bb1143d007e0008a25004a28742e7801f17b900960008a25004a17044d18c7f003e00940158001144a00543e586a50b821a143108815084a220c65c8c1907be23643298c090a3e18d417389ed0b5e1682015c013013e2dca012c02514561c1c0008a25002a25344d189c70056146c2798969158e26343c883e5070e04bc481402b800228940128a2b003e00ac3e5820f1346173c2a78425110600b465c8043181100ae009809f16e50096012809f1b961b540098b731b6e1b346bd8c430482000466a8a25002a287c6778ca3108e07340c48c530d06150c05d85371bda173c00f87cb1346032c61a8385005638b459d802f1ace2d744ff8b3f0062218c5258c471b9e2cdc03c814d02420a9c2868e53143238fc21486110d3e27b469183930d3a076405187cc8063287c512854319aa00f43f58bce805f30d40008a25143e150c05d8ca700060c7c4ee873b0e7a05fc226402b943e1a0c2a180bb18ee016428783cb172e2b5c19680310a0d009651488070026027c5b94021944a1a944f18cc4803b287c5cb85391092007200fc6dd003e28a200cc31b012a33640bf4017943e376c6ee80391076210c0bf83cb127e03da009c001144a19ea008ccb7134d003637885fe800f1c1c3c983e50852271c01d4003914622541414001943e004c50e80110002003400b8a2903fa274c51680070156171c00c813b0272000c1bd829f11be268c0a0816501ae34b40c6807d03c626c2001c0010b8e001c0098a1d052600440018b7b001a02ac10589a3156628f4477859f08b2070435283e9033e038c17f40198002171c008800d13a6149405589a30baa0342009c0110002004a008c00700320a4c51680ab0f9600040068525143e10a40088025089600ac57589a30e3600842a1854513be03a41ea83ab03de10e42e2841d0382305c40483830342011c378837b18ca091c0eb885d03ed00ae0038019004a287c008829301561f2c00085c7001a274c2928ab300d222fc52a802b143e274c42d8869073a17140da402b84ea17bc010854312f610e45ac80d307f1009600c8011000e0a4c516820b027604e401b80219346000c0068a1f0852000429280ab0e360cb40bf893f126622dc094807f0d5e03a4359824f0f99006650f80010006003450e802f0d621f2c4e9852500320004001800d005e1ac43e589d3041631d46114019889611ac1ed8c22801b00340038a2b13de126c49d820b143e1a4413040139396171c21d806e801b00345158011800e0a4c516831b00ba02ac19a820b027633640bf8037065a1c6a006ca2d000e28ac18d8335041633640bf813b143a0174000843b01560ddc21787ab18d2228c38d832c800f000c50f8001000e00343eb869f0852171411c400d945a000450f8003000e086c50e8c57188609042d68cf104b6309c5e78c73020e335c62986eb007e20746e5800d1af602ac0088ded003236dc36a8a9b03aa27fc59f8339002600042e38a2d17ce08cc118802115820112010c001145a02ac0018be70506009411a82330462228c5148a6f15822ea44d9831f006a13ec1d140139ace1b340258a4b188e373c59b801313be324c65486bb0d82142c36c8331028a0ac471e8537089e053409082a70a1a394c09b82d71c59004e5b887cb13a625342928a1f041604ec09c8b3d06f6008422c801307ca02da010c32d053229ea00cc00d0156089c4ec401190820522003c0070042287c00080030192150c00c800d145a)) (q (ReplayFast.packedGroup 6 0x7040048a1f091a123c2448a2b06361f2c51085430b9e268c5358025000e203402482868013002400281c1143a06f40058a1e800b00ac50e8293013e0014514800d14410016025802b0012288450e809f16fe00040a3800f084a268c34285cf05261f2c0028011117e23044f389ed13c630cc56284f10d3a028a007c02b0012268c34285cf143a027c0408a2b0f9628b418d8c5501ca0dcc007857700921294310400d80960222004c00900022882004ca1f145a004c5128a2313962884001800914560c6c006400980961f5c00440139446004c00d8a20802700ac0098a1d144a027c2bb80031441004e5128a230d4e1f0c2a4854b14461a9c2ef89cb1142074421d88030081002e51286890a8613c2004c94d145a00242a1802b144600644e585df157a1494352835d0192287400586270f0e027c141803708a900160028ab280230014673400f800a2642006c551144617043528a1f004233640bf800d11460a4c50e843b006a11c41ab807a801b288c2e086a5143e008423b861d01be00dc51185c102fe063c61c400b852623dc50e40038f96109450f80070006000451280cb1346173c005800d0a02153c603400d956e00045128a1f0d06150c05d83af0c1a007443d80fe8017000c4d18ab7143e001c0008a2501961a0c2a1800b0d3a028a005c001144a287c2e784610041001e0008a2513da1ab401640038002289450f8683000e0e4c00785cf004600cc60a869d143a0a040018a1f0852125c0008a25001e027c4f389ed0d06150c05180111a11000e3668d7b0002335400a8c571886090450f85ad19e228942a18683000e009c65188471a1e314c2e780311902008c4f680330d3a003c4f88c15143a027c51680171b9606446f685bb1c5a2cec4f3800b1456003459f89ff0f46292c1e684251106359c0518a810006010c3a387350eaa14d4067400b8b7628a2003c01f0096003c0008a2508ee0a0401d82710b76001c0008a25143e005462185ad0a86324c0094007800e00045128ddb1bba08f411d883f108a2ad2003c5bb1c5a28a40038001144a11dc0078281143e005401d82710fce372c6f68c57188609042d68cf100162bcc01c810719aa314c01486cd1af632040c88b3b007a0004512846508c2003c245889f1122287c2e786830a86271c2148563070e2b144f3898f0f2e236c4cc853901d900f60068b3f13fe1e8c52580031acd001e2dd800f0002289423b8a1f002a001c140803b04e21f9c6e58ded18ae310c2d680390a8628a471686d5007a2cec0068b3f13fe00fc6498012807f287c00a8a2d0002335462b8c43048216b46788af3144a00e40838c530d9a35ec64087a3149600fc6b3831f008500ee2dd800f0002289450f8015145a228c0038dcb1bda335462b8c43048216b46788af30072041c629854301761b346bd8a291c5a1b5401e8b3b001a2cfc4ff87cb007e0c7c55180431ace2f443d18a4b096e2dc45d4803b070a297c1e5848307fd010e1868772807f000466a801518ae310c1208a1f0b5a33c45798a250072041c62985430d9a35ec01f89a30002289405d80430002289450f8543017601b40bf873d13b9010e1bb84610ba21b843aa8ad1197100fe6b38bd10f46292c25b8abd007500f66e58a1f002a28b40008a2518ae310c12085ad19e2002c579810719aa314c01485430d9a35ec08881d517a212dc3e58d670d4a00ec18683030edd001e0008a250176287c4a68429000e29f40628b77080900367168a29145638fc29b800c8073342c639400d90b206fc006401794d6005a018c001002a00c200fca2d003e003a006c00d000a04aa01bc8711a5500d602d804480670004691402f800234a2016c0011185009e0008c78804b0004173402380022bfa010c00111c5006e0008342801b003415340119146216c13740018002003a006c63d000b28b40028015144100160028043144900160218011001a28a400d8a2b00420e6450f85431302001451186a50056272c2c68b71009e0a4c04f871b007a1e143c0876f00750086015801f1441004650f80051446177c35289e30cf21a04017802b009a11dc01087cb0036272c01c858d00962dc43c580510ede0044149803b0e361e0401e40218056007c510401b800a288c010898112fe279c4f680051446177c35289cb0a4a189c4a68a13143e150c304853b004e008a00cc39f003100360068a1e8033288c1ea8238801b00340218a24801b0014511800d0086177c00c862d0d021a9433b897f13da27c406487cb0bc2272c4a480110dde24e41c985f3087219c464383770fea0f2c29540118036027c0028a2316e203242ef8a2b008600bc2a186a50f96272c0018c8f00762ea419f876f0022251c3848a3e803300145118b710a86003400c847700361f2c012880b17520862012c6dd12721bbc0128005144603244cf87cb0bc200b40028a230bc2177c3188a7c805b0e0401f837701062ada012c00514461a942ef8543001a010c00c8597185611dc00d87cb0502089c1568b630bb200ec377838080331a0c510400d800a288c35285df133e114c54988b50d3e03bc021862d0a4a150c352894d01922af41f6828b0ab61bb2002c0191456010c512869f001a287c00280250a86011a012c0151441001600280151441001650f800d1272287c0218a25006a00b40128019001a) (ReplayFast.packedGroup 1 0xa21000628840008a25000a31540174005945a00ac0258a1d0526027c06d802b001211842328489143e001451084291346301a002c02b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040000a0a000000080002000000004000004084004000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040000a0a000000080002000000004000004084004000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040000a0a000000080002000000004000004084004000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 74, 86, 91, 98, 122, 157, 175, 205, 207, 213, 215, 234, 243] 0x8040000a0a000000080002000000004000004084004000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
